/-
  MiniRustTy.Checker.SoundCore
  Rank monotonicity, elaboration lifting, and core judgment soundness of MiniRustTy.Checker.Engine against
  MiniRustTy.Rules.ValidProg p (defaultTraitSystem p).
  Imports MiniRustTy.Checker.SoundCoh for base helpers, lifetime outlives,
  and erased-header Robinson-unification coherence soundness.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, complete).
-/
import MiniRustTy.Checker.SoundCoh

namespace MiniRustTy

/- 1. Rank monotonicity and existential-rank combinators -/
abbrev DTS (p : Prog) : TraitSystem p := defaultTraitSystem p
def ResolverSound (p : Prog) (ts : TraitSystem p) (res : EngResolver)
    (toId : Nat -> Ty -> List GenericArg -> ts.ImplId) : Prop :=
  (forall G D b s tr ta n, res.resolve G D b s tr ta = some n ->
    ts.resolve G D b s tr ta = some (toId n s ta)) /\
  (forall n aid s ta ga u, res.assocOf n s ta aid ga = some u ->
    exists u', ts.assocOf (toId n s ta) aid ga = some u')
theorem defaultResolverSound (p : Prog) :
    ResolverSound p (DTS p) (defaultResolver p) (fun n _ _ => n) :=
  And.intro (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ u h => Exists.intro u h)
private def RulesLe (R1 R2 : Rules) : Prop :=
  (forall G D t, R1.hasWf G D t -> R2.hasWf G D t) /\
  (forall G D b q, R1.entails G D b q -> R2.entails G D b q) /\
  (forall G D pol t1 t2, R1.subTy G D pol t1 t2 -> R2.subTy G D pol t1 t2) /\
  (forall G D t1 t2, R1.norm G D t1 t2 -> R2.norm G D t1 t2)
theorem listAll_imp {a : Type} {P Q : a -> Prop} (h : forall x, P x -> Q x) {xs : List a}
    (hx : listAll P xs) : listAll Q xs := fun x xm => h x (hx x xm)
theorem listAll2_imp {a b : Type} {P Q : a -> b -> Prop} (h : forall x y, P x y -> Q x y) :
    forall {xs : List a} {ys : List b}, listAll2 P xs ys -> listAll2 Q xs ys
  | [], [], _ => trivial | _ :: _, _ :: _, ha => And.intro (h _ _ ha.1) (listAll2_imp h ha.2)
  | [], _ :: _, ha | _ :: _, [], ha => False.elim ha
theorem listAll_rank {a : Type} {P : Nat -> a -> Prop}
    (hm : forall r1 r2 x, r1 <= r2 -> P r1 x -> P r2 x) :
    forall {xs : List a}, (forall x, List.Mem x xs -> exists r, P r x) -> exists r, listAll (P r) xs
  | [], _ => Exists.intro 0 fun _ m => nomatch m
  | x :: xs, h =>
    let .intro r1 h1 := h x (List.Mem.head xs)
    let .intro r2 h2 := listAll_rank hm fun y my => h y (List.Mem.tail x my)
    Exists.intro (max r1 r2) fun y my => by cases my with
      | head => exact hm r1 _ x (Nat.le_max_left r1 r2) h1
      | tail _ mt => exact hm r2 _ y (Nat.le_max_right r1 r2) (h2 y mt)
theorem listAll2_rank {a b : Type} {P : Nat -> a -> b -> Prop}
    (hm : forall r1 r2 x y, r1 <= r2 -> P r1 x y -> P r2 x y) :
    forall {xs : List a} {ys : List b}, listAll2 (fun x y => exists r, P r x y) xs ys -> exists r, listAll2 (P r) xs ys
  | [], [], _ => Exists.intro 0 trivial
  | [], _ :: _, h | _ :: _, [], h => False.elim h
  | x :: _, y :: _, h =>
    let .intro r1 h1 := h.1
    let .intro r2 h2 := listAll2_rank hm h.2
    Exists.intro (max r1 r2) (And.intro (hm r1 _ x y (Nat.le_max_left r1 r2) h1)
      (listAll2_imp (fun u v hu => hm r2 _ u v (Nat.le_max_right r1 r2) hu) h2))
theorem listGetOpt_rank {a : Type} {P : Nat -> Nat -> a -> Prop}
    (hm : forall r1 r2 i x, r1 <= r2 -> P r1 i x -> P r2 i x) :
    forall (xs : List a) (base : Nat),
      (forall i x, listGetOpt xs i = some x -> exists r, P r (base + i) x) ->
      exists r, forall i x, listGetOpt xs i = some x -> P r (base + i) x
  | [], _, _ => Exists.intro 0 fun i _ h => by cases i <;> exact nomatch h
  | x :: xs, base, h =>
    let .intro r1 h1 := h 0 x rfl
    let .intro r2 h2 := listGetOpt_rank hm xs (base + 1) fun i y hy => by
      have he : base + (i + 1) = base + 1 + i := by omega
      rw [<- he]; exact h (i + 1) y hy
    Exists.intro (max r1 r2) fun i y hy => match i, hy with
      | 0, hy => by cases hy; exact hm r1 _ _ _ (Nat.le_max_left r1 r2) h1
      | i + 1, hy => by
        have he : base + (i + 1) = base + 1 + i := by omega
        rw [he]; exact hm r2 _ _ _ (Nat.le_max_right r1 r2) (h2 i y hy)
private theorem argWf_mono {f g : Ty -> Prop} (h : forall t, f t -> g t) {G : Ctx} : forall {a}, ArgWf f G a -> ArgWf g G a
  | .lt _, x => x | .ty _, x => h _ x | .const _, x => x
theorem argsOk_mono {f g : Ty -> Prop} (h : forall t, f t -> g t) {G : Ctx} {nl nt : Nat} {xs : List GenericArg}
    (ha : argsOk f G nl nt xs) : argsOk g G nl nt xs := And.intro ha.1 (listAll_imp (fun _ => argWf_mono h) ha.2)
private theorem subAdtArgs_mono {R1 R2 : Rules} (h : RulesLe R1 R2) (G : Ctx) (D : Delta) (pol : Polarity) (v : AdtVarTable) (aid : Nat) :
    forall li ti xs ys, subAdtArgs R1 G D pol v aid li ti xs ys -> subAdtArgs R2 G D pol v aid li ti xs ys
  | _, _, [], [], ha => ha
  | li, ti, .lt _ :: r1, .lt _ :: r2, ha => And.intro ha.1 (subAdtArgs_mono h G D pol v aid (li + 1) ti r1 r2 ha.2)
  | li, ti, .const _ :: r1, .const _ :: r2, ha => And.intro ha.1 (subAdtArgs_mono h G D pol v aid li ti r1 r2 ha.2)
  | li, ti, .ty _ :: r1, .ty _ :: r2, ha =>
    And.intro (match adtTyVariance v aid ti, ha.1 with
      | .bivar, x => x | .cov, x => h.2.2.1 _ _ _ _ _ x | .contra, x => h.2.2.1 _ _ _ _ _ x
      | .inv, x => And.intro (h.2.2.1 _ _ _ _ _ x.1) (h.2.2.1 _ _ _ _ _ x.2))
      (subAdtArgs_mono h G D pol v aid li (ti + 1) r1 r2 ha.2)
  | _, _, [], _ :: _, ha | _, _, .lt _ :: _, [], ha | _, _, .ty _ :: _, [], ha | _, _, .const _ :: _, [], ha | _, _, .lt _ :: _, .ty _ :: _, ha | _, _, .lt _ :: _, .const _ :: _, ha
  | _, _, .ty _ :: _, .lt _ :: _, ha | _, _, .ty _ :: _, .const _ :: _, ha | _, _, .const _ :: _, .lt _ :: _, ha | _, _, .const _ :: _, .ty _ :: _, ha => by cases ha
private theorem subArgsInv_mono {R1 R2 : Rules} (h : RulesLe R1 R2) (G : Ctx) (D : Delta) (pol : Polarity) :
    forall xs ys, subArgsInv R1 G D pol xs ys -> subArgsInv R2 G D pol xs ys
  | [], [], ha => ha
  | .lt _ :: r1, .lt _ :: r2, ha => And.intro ha.1 (subArgsInv_mono h G D pol r1 r2 ha.2)
  | .const _ :: r1, .const _ :: r2, ha => And.intro ha.1 (subArgsInv_mono h G D pol r1 r2 ha.2)
  | .ty _ :: r1, .ty _ :: r2, ha => And.intro (And.intro (h.2.2.1 _ _ _ _ _ ha.1.1) (h.2.2.1 _ _ _ _ _ ha.1.2)) (subArgsInv_mono h G D pol r1 r2 ha.2)
  | [], _ :: _, ha | .lt _ :: _, [], ha | .ty _ :: _, [], ha | .const _ :: _, [], ha | .lt _ :: _, .ty _ :: _, ha | .lt _ :: _, .const _ :: _, ha
  | .ty _ :: _, .lt _ :: _, ha | .ty _ :: _, .const _ :: _, ha | .const _ :: _, .lt _ :: _, ha | .const _ :: _, .ty _ :: _, ha => by cases ha
private theorem dynAssocItemBoundsOk_mono {p : Prog} {R1 R2 : Rules} (h : RulesLe R1 R2)
    (G : Ctx) (D : Delta) (s : Ty) (qtr : TraitId) (qta : List GenericArg) (aid : AssocId) (rhs : Ty)
    (hd : dynAssocItemBoundsOk p R1 G D s qtr qta aid rhs) : dynAssocItemBoundsOk p R2 G D s qtr qta aid rhs := by
  dsimp only [dynAssocItemBoundsOk] at hd |-
  cases hq : arrGet? p.traits qtr with
  | none => trivial
  | some qtd =>
    simp only [hq] at hd |-
    cases ha : listGetOpt qtd.assocs aid with
    | none => trivial
    | some ad =>
      simp only [ha] at hd |-
      cases hb : (Nat.beq ad.arityLt 0 && Nat.beq ad.arityTy 0) with
      | false => simp only [Bool.false_eq_true, ite_false]
      | true => simp only [hb, ite_true] at hd |-; exact listAll_imp (fun _ => h.2.1 _ _ _ _) hd
private theorem dynClauseOk_mono {p : Prog} {R1 R2 : Rules} (h : RulesLe R1 R2)
    (G : Ctx) (D : Delta) (s : Ty) (si : Nat) (sa : List GenericArg) (c : Pred)
    (hd : dynClauseOk p R1 G D s si sa c) : dynClauseOk p R2 G D s si sa c := by
  cases c with
  | projEq st qtr qta aid ga rhs =>
    cases st with
    | tvar k => cases ga with
      | nil =>
        dsimp only [dynClauseOk] at hd |-
        cases hb : Nat.beq k si with
        | true => simp only [hb, ite_true] at hd |-; exact And.intro (h.1 _ _ _ hd.1) (dynAssocItemBoundsOk_mono h G D s qtr _ aid _ hd.2)
        | false => simp only [hb, Bool.false_eq_true, ite_false] at hd |-; exact h.2.1 _ _ _ _ hd
      | cons _ _ => dsimp only [dynClauseOk] at hd |-; cases hci : substItemPred (argsLts sa) (traitSubstTys s sa) _ <;> simp only [hci] at hd |- <;> exact h.2.1 _ _ _ _ hd
    | _ => dsimp only [dynClauseOk] at hd |-; cases hci : substItemPred (argsLts sa) (traitSubstTys s sa) _ <;> simp only [hci] at hd |- <;> exact h.2.1 _ _ _ _ hd
  | _ => dsimp only [dynClauseOk] at hd |-; cases hci : substItemPred (argsLts sa) (traitSubstTys s sa) _ <;> simp only [hci] at hd |- <;> exact h.2.1 _ _ _ _ hd
private theorem dynVtableOk_mono {p : Prog} {R1 R2 : Rules} (h : RulesLe R1 R2)
    (G : Ctx) (D : Delta) (bd : Binder) (trId : TraitId) (ta : List GenericArg) (ab : List AssocBinding) (l : Lt)
    (hd : dynVtableOk p R1 G D bd trId ta ab l) : dynVtableOk p R2 G D bd trId ta ab l :=
  And.intro (listAll_imp (fun sp hsp => by
    cases htd : arrGet? p.traits sp.1 with
    | none => trivial
    | some td => simp only [htd] at hsp |-; exact listAll_imp (fun c => dynClauseOk_mono h _ _ _ td.arityTy sp.2 c) hsp) hd.1)
    (listAll_imp (fun x hx => by cases x; exact dynAssocItemBoundsOk_mono h _ _ _ _ _ _ _ hx) hd.2)
private theorem hasWfStep_mono {p : Prog} {R1 R2 : Rules} (h : RulesLe R1 R2) (G : Ctx) (D : Delta) (t : Ty)
    (hw : hasWfStep p R1 G D t) : hasWfStep p R2 G D t := by
  cases t with
  | prim _ | tvar _ => exact hw
  | ref _ _ _ => exact And.intro hw.1 (And.intro (h.1 _ _ _ hw.2.1) (h.2.1 _ _ _ _ hw.2.2))
  | rawPtr _ _ => exact h.1 _ _ _ hw
  | adt _ _ => let .intro a ha := hw; exact Exists.intro a (And.intro ha.1 (And.intro (argsOk_mono (h.1 _ _) ha.2.1) (And.intro (listAll_imp (fun _ => h.2.1 _ _ _ _) ha.2.2.1) (listAll_imp (fun _ => h.1 _ _ _) ha.2.2.2))))
  | proj =>
    let .intro tr (.intro ad ha) := hw
    exact Exists.intro tr (Exists.intro ad (And.intro ha.1 (And.intro ha.2.1 (And.intro (argsOk_mono (h.1 _ _) ha.2.2.1) (And.intro (argsOk_mono (h.1 _ _) ha.2.2.2.1) (And.intro (h.1 _ _ _ ha.2.2.2.2.1) (And.intro (h.2.1 _ _ _ _ ha.2.2.2.2.2.1) (listAll_imp (fun _ => h.2.1 _ _ _ _) ha.2.2.2.2.2.2))))))))
  | dynTrait ptr l =>
    cases ptr with | mk bd trId ta ab =>
    let .intro tr ha := hw.2
    exact And.intro (And.intro hw.1.1 (dynVtableOk_mono h G D bd trId ta ab l hw.1.2))
      (Exists.intro tr (And.intro ha.1 (And.intro ha.2.1 (And.intro (listAll_imp (fun _ => argWf_mono (h.1 _ _)) ha.2.2.1)
        (listAll_imp (fun ab hab => by cases ab; exact And.intro hab.1 (And.intro (h.1 _ _ _ hab.2.1) (h.2.1 _ _ _ _ hab.2.2))) ha.2.2.2)))))
  | fnPtr => exact And.intro (listAll_imp (fun _ => h.1 _ _ _) hw.1) (h.1 _ _ _ hw.2)
  | opaqueRef => let .intro o ha := hw; exact Exists.intro o (And.intro ha.1 (And.intro (argsOk_mono (h.1 _ _) ha.2.1) (And.intro (listAll_imp (fun _ => h.2.1 _ _ _ _) ha.2.2.1) (listAll_imp (fun _ => h.2.1 _ _ _ _) ha.2.2.2))))
  | closureRef => let .intro k ha := hw; exact Exists.intro k (And.intro ha.1 (And.intro (argsOk_mono (h.1 _ _) ha.2.1) (listAll_imp (fun _ => h.1 _ _ _) ha.2.2)))
private theorem outlivesTyStep_mono {p : Prog} {R1 R2 : Rules} (h : RulesLe R1 R2) (G : Ctx) (D : Delta) (b : Bias) (t : Ty) (l : Lt)
    (ho : outlivesTyStep p R1 G D b t l) : outlivesTyStep p R2 G D b t l := by
  cases ho with
  | inl x => exact Or.inl x
  | inr ho2 => cases ho2 with
    | inl x => exact Or.inr (Or.inl x)
    | inr x => apply Or.inr; apply Or.inr; cases t with
      | prim _ | tvar _ | dynTrait => exact x
      | ref => exact And.intro x.1 (h.2.1 _ _ _ _ x.2)
      | rawPtr => exact h.2.1 _ _ _ _ x
      | adt => exact And.intro x.1 (listAll_imp (fun _ => h.2.1 _ _ _ _) x.2)
      | proj => cases x with
        | inl c => exact Or.inl (And.intro (h.2.1 _ _ _ _ c.1) (And.intro c.2.1 (listAll_imp (fun _ => h.2.1 _ _ _ _) c.2.2)))
        | inr c => let .intro u hu := c; exact Or.inr (Exists.intro u (And.intro (h.2.2.2 _ _ _ _ hu.1) (h.2.1 _ _ _ _ hu.2)))
      | fnPtr bd _ _ => cases bd; exact listAll_imp (fun _ => h.2.1 _ _ _ _) x
      | opaqueRef => let .intro o ho := x; exact Exists.intro o (And.intro ho.1 (match ho.2 with
        | .inl c => Or.inl (And.intro c.1 (listAll_imp (fun _ => h.2.1 _ _ _ _) c.2)) | .inr c => Or.inr c))
      | closureRef => let .intro k hk := x; exact Exists.intro k (And.intro hk.1 (listAll_imp (fun _ => h.2.1 _ _ _ _) hk.2))
private theorem implMatches_mono {R1 R2 : Rules} (h : RulesLe R1 R2) {G : Ctx} {D : Delta} {b : Bias} {s : Ty} {tr : TraitId} {ta : List GenericArg} {im : ImplDef} {ls : List Lt} {ts : List Ty}
    (hm : implMatches R1 G D b s tr ta im ls ts) : implMatches R2 G D b s tr ta im ls ts :=
  And.intro hm.1 (And.intro hm.2.1 (And.intro hm.2.2.1 (And.intro hm.2.2.2.1 (And.intro hm.2.2.2.2.1 (And.intro hm.2.2.2.2.2.1 (And.intro hm.2.2.2.2.2.2.1 (listAll_imp (fun _ => h.2.1 _ _ _ _) hm.2.2.2.2.2.2.2)))))))
private theorem instGuardOk_mono {R1 R2 : Rules} (h : RulesLe R1 R2) {G : Ctx} {D : Delta} {b : Bias} {bd : Binder} {th : List Lt}
    (hg : instGuardOk R1 G D b bd th) : instGuardOk R2 G D b bd th :=
  And.intro hg.1 (And.intro hg.2.1 (listAll_imp (fun _ => h.2.1 _ _ _ _) hg.2.2))
private theorem entailsCore_mono {p : Prog} {ts : TraitSystem p} {R1 R2 : Rules} (h : RulesLe R1 R2) (G : Ctx) (D : Delta) (b : Bias) (q : Pred)
    (he : entailsCore p ts R1 G D b q) : entailsCore p ts R2 G D b q := by
  cases q with
  | impossible | outlivesLt => exact he
  | outlivesTy t l => exact outlivesTyStep_mono h G D b t l he
  | wf _ => exact h.1 _ _ _ he
  | forAll => exact h.2.1 _ _ _ _ he
  | projEq => cases he with | inl x => exact Or.inl x | inr x => cases x with | inl y => exact Or.inr (Or.inl y) | inr y => exact Or.inr (Or.inr (h.2.2.2 _ _ _ _ y))
  | sized t => cases he with
    | inl x => exact Or.inl x
    | inr x => apply Or.inr; cases t with
      | adt => let .intro a ha := x; exact Exists.intro a (And.intro ha.1 (listAll_imp (fun _ => h.2.1 _ _ _ _) ha.2))
      | closureRef => let .intro k hk := x; exact Exists.intro k (And.intro hk.1 (listAll_imp (fun _ => h.2.1 _ _ _ _) hk.2))
      | prim pr => cases pr <;> exact x
      | ref | rawPtr | fnPtr | tvar _ | proj | dynTrait | opaqueRef => exact x
  | traitBound s ptr =>
    cases ptr with | mk bd tr ta ab =>
    cases bd with | mk k gs =>
    cases k with
    | succ _ => exact h.2.1 _ _ _ _ he
    | zero => cases gs with
      | cons _ _ => exact h.2.1 _ _ _ _ he
      | nil =>
        rcases he with x | x | x | x | x
        . exact Or.inl x
        . let .intro id (.intro ii (.intro im (.intro ls (.intro tys hx)))) := x
          exact Or.inr (Or.inl (Exists.intro id (Exists.intro ii (Exists.intro im (Exists.intro ls (Exists.intro tys (And.intro hx.1 (And.intro hx.2.1 (And.intro (implMatches_mono h hx.2.2.1) hx.2.2.2)))))))))
        . apply Or.inr; apply Or.inr; apply Or.inl; cases s with
          | opaqueRef => let .intro o (.intro pt ho) := x; exact Exists.intro o (Exists.intro pt (And.intro ho.1 (And.intro ho.2.1 (h.2.1 _ _ _ _ ho.2.2))))
          | prim _ | ref | rawPtr | adt | tvar _ | proj | dynTrait | fnPtr | closureRef => exact x
        . exact Or.inr (Or.inr (Or.inr (Or.inl x)))
        . let .intro str (.intro sa (.intro sab (.intro td (.intro sup hx)))) := x
          exact Or.inr (Or.inr (Or.inr (Or.inr (Exists.intro str (Exists.intro sa (Exists.intro sab (Exists.intro td (Exists.intro sup (And.intro hx.1 (And.intro hx.2.1 (And.intro hx.2.2.1 (h.2.1 _ _ _ _ hx.2.2.2))))))))))))
private theorem entailsStep_mono {p : Prog} {ts : TraitSystem p} {R1 R2 : Rules} (h : RulesLe R1 R2) (G : Ctx) (D : Delta) (b : Bias) (q : Pred)
    (he : entailsStep p ts R1 G D b q) : entailsStep p ts R2 G D b q := by
  have go : forall {A B C D0 E A' B' C' D' E' : Prop},
      (A -> A') -> (B -> B') -> (C -> C') -> (D0 -> D') -> (E -> E') ->
      A \/ B \/ C \/ D0 \/ E -> A' \/ B' \/ C' \/ D' \/ E' := fun fa fb fc fd fe x => by
    rcases x with a | b | c | d | e
    . exact Or.inl (fa a)
    . exact Or.inr (Or.inl (fb b))
    . exact Or.inr (Or.inr (Or.inl (fc c)))
    . exact Or.inr (Or.inr (Or.inr (Or.inl (fd d))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (fe e))))
  cases q with
  | impossible => exact he
  | outlivesLt | outlivesTy | traitBound | projEq | wf | sized | forAll =>
    exact go (entailsCore_mono h G D b _)
      (fun x => let .intro bd (.intro bo (.intro th hx)) := x; Exists.intro bd (Exists.intro bo (Exists.intro th (And.intro hx.1 (And.intro (instGuardOk_mono h hx.2.1) (And.intro (listAll_imp (fun _ => h.2.1 _ _ _ _) hx.2.2.1) (h.2.1 _ _ _ _ hx.2.2.2)))))))
      (fun x => let .intro s (.intro bd (.intro tr (.intro ta (.intro ab (.intro th hx))))) := x; Exists.intro s (Exists.intro bd (Exists.intro tr (Exists.intro ta (Exists.intro ab (Exists.intro th (And.intro hx.1 (And.intro hx.2.1 (And.intro (instGuardOk_mono h hx.2.2.1) (And.intro (listAll_imp (fun _ => h.2.1 _ _ _ _) hx.2.2.2.1) (h.2.1 _ _ _ _ hx.2.2.2.2)))))))))))
      (fun x => let .intro s (.intro str (.intro sa (.intro sab (.intro td (.intro sup hx))))) := x; Exists.intro s (Exists.intro str (Exists.intro sa (Exists.intro sab (Exists.intro td (Exists.intro sup (And.intro hx.1 (And.intro hx.2.1 (And.intro hx.2.2.1 (h.2.1 _ _ _ _ hx.2.2.2))))))))))
      (fun x => let .intro s (.intro str (.intro sa (.intro sab (.intro ib hx)))) := x; Exists.intro s (Exists.intro str (Exists.intro sa (Exists.intro sab (Exists.intro ib (And.intro hx.1 (And.intro hx.2.1 (h.2.1 _ _ _ _ hx.2.2)))))))) he
private theorem normStep_mono {p : Prog} {ts : TraitSystem p} {R1 R2 : Rules} (h : RulesLe R1 R2) (G : Ctx) (D : Delta) (t1 t2 : Ty)
    (hn : normStep p ts R1 G D t1 t2) : normStep p ts R2 G D t1 t2 := by
  cases hn with
  | inl x => let .intro u hu := x; exact Or.inl (Exists.intro u (And.intro (h.2.2.2 _ _ _ _ hu.1) (h.2.2.2 _ _ _ _ hu.2)))
  | inr x => apply Or.inr; cases t1 with
    | proj =>
      rcases x with a | b | c | d
      . let .intro s' hs := a; exact Or.inl (Exists.intro s' (And.intro (h.2.2.2 _ _ _ _ hs.1) (And.intro hs.2.1 (h.2.2.2 _ _ _ _ hs.2.2))))
      . let .intro id (.intro ii (.intro im (.intro ls (.intro tys (.intro iab (.intro u0 hb)))))) := b.2
        exact Or.inr (Or.inl (And.intro (h.1 _ _ _ b.1) (Exists.intro id (Exists.intro ii (Exists.intro im (Exists.intro ls (Exists.intro tys (Exists.intro iab (Exists.intro u0 (And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1 (And.intro (implMatches_mono h hb.2.2.2.1) hb.2.2.2.2)))))))))))))
      . exact Or.inr (Or.inr (Or.inl (And.intro (h.1 _ _ _ c.1) c.2)))
      . exact Or.inr (Or.inr (Or.inr (And.intro (h.1 _ _ _ d.1) (h.2.1 _ _ _ _ d.2))))
    | prim _ | ref | rawPtr | adt | tvar _ | dynTrait | fnPtr | opaqueRef | closureRef => exact x
private theorem subTyStep_mono {p : Prog} {v : AdtVarTable} {R1 R2 : Rules} (h : RulesLe R1 R2) (G : Ctx) (D : Delta) (pol : Polarity) (t1 t2 : Ty)
    (hs : subTyStep p v true R1 G D pol t1 t2) : subTyStep p v true R2 G D pol t1 t2 := by
  have hL : forall {x y}, (exists u, R1.norm G D x u /\ R1.subTy G D pol u y) -> exists u, R2.norm G D x u /\ R2.subTy G D pol u y :=
    fun (.intro u hu) => Exists.intro u (And.intro (h.2.2.2 _ _ _ _ hu.1) (h.2.2.1 _ _ _ _ _ hu.2))
  have hR : forall {x y}, (exists u, R1.norm G D y u /\ R1.subTy G D pol x u) -> exists u, R2.norm G D y u /\ R2.subTy G D pol x u :=
    fun (.intro u hu) => Exists.intro u (And.intro (h.2.2.2 _ _ _ _ hu.1) (h.2.2.1 _ _ _ _ _ hu.2))
  cases t1 with
  | proj => cases t2 with
    | proj =>
      rcases hs with a | b | c
      . exact Or.inl (And.intro a.1 (And.intro (h.1 _ _ _ a.2.1) (h.1 _ _ _ a.2.2)))
      . exact Or.inr (Or.inl (hL b))
      . exact Or.inr (Or.inr (hR c))
    | prim _ | ref | rawPtr | adt | tvar _ | dynTrait | fnPtr | opaqueRef | closureRef => exact hL hs
  | prim _ => cases t2 <;> first | exact hs | exact hR hs
  | tvar _ => cases t2 <;> first | exact hs | exact hR hs
  | ref _ m1 _ => cases t2 with
    | ref => exact And.intro hs.1 (And.intro hs.2.1 (match m1, hs.2.2 with | .imm, x => h.2.2.1 _ _ _ _ _ x | .mut, x => And.intro (h.2.2.1 _ _ _ _ _ x.1) (h.2.2.1 _ _ _ _ _ x.2)))
    | proj => exact hR hs
    | prim _ | rawPtr | adt | tvar _ | dynTrait | fnPtr | opaqueRef | closureRef => exact hs
  | rawPtr m1 _ => cases t2 with
    | rawPtr => exact And.intro hs.1 (match m1, hs.2 with | .imm, x => h.2.2.1 _ _ _ _ _ x | .mut, x => And.intro (h.2.2.1 _ _ _ _ _ x.1) (h.2.2.1 _ _ _ _ _ x.2))
    | proj => exact hR hs
    | prim _ | ref | adt | tvar _ | dynTrait | fnPtr | opaqueRef | closureRef => exact hs
  | adt => cases t2 with
    | adt => exact And.intro hs.1 (subAdtArgs_mono h G D pol v _ 0 0 _ _ hs.2)
    | proj => exact hR hs
    | prim _ | ref | rawPtr | tvar _ | dynTrait | fnPtr | opaqueRef | closureRef => exact hs
  | dynTrait p1 _ => cases p1; cases t2 with
    | dynTrait p2 _ =>
      cases p2; let .intro th ht := hs.2.2.2.2
      exact And.intro hs.1 (And.intro (h.1 _ _ _ hs.2.1) (And.intro (h.1 _ _ _ hs.2.2.1) (And.intro hs.2.2.2.1
        (Exists.intro th (And.intro (instGuardOk_mono h ht.1) (And.intro (fun he => subArgsInv_mono h _ _ pol _ _ (ht.2.1 he))
          (listAll_imp (fun ab hab => by cases ab; let .intro u1 hu := hab; exact Exists.intro u1 (And.intro hu.1 (And.intro (h.2.2.1 _ _ _ _ _ hu.2.1) (h.2.2.1 _ _ _ _ _ hu.2.2)))) ht.2.2)))))))
    | proj => exact hR hs
    | prim _ | ref | rawPtr | adt | tvar _ | fnPtr | opaqueRef | closureRef => exact hs
  | fnPtr => cases t2 with
    | fnPtr =>
      let .intro th ht := hs
      exact Exists.intro th (And.intro (instGuardOk_mono h ht.1) (And.intro (listAll2_imp (fun _ _ => h.2.2.1 _ _ _ _ _) ht.2.1) (h.2.2.1 _ _ _ _ _ ht.2.2)))
    | proj => exact hR hs
    | prim _ | ref | rawPtr | adt | tvar _ | dynTrait | opaqueRef | closureRef => exact hs
  | opaqueRef => cases t2 with
    | opaqueRef => exact And.intro hs.1 (And.intro (h.1 _ _ _ hs.2.1) (And.intro (h.1 _ _ _ hs.2.2.1) (subArgsInv_mono h G D pol _ _ hs.2.2.2)))
    | proj => exact hR hs
    | prim _ | ref | rawPtr | adt | tvar _ | dynTrait | fnPtr | closureRef => exact hs
  | closureRef => cases t2 with
    | closureRef => exact And.intro hs.1 (subArgsInv_mono h G D pol _ _ hs.2)
    | proj => exact hR hs
    | prim _ | ref | rawPtr | adt | tvar _ | dynTrait | fnPtr | opaqueRef => exact hs
theorem rulesLoop_mono (p : Prog) (ts : TraitSystem p) (v : AdtVarTable) :
    forall {r1 r2}, r1 <= r2 -> RulesLe (rulesLoop p ts v true r1) (rulesLoop p ts v true r2)
  | 0, _, _ => And.intro (fun _ _ _ => False.elim) (And.intro (fun _ _ _ _ => False.elim) (And.intro (fun _ _ _ _ _ => False.elim) (fun _ _ _ _ => False.elim)))
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, _ + 1, h =>
    let ih := rulesLoop_mono p ts v (Nat.le_of_succ_le_succ h)
    And.intro (hasWfStep_mono ih) (And.intro (entailsStep_mono ih) (And.intro (subTyStep_mono ih) (normStep_mono ih)))
theorem wf_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D t} : HasWf p ts r1 G D t -> HasWf p ts r2 G D t :=
  (rulesLoop_mono p ts _ h).1 G D t
theorem ent_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D b q} : Entails p ts r1 G D b q -> Entails p ts r2 G D b q :=
  (rulesLoop_mono p ts _ h).2.1 G D b q
theorem sub_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D pol t1 t2} : SubTy p ts r1 G D pol t1 t2 -> SubTy p ts r2 G D pol t1 t2 :=
  (rulesLoop_mono p ts _ h).2.2.1 G D pol t1 t2
theorem norm_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D t1 t2} : Norm p ts r1 G D t1 t2 -> Norm p ts r2 G D t1 t2 :=
  (rulesLoop_mono p ts _ h).2.2.2 G D t1 t2

abbrev ExWf (p : Prog) (ts : TraitSystem p) (G : Ctx) (D : Delta) (t : Ty) : Prop := exists r, HasWf p ts r G D t
abbrev ExEnt (p : Prog) (ts : TraitSystem p) (G : Ctx) (D : Delta) (b : Bias) (q : Pred) : Prop := exists r, Entails p ts r G D b q
abbrev ExSub (p : Prog) (ts : TraitSystem p) (G : Ctx) (D : Delta) (pol : Polarity) (t1 t2 : Ty) : Prop := exists r, SubTy p ts r G D pol t1 t2
abbrev ExNorm (p : Prog) (ts : TraitSystem p) (G : Ctx) (D : Delta) (t1 t2 : Ty) : Prop := exists r, Norm p ts r G D t1 t2
def ExCore (p : Prog) (ts : TraitSystem p) (c : EngCore) : Prop :=
  (forall G D t rem, (c.wf G D t rem).val = .t -> ExWf p ts G D t) /\
  (forall act cl G D b q rem, (c.entails act cl G D b q rem).val = .t -> ExEnt p ts G D b q) /\
  (forall G D pol t1 t2 rem, (c.subTy G D pol t1 t2 rem).val = .t -> ExSub p ts G D pol t1 t2) /\
  (forall actN G D t rem u rOut, c.norm actN G D t rem = .hit u rOut -> ExNorm p ts G D t u)

private theorem rank2 {P Q : Nat -> Prop} (hp : forall r1 r2, r1 <= r2 -> P r1 -> P r2) (hq : forall r1 r2, r1 <= r2 -> Q r1 -> Q r2) :
    (exists r, P r) -> (exists r, Q r) -> exists r, P r /\ Q r
  | .intro r1 h1, .intro r2 h2 => Exists.intro (max r1 r2) (And.intro (hp _ _ (Nat.le_max_left _ _) h1) (hq _ _ (Nat.le_max_right _ _) h2))
private theorem rank_argsOk {p : Prog} {ts : TraitSystem p} {G : Ctx} {D : Delta} {nl nt : Nat} {xs : List GenericArg}
    (ha : argsOk (ExWf p ts G D) G nl nt xs) : exists r, argsOk (HasWf p ts r G D) G nl nt xs :=
  let .intro r hr := listAll_rank (P := fun r a => ArgWf (HasWf p ts r G D) G a) (fun _ _ _ hl => argWf_mono (fun _ => wf_mono hl)) fun a ma => match a, ha.2 a ma with
    | .lt _, h => Exists.intro 0 h | .const _, h => Exists.intro 0 h | .ty _, .intro r h => Exists.intro r h
  Exists.intro r (And.intro ha.1 hr)
private theorem rank_instGuard {p : Prog} {ts : TraitSystem p} {G : Ctx} {D : Delta} {b : Bias} {bd : Binder} {th : List Lt}
    (hl : th.length = bd.arity) (hw : listAll (LtWf G) th) (hg : forall g, List.Mem g bd.guards -> ExEnt p ts G D b (openLtPred th g)) :
    exists r, instGuardOk (rulesAt p ts true r) G D b bd th :=
  let .intro r hr := listAll_rank (P := fun r g => Entails p ts r G D b (openLtPred th g)) (fun _ _ _ h => ent_mono h) hg
  Exists.intro r (And.intro hl (And.intro hw hr))

theorem rank_ent_of {a : Type} {p : Prog} {ts : TraitSystem p} {G : Ctx} {D : Delta} {b : Bias} (f : a -> Pred) {xs : List a}
    (h : forall x, List.Mem x xs -> ExEnt p ts G D b (f x)) : exists r, listAll (fun x => Entails p ts r G D b (f x)) xs :=
  listAll_rank (P := fun r x => Entails p ts r G D b (f x)) (fun _ _ _ hl => ent_mono hl) h
theorem rank_wf_of {a : Type} {p : Prog} {ts : TraitSystem p} {G : Ctx} {D : Delta} (f : a -> Ty) {xs : List a}
    (h : forall x, List.Mem x xs -> ExWf p ts G D (f x)) : exists r, listAll (fun x => HasWf p ts r G D (f x)) xs :=
  listAll_rank (P := fun r x => HasWf p ts r G D (f x)) (fun _ _ _ hl => wf_mono hl) h

/- 2. Elaboration and opaque-bound lifting -/
private def MemSub (D1 D2 : Delta) : Prop := forall y, List.Mem y D1 -> List.Mem y D2
private def LiftSafe (p : Prog) (ts : TraitSystem p) (G : Ctx) (b : Bias) (q : Pred) (D : Delta) (x : Pred) : Prop :=
  forall D', MemSub D D' -> forall r, Entails p ts r G (x :: D') b q -> Entails p ts (r + 1) G D' b q
private theorem addPredsUniq_spec {p : Prog} {ts : TraitSystem p} {G : Ctx} {b : Bias} {q : Pred} :
    forall (xs : List Pred) (D : Delta) (added : Bool),
      listAll (LiftSafe p ts G b q D) xs ->
      MemSub D (engAddPredsUniq D added xs).1 /\ (ExEnt p ts G (engAddPredsUniq D added xs).1 b q -> ExEnt p ts G D b q)
  | [], _, _, _ => And.intro (fun _ h => h) id
  | x :: xs, D, added, hs => by
    dsimp only [engAddPredsUniq]
    have hx := hs x (List.Mem.head xs)
    have hxs : listAll (LiftSafe p ts G b q D) xs := fun y my => hs y (List.Mem.tail x my)
    cases engMemPred x D with
    | true => exact addPredsUniq_spec xs D added hxs
    | false =>
      have ih := addPredsUniq_spec xs (x :: D) true (fun y my D' hsub => hxs y my D' fun z mz => hsub z (List.Mem.tail x mz))
      exact And.intro (fun z mz => ih.1 z (List.Mem.tail x mz)) fun he =>
        let .intro r hr := ih.2 he; Exists.intro (r + 1) (hx D (fun _ h => h) r hr)
private theorem elabOne_safe {p : Prog} {ts : TraitSystem p} {G : Ctx} {b : Bias} {q : Pred} (hne : Not (q = .impossible))
    {D : Delta} {y : Pred} (hy : List.Mem y D) : listAll (LiftSafe p ts G b q D) (engElabOne p y) := by
  intro x mx D' hsub r hr
  cases y with
  | outlivesLt | outlivesTy | projEq | wf | sized | forAll | impossible => exact nomatch mx
  | traitBound s ptr =>
    cases ptr with | mk bd tr ta ab =>
    cases bd with | mk k gs =>
    cases k with | succ _ => exact nomatch mx | zero => cases gs with
      | cons _ _ => exact nomatch mx
      | nil =>
        dsimp only [engElabOne, engTrait] at mx; rw [engArrOpt_eq, engAssocItemBoundPreds_eq] at mx
        have liftSup : forall td, arrGet? p.traits tr = some td -> forall sup, List.Mem sup td.supers ->
            x = .traitBound s (substItemPTR (argsLts ta) (traitSubstTys s ta) sup) -> Entails p ts (r + 1) G D' b q := by
          intro td htd sup msup hxeq; subst hxeq
          cases q with | impossible => exact False.elim (hne rfl) | outlivesLt | outlivesTy | traitBound | projEq | wf | sized | forAll =>
            exact Or.inr (Or.inr (Or.inr (Or.inl (Exists.intro s (Exists.intro tr (Exists.intro ta (Exists.intro ab (Exists.intro td (Exists.intro sup (And.intro (hsub _ hy) (And.intro htd (And.intro msup hr))))))))))))
        cases List.mem_append.mp mx with
        | inl m1 => cases htd : arrGet? p.traits tr with
          | none => simp only [htd] at m1; exact nomatch m1
          | some td => simp only [htd, engMap_eq] at m1; let .intro sup hsup := List.mem_map.mp m1; exact liftSup td htd sup hsup.1 hsup.2.symm
        | inr m2 =>
          cases q with | impossible => exact False.elim (hne rfl) | outlivesLt | outlivesTy | traitBound | projEq | wf | sized | forAll =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Exists.intro s (Exists.intro tr (Exists.intro ta (Exists.intro ab (Exists.intro x (And.intro (hsub _ hy) (And.intro m2 hr))))))))))
private theorem elabScan_spec {p : Prog} {ts : TraitSystem p} {G : Ctx} {b : Bias} {q : Pred} (hne : Not (q = .impossible)) :
    forall (scan D : Delta) (added : Bool), MemSub scan D ->
      MemSub D (engElabScan p D added scan).1 /\ (ExEnt p ts G (engElabScan p D added scan).1 b q -> ExEnt p ts G D b q)
  | [], _, _, _ => And.intro (fun _ h => h) id
  | y :: ys, D, added, hsub =>
    let step := addPredsUniq_spec (engElabOne p y) D added (elabOne_safe hne (hsub y (List.Mem.head ys)))
    let ih := elabScan_spec hne ys _ _ (fun z mz => step.1 z (hsub z (List.Mem.tail y mz)))
    And.intro (fun z mz => ih.1 z (step.1 z mz)) fun he => step.2 (ih.2 he)
private theorem engElabTraits_lift {p : Prog} {ts : TraitSystem p} {G : Ctx} {b : Bias} {q : Pred} (hne : Not (q = .impossible)) :
    forall d rem D, ExEnt p ts G (engElabTraits p d rem D).1 b q -> ExEnt p ts G D b q
  | 0, _, _, he => he | _ + 1, 0, _, he => he
  | d + 1, b0 + 1, D, he => by
    dsimp only [engElabTraits] at he
    have hs := elabScan_spec (p := p) (ts := ts) (G := G) (b := b) (q := q) hne D D false (fun _ h => h)
    cases hc : (engElabScan p D false D).2 with
    | false => simp only [hc] at he; exact he
    | true => simp only [hc] at he; exact hs.2 (engElabTraits_lift hne d b0 _ he)
private theorem engSeedOpaque_lift {p : Prog} {ts : TraitSystem p} {G : Ctx} {b : Bias} {s : Ty} {tr : TraitId} {ta : List GenericArg} {ab : List AssocBinding}
    (D : Delta) (he : ExEnt p ts G (engSeedOpaqueBounds p s D) b (.traitBound s (.mk .empty tr ta ab))) :
    ExEnt p ts G D b (.traitBound s (.mk .empty tr ta ab)) := by
  cases s with
  | prim _ | ref | rawPtr | adt | tvar _ | proj | dynTrait | fnPtr | closureRef => exact he
  | opaqueRef oid oa =>
    dsimp only [engSeedOpaqueBounds, engOpaq] at he; rw [engArrOpt_eq] at he
    cases ho : arrGet? p.opaques oid with
    | none => simp only [ho] at he; exact he
    | some o =>
      simp only [ho] at he
      refine (addPredsUniq_spec (engMap (fun pt => Pred.traitBound (.opaqueRef oid oa) (engInstPTR oa pt)) o.bounds) D false fun x mx D' _ r hr => ?_).2 he
      rw [engMap_eq] at mx; let .intro pt hpt := List.mem_map.mp mx; rw [<- hpt.2] at hr
      exact Or.inl (Or.inr (Or.inr (Or.inl (Exists.intro o (Exists.intro pt (And.intro ho (And.intro hpt.1 hr)))))))

/- 3. Core judgment soundness (engCoreLoopWith_sound) -/
theorem cArgsOk_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G : Ctx} {D : Delta} {fc : FailCode} {nl nt rem : Nat} {xs : List GenericArg}
    (h : (cArgsOk c G D fc nl nt xs rem).val = .t) : exists r, argsOk (HasWf p ts r G D) G nl nt xs := by
  dsimp only [cArgsOk] at h; cases ha : engArityEq nl nt xs with
  | false => simp only [ha] at h; exact nomatch h
  | true =>
    simp only [ha] at h; refine rank_argsOk (And.intro (engArityEq_sound ha) fun a ma => ?_)
    let .intro r hr := engKAll_t (engKSetCode_t h) a ma
    cases a with
    | lt l => exact engLtWf_sound G l (engKBool_t hr) | const _ => trivial | ty t => exact hc.1 G D t r hr
private theorem cSubLtVar_sound {G D v a b} (h : cSubLtVar G D v a b = true) : subLtByVar G D v a b := by
  cases v with
  | bivar => trivial | cov => exact checkLtGe_sound h | contra => exact checkLtGe_sound h
  | inv => let .intro h1 h2 := andB_true h; exact And.intro (checkLtGe_sound h1) (checkLtGe_sound h2)
private theorem cSubArgs_adt {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) (G : Ctx) (D : Delta) (pol : Polarity) (v : AdtVarTable) (aid : Nat) :
    forall li ti rem xs ys, (cSubArgs c (adtLtVariance v aid) (adtTyVariance v aid) G D pol li ti rem xs ys).val = .t ->
      exists r, subAdtArgs (rulesAt p ts true r) G D pol v aid li ti xs ys
  | _, _, _, [], [], _ => Exists.intro 0 trivial
  | li, ti, rem, .lt a :: r1, .lt b :: r2, h =>
    let .intro h1 h2 := engKAnd_t h; let .intro r hr := cSubArgs_adt hc G D pol v aid (li + 1) ti _ r1 r2 h2
    Exists.intro r (And.intro (cSubLtVar_sound (engKBool_t h1)) hr)
  | li, ti, rem, .const a :: r1, .const b :: r2, h =>
    let .intro h1 h2 := engKAnd_t h; let .intro r hr := cSubArgs_adt hc G D pol v aid li ti _ r1 r2 h2
    Exists.intro r (And.intro (beqConstVal_eq a b (engKBool_t h1)) hr)
  | li, ti, rem, .ty a :: r1, .ty b :: r2, h => by
    let .intro h1 h2 := engKAnd_t h; let .intro rr hrr := cSubArgs_adt hc G D pol v aid li (ti + 1) _ r1 r2 h2
    have hv : exists r, subTyByVar (rulesAt p ts true r) G D pol (adtTyVariance v aid ti) a b := by
      dsimp only [cSubTyVar] at h1; cases hv0 : adtTyVariance v aid ti with
      | bivar => exact Exists.intro 0 trivial
      | cov => simp only [hv0] at h1; exact hc.2.2.1 G D pol a b rem h1
      | contra => simp only [hv0] at h1; exact hc.2.2.1 G D pol.flip b a rem h1
      | inv => simp only [hv0] at h1; let .intro a1 a2 := engKAnd_t h1; exact rank2 (fun _ _ hl x => sub_mono hl x) (fun _ _ hl x => sub_mono hl x) (hc.2.2.1 _ _ _ _ _ _ a1) (hc.2.2.1 _ _ _ _ _ _ a2)
    let .intro r0 hr0 := hv
    exact Exists.intro (max r0 rr) (And.intro (match adtTyVariance v aid ti, hr0 with
      | .bivar, x => x | .cov, x => sub_mono (Nat.le_max_left _ _) x | .contra, x => sub_mono (Nat.le_max_left _ _) x
      | .inv, x => And.intro (sub_mono (Nat.le_max_left _ _) x.1) (sub_mono (Nat.le_max_left _ _) x.2))
      (subAdtArgs_mono (rulesLoop_mono p ts _ (Nat.le_max_right _ _)) G D pol v aid _ _ _ _ hrr))
  | _, _, _, [], _ :: _, h | _, _, _, .lt _ :: _, [], h | _, _, _, .ty _ :: _, [], h | _, _, _, .const _ :: _, [], h | _, _, _, .lt _ :: _, .ty _ :: _, h | _, _, _, .lt _ :: _, .const _ :: _, h
  | _, _, _, .ty _ :: _, .lt _ :: _, h | _, _, _, .ty _ :: _, .const _ :: _, h | _, _, _, .const _ :: _, .lt _ :: _, h | _, _, _, .const _ :: _, .ty _ :: _, h => by cases h
private theorem cSubArgs_inv {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) (G : Ctx) (D : Delta) (pol : Polarity) :
    forall li ti rem xs ys, (cSubArgs c (fun _ => .inv) (fun _ => .inv) G D pol li ti rem xs ys).val = .t ->
      exists r, subArgsInv (rulesAt p ts true r) G D pol xs ys
  | _, _, _, [], [], _ => Exists.intro 0 trivial
  | li, ti, _, .lt _ :: r1, .lt _ :: r2, h =>
    let .intro h1 h2 := engKAnd_t h; let .intro r hr := cSubArgs_inv hc G D pol (li + 1) ti _ r1 r2 h2
    Exists.intro r (And.intro (cSubLtVar_sound (engKBool_t h1)) hr)
  | li, ti, _, .const a :: r1, .const b :: r2, h =>
    let .intro h1 h2 := engKAnd_t h; let .intro r hr := cSubArgs_inv hc G D pol li ti _ r1 r2 h2
    Exists.intro r (And.intro (beqConstVal_eq a b (engKBool_t h1)) hr)
  | li, ti, _, .ty _ :: r1, .ty _ :: r2, h =>
    let .intro h1 h2 := engKAnd_t h; let .intro a1 a2 := engKAnd_t h1
    let .intro r1' hr1 := hc.2.2.1 _ _ _ _ _ _ a1; let .intro r2' hr2 := hc.2.2.1 _ _ _ _ _ _ a2
    let .intro rr hrr := cSubArgs_inv hc G D pol li (ti + 1) _ r1 r2 h2
    Exists.intro (max (max r1' r2') rr) (And.intro
      (And.intro (sub_mono (by omega) hr1) (sub_mono (by omega) hr2))
      (subArgsInv_mono (rulesLoop_mono p ts _ (by omega)) G D pol _ _ hrr))
  | _, _, _, [], _ :: _, h | _, _, _, .lt _ :: _, [], h | _, _, _, .ty _ :: _, [], h | _, _, _, .const _ :: _, [], h | _, _, _, .lt _ :: _, .ty _ :: _, h | _, _, _, .lt _ :: _, .const _ :: _, h
  | _, _, _, .ty _ :: _, .lt _ :: _, h | _, _, _, .ty _ :: _, .const _ :: _, h | _, _, _, .const _ :: _, .lt _ :: _, h | _, _, _, .const _ :: _, .ty _ :: _, h => by cases h
private theorem cHasAssocEq_sound {f : Ty -> Ty -> Nat -> KRes} {qtr aid : Nat} {u2 : Ty} :
    forall {pool rem}, (cHasAssocEq f qtr aid u2 rem pool).val = .t -> exists u1 r, List.Mem (.mk qtr aid u1) pool /\ (f u1 u2 r).val = .t
  | [], _, h => nomatch h
  | .mk d a u1 :: r, rem, h => by
    dsimp only [cHasAssocEq] at h; cases hb : engAndB (Nat.beq d qtr) (Nat.beq a aid) with
    | false => simp only [hb] at h; let .intro u (.intro k hk) := cHasAssocEq_sound h; exact Exists.intro u (Exists.intro k (And.intro (List.Mem.tail _ hk.1) hk.2))
    | true => simp only [hb] at h; cases engKOr_t h with
      | inl h1 => let .intro e1 e2 := andB_true hb; rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2]; exact Exists.intro u1 (Exists.intro rem (And.intro (List.Mem.head r) h1))
      | inr h2 => let .intro u (.intro k hk) := cHasAssocEq_sound h2; exact Exists.intro u (Exists.intro k (And.intro (List.Mem.tail _ hk.1) hk.2))
private theorem engFindAbExact_sound {qtr aid : Nat} {u2 : Ty} :
    forall {pool}, engFindAbExact qtr aid u2 pool = true -> hasMatchingAssoc (fun x y => x = y) pool qtr aid u2
  | [], h => nomatch h
  | .mk d a u1 :: r, h => by
    dsimp only [engFindAbExact] at h; cases hb : engAndB (Nat.beq d qtr) (engAndB (Nat.beq a aid) (beqTy u1 u2)) with
    | true => let .intro e1 e2 := andB_true hb; let .intro e3 e4 := andB_true e2; rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e3, beqTy_eq _ _ e4]; exact Exists.intro u2 (And.intro (List.Mem.head r) rfl)
    | false => simp only [hb] at h; let .intro u hu := engFindAbExact_sound h; exact Exists.intro u (And.intro (List.Mem.tail _ hu.1) hu.2)
private theorem engMatchAbExact_sound {pool : List AssocBinding} :
    forall {ab}, engMatchAbExact pool ab = true -> listAll (fun x => match x with | .mk qtr aid u2 => hasMatchingAssoc (fun a b => a = b) pool qtr aid u2) ab
  | [], _, _, m => nomatch m
  | .mk _ _ _ :: r, h, x, m =>
    let .intro h1 h2 := andB_true h; by cases m with | head => exact engFindAbExact_sound h1 | tail _ mt => exact engMatchAbExact_sound h2 x mt
private theorem engFindTB_sound {s tr ta ab} :
    forall {D}, engFindTB s tr ta ab D = true ->
      exists ab0, List.Mem (.traitBound s (.mk .empty tr ta ab0)) D /\
        listAll (fun x => match x with | .mk qtr aid u2 => hasMatchingAssoc (fun a b => a = b) ab0 qtr aid u2) ab
  | [], h => nomatch h
  | .traitBound s0 (.mk (.mk 0 []) tr0 ta0 ab0) :: r, h => by
    dsimp only [engFindTB] at h
    cases hb : engAndB (Nat.beq tr0 tr) (engAndB (beqTy s0 s) (engAndB (beqGenericArgs ta0 ta) (engMatchAbExact ab0 ab))) with
    | true =>
      let .intro e1 e2 := andB_true hb; let .intro e3 e4 := andB_true e2; let .intro e5 e6 := andB_true e4
      rw [Nat.eq_of_beq_eq_true e1, beqTy_eq _ _ e3, beqArgs_eq _ _ e5]; exact Exists.intro ab0 (And.intro (List.Mem.head r) (engMatchAbExact_sound e6))
    | false => simp only [hb] at h; let .intro ab1 hab := engFindTB_sound h; exact Exists.intro ab1 (And.intro (List.Mem.tail _ hab.1) hab.2)
  | .traitBound _ (.mk (.mk 0 (_ :: _)) _ _ _) :: r, h | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _) :: r, h
  | .outlivesLt .. :: r, h | .outlivesTy .. :: r, h | .projEq .. :: r, h | .wf .. :: r, h | .sized .. :: r, h | .forAll .. :: r, h | .impossible :: r, h =>
    by dsimp only [engFindTB] at h; let .intro ab1 hab := engFindTB_sound h; exact Exists.intro ab1 (And.intro (List.Mem.tail _ hab.1) hab.2)
private theorem engCheckImplAb_sound {p : Prog} {ts : TraitSystem p} {res : EngResolver}
    {toId : Nat -> Ty -> List GenericArg -> ts.ImplId} (hrs : ResolverSound p ts res toId)
    {id : Nat} {s : Ty} {ta : List GenericArg} {im : ImplDef} {ls : List Lt} {tys : List Ty} :
    forall {ab}, engCheckImplAb res id s ta im ls tys ab = true ->
      listAll (fun x => match x with | .mk _ aid u2 => exists iab u0, findImplAssoc aid im.abinds = some iab /\ substItemTy ls tys iab.rhs = u2 /\ ts.assocOf (toId id s ta) aid [] = some u0) ab
  | [], _, _, m => nomatch m
  | .mk _ aid u2 :: r, h, x, m => by
    dsimp only [engCheckImplAb] at h; rw [engFindImplAssoc_eq] at h
    cases hf : findImplAssoc aid im.abinds with
    | none => simp only [hf] at h; exact nomatch h
    | some iab =>
      simp only [hf] at h
      cases hb : engAndB (beqTy (substItemTy ls tys iab.rhs) u2) (engOptSome (res.assocOf id s ta aid [])) with
      | false => simp only [hb] at h; exact nomatch h
      | true =>
        simp only [hb] at h; cases m with
        | head =>
          let .intro e1 e2 := andB_true hb; let .intro u0 hu0 := engOptSome_eq _ e2
          let .intro u' hu' := hrs.2 id aid s ta [] u0 hu0
          exact Exists.intro iab (Exists.intro u' (And.intro hf (And.intro (beqTy_eq _ _ e1) hu')))
        | tail _ mt => exact engCheckImplAb_sound hrs h x mt
private theorem engCollectAb_mem {tr aid : Nat} : forall {xs : List AssocBinding} {u : Ty}, List.Mem u (engCollectAb tr aid xs) -> List.Mem (.mk tr aid u) xs
  | [], _, m => nomatch m
  | .mk d a u0 :: r, u, m => by
    dsimp only [engCollectAb] at m; cases hb : engAndB (Nat.beq d tr) (Nat.beq a aid) with
    | false => simp only [hb] at m; exact List.Mem.tail _ (engCollectAb_mem m)
    | true => simp only [hb] at m; cases m with
      | head => let .intro e1 e2 := andB_true hb; rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2]; exact List.Mem.head r
      | tail _ mt => exact List.Mem.tail _ (engCollectAb_mem mt)
private theorem engFindProjEqIn_sound {p : Prog} {ts : TraitSystem p} {G : Ctx} {s tr ta aid ga rhs} :
    forall {D}, List.Mem rhs (engFindProjEqIn s tr ta aid ga D) -> entailsCore p ts (rulesAt p ts true 0) G D .soundness (.projEq s tr ta aid ga rhs)
  | [], m => nomatch m
  | .projEq s0 tr0 ta0 aid0 ga0 rhs0 :: r, m => by
    dsimp only [engFindProjEqIn] at m
    have tailCase : List.Mem rhs (engFindProjEqIn s tr ta aid ga r) -> entailsCore p ts (rulesAt p ts true 0) G (.projEq s0 tr0 ta0 aid0 ga0 rhs0 :: r) .soundness (.projEq s tr ta aid ga rhs) := fun mt => match engFindProjEqIn_sound (p := p) (ts := ts) (G := G) mt with
      | .inl a => Or.inl (List.Mem.tail _ a)
      | .inr (.inl (.intro h1 (.intro ab0 (.intro h2 h3)))) => Or.inr (Or.inl (And.intro h1 (Exists.intro ab0 (And.intro (List.Mem.tail _ h2) h3))))
      | .inr (.inr c) => False.elim c
    cases hb : engAndB (Nat.beq tr0 tr) (engAndB (Nat.beq aid0 aid) (engAndB (beqTy s0 s) (engAndB (beqGenericArgs ta0 ta) (beqGenericArgs ga0 ga)))) with
    | false => simp only [hb] at m; exact tailCase m
    | true => simp only [hb] at m; cases m with
      | head =>
        let .intro e1 e2 := andB_true hb; let .intro e3 e4 := andB_true e2; let .intro e5 e6 := andB_true e4; let .intro e7 e8 := andB_true e6
        rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e3, beqTy_eq _ _ e5, beqArgs_eq _ _ e7, beqArgs_eq _ _ e8]; exact Or.inl (List.Mem.head r)
      | tail _ mt => exact tailCase mt
  | .traitBound s0 (.mk (.mk 0 []) tr0 ta0 ab0) :: r, m => by
    dsimp only [engFindProjEqIn] at m
    have tailCase : List.Mem rhs (engFindProjEqIn s tr ta aid ga r) -> entailsCore p ts (rulesAt p ts true 0) G (.traitBound s0 (.mk (.mk 0 []) tr0 ta0 ab0) :: r) .soundness (.projEq s tr ta aid ga rhs) := fun mt => match engFindProjEqIn_sound (p := p) (ts := ts) (G := G) mt with
      | .inl a => Or.inl (List.Mem.tail _ a)
      | .inr (.inl (.intro h1 (.intro ab1 (.intro h2 h3)))) => Or.inr (Or.inl (And.intro h1 (Exists.intro ab1 (And.intro (List.Mem.tail _ h2) h3))))
      | .inr (.inr c) => False.elim c
    cases ga with
    | cons _ _ => exact tailCase m
    | nil => cases hb : engAndB (Nat.beq tr0 tr) (engAndB (beqTy s0 s) (beqGenericArgs ta0 ta)) with
      | false => simp only [hb] at m; exact tailCase m
      | true => simp only [hb] at m; cases List.mem_append.mp m with
        | inr mt => exact tailCase mt
        | inl mh =>
          let .intro e1 e2 := andB_true hb; let .intro e3 e4 := andB_true e2
          rw [Nat.eq_of_beq_eq_true e1, beqTy_eq _ _ e3, beqArgs_eq _ _ e4]
          exact Or.inr (Or.inl (And.intro rfl (Exists.intro ab0 (And.intro (List.Mem.head r) (engCollectAb_mem mh)))))
  | .traitBound _ (.mk (.mk 0 (_ :: _)) _ _ _) :: r, m | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _) :: r, m
  | .outlivesLt .. :: r, m | .outlivesTy .. :: r, m | .wf .. :: r, m | .sized .. :: r, m | .forAll .. :: r, m | .impossible :: r, m => by
    dsimp only [engFindProjEqIn] at m
    cases engFindProjEqIn_sound (p := p) (ts := ts) (G := G) m with
    | inl a => exact Or.inl (List.Mem.tail _ a)
    | inr x => cases x with
      | inl y => exact Or.inr (Or.inl (And.intro y.1 (let .intro ab0 hy := y.2; Exists.intro ab0 (And.intro (List.Mem.tail _ hy.1) hy.2))))
      | inr c => exact False.elim c
private theorem engDirectOutTy_sound {G D t l} :
    forall {xs}, (forall y, List.Mem y xs -> List.Mem y D) -> engCheckDirectOutlivesTy G D t l xs = true ->
      (exists l0, List.Mem (.outlivesTy t l0) D /\ LtGe G D l0 l) \/
      (exists t0 l0, List.Mem (.outlivesTy t0 l0) D /\ List.Mem (.outlivesTy t l0) (decomposeOutlivesTy l0 t0) /\ LtGe G D l0 l)
  | [], _, h => nomatch h
  | .outlivesTy t0 l0 :: r, hsub, h => by
    dsimp only [engCheckDirectOutlivesTy] at h
    cases hb : engAndB (checkLtGe G D l0 l) (engOrB (beqTy t0 t) (engMemPred (.outlivesTy t l0) (engDecompOutTy l0 t0))) with
    | false => simp only [hb] at h; exact engDirectOutTy_sound (fun y my => hsub y (List.Mem.tail _ my)) h
    | true =>
      let .intro hge ho := andB_true hb; have hm := hsub _ (List.Mem.head r)
      cases orB_true ho with
      | inl heq => rw [beqTy_eq _ _ heq] at hm; exact Or.inl (Exists.intro l0 (And.intro hm (checkLtGe_sound hge)))
      | inr hd => have hd' := engMemPred_mem _ _ hd; rw [engDecompOutTy_eq] at hd'; exact Or.inr (Exists.intro t0 (Exists.intro l0 (And.intro hm (And.intro hd' (checkLtGe_sound hge)))))
  | .outlivesLt .. :: r, hsub, h | .traitBound .. :: r, hsub, h | .projEq .. :: r, hsub, h
  | .wf .. :: r, hsub, h | .sized .. :: r, hsub, h | .forAll .. :: r, hsub, h | .impossible :: r, hsub, h => by
    dsimp only [engCheckDirectOutlivesTy] at h; exact engDirectOutTy_sound (fun y my => hsub y (List.Mem.tail _ my)) h
theorem engMatchImpl_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev) {act inFn G D b s tr ta im rem ls tys rOut}
    (h : engMatchImpl prev act inFn G D b s tr ta im rem = .hit ls tys rOut) :
    exists r, implMatches (rulesAt p ts true r) G D b s tr ta im ls tys := by
  dsimp only [engMatchImpl] at h
  cases hb : engAndB (engNotB im.isNeg) (Nat.beq im.traitId tr) with
  | false => simp only [hb] at h; exact nomatch h
  | true =>
    simp only [hb] at h; let .intro hn ht := andB_true hb
    let .intro th (.intro r1 (.intro hlen (.intro hwth htf))) :=
      engSearchImplTheta_hit _ (engSlotCandsExact_wf G inFn _ ) _ im.arityLt 0 [] rem ls tys rOut (fun _ m => nomatch m) h
    split at htf
    . exact nomatch htf
    . rename_i heq; let .intro hs hta := andB_true heq
      split at htf
      . cases htf; rename_i hcr
        let .intro rc hrc := rank_ent_of (p := p) (ts := ts) (G := G) (D := D) (b := b) (fun cl => substItemPred ls _ cl) fun cl mcl =>
          let .intro k hk := engKAll_t hcr cl mcl; hp.2.1 _ _ _ _ _ _ k hk
        exact Exists.intro rc (And.intro (notB_true hn) (And.intro (Nat.eq_of_beq_eq_true ht)
          (And.intro (by dsimp only [List.length] at hlen; rw [Nat.zero_add] at hlen; exact hlen) (And.intro (engBuildSubst_len _ _ _ 0 im.arityTy)
            (And.intro hwth (And.intro (beqTy_eq _ _ hs) (And.intro (beqArgs_eq _ _ hta) hrc)))))))
      . exact nomatch htf
      . exact nomatch htf
private theorem engTryInst_forAll {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev) {act cl G D b bd body th q c rem}
    (hne : Not (q = .impossible)) (hmem : List.Mem (.forAll bd body) D)
    (hl : th.length = bd.arity) (hw : listAll (LtWf G) th)
    (h : (engTryInstOne prev act cl G D b bd (openLtPred th body) th q c rem).val = .t) : ExEnt p ts G D b q := by
  dsimp only [engTryInstOne] at h; cases hm : engMemPred (openLtPred th body) D with
  | true => simp only [hm] at h; exact nomatch h
  | false =>
    simp only [hm] at h; let .intro h1 h23 := engKAnd_t h; let .intro h2 h3 := engKAnd_t h23
    let .intro rg hrg := rank_instGuard hl hw fun g mg => let .intro k hk := engKAll_t h1 g mg; hp.2.1 _ _ _ _ _ _ k hk
    let .intro rw0 hrw0 := rank_ent_of (p := p) (ts := ts) (G := G) (D := D) (b := b) id (xs := extractRefWfPred (openLtPred th body)) fun g mg =>
      let .intro k hk := engKAll_t h2 g (by rw [engExtractRefWfPred_eq]; exact mg); hp.2.1 _ _ _ _ _ _ k hk
    let .intro rq hrq := hp.2.1 _ _ _ _ _ _ _ h3
    refine Exists.intro (max (max rg rw0) rq + 1) ?_
    cases q with | impossible => exact False.elim (hne rfl) | outlivesLt | outlivesTy | traitBound | projEq | wf | sized | forAll =>
      exact Or.inr (Or.inl (Exists.intro bd (Exists.intro body (Exists.intro th (And.intro hmem
        (And.intro (instGuardOk_mono (rulesLoop_mono p ts _ (by omega)) hrg)
          (And.intro (listAll_imp (fun _ => ent_mono (by omega)) hrw0) (ent_mono (by omega) hrq))))))))
private theorem engTryInst_hrtb {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev) {act cl G D b s bd tr ta ab th q c rem}
    (hne : Not (q = .impossible)) (hneB : 0 < bd.arity \/ Not (bd.guards = []))
    (hmem : List.Mem (.traitBound s (.mk bd tr ta ab)) D) (hl : th.length = bd.arity) (hw : listAll (LtWf G) th)
    (h : (engTryInstOne prev act cl G D b bd (.traitBound s (.mk .empty tr (openLtArgs th ta) (openLtABinds th ab))) th q c rem).val = .t) :
    ExEnt p ts G D b q := by
  dsimp only [engTryInstOne] at h; cases hm : engMemPred (.traitBound s (.mk .empty tr (openLtArgs th ta) (openLtABinds th ab))) D with
  | true => simp only [hm] at h; exact nomatch h
  | false =>
    simp only [hm] at h; let .intro h1 h23 := engKAnd_t h; let .intro h2 h3 := engKAnd_t h23
    let .intro rg hrg := rank_instGuard hl hw fun g mg => let .intro k hk := engKAll_t h1 g mg; hp.2.1 _ _ _ _ _ _ k hk
    let .intro rw0 hrw0 := rank_ent_of (p := p) (ts := ts) (G := G) (D := D) (b := b) id (xs := extractRefWfPred (.traitBound s (.mk .empty tr (openLtArgs th ta) (openLtABinds th ab)))) fun g mg =>
      let .intro k hk := engKAll_t h2 g (by rw [engExtractRefWfPred_eq]; exact mg); hp.2.1 _ _ _ _ _ _ k hk
    let .intro rq hrq := hp.2.1 _ _ _ _ _ _ _ h3
    refine Exists.intro (max (max rg rw0) rq + 1) ?_
    cases q with | impossible => exact False.elim (hne rfl) | outlivesLt | outlivesTy | traitBound | projEq | wf | sized | forAll =>
      exact Or.inr (Or.inr (Or.inl (Exists.intro s (Exists.intro bd (Exists.intro tr (Exists.intro ta (Exists.intro ab (Exists.intro th
        (And.intro hmem (And.intro hneB (And.intro (instGuardOk_mono (rulesLoop_mono p ts _ (by omega)) hrg)
          (And.intro (listAll_imp (fun _ => ent_mono (by omega)) hrw0) (ent_mono (by omega) hrq)))))))))))))
private theorem engInstDirect_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev) {act cl G D b q} (hne : Not (q = .impossible)) :
    forall {xs rem}, MemSub xs D -> (engInstDirect prev act cl G D b q rem xs).val = .t -> ExEnt p ts G D b q
  | [], _, _, h => nomatch h
  | .forAll bd body :: rest, rem, hsub, h => by
    dsimp only [engInstDirect] at h; cases engKOr_t h with
    | inr h2 => exact engInstDirect_sound hp hne (fun y my => hsub y (List.Mem.tail _ my)) h2
    | inl h1 =>
      cases ht : Nat.beq (engPredTag body) (engPredTag q) with
      | false => simp only [ht] at h1; exact nomatch h1
      | true =>
        simp only [ht] at h1; split at h1
        . exact nomatch h1
        . rename_i hw; exact engTryInst_forAll hp hne (hsub _ (List.Mem.head rest)) (engBuildSubst_len _ _ _ 0 bd.arity) (engAllLtWf_sound G hw) h1
  | .traitBound s (.mk bd tr ta ab) :: rest, rem, hsub, h => by
    dsimp only [engInstDirect] at h; cases engKOr_t h with
    | inr h2 => exact engInstDirect_sound hp hne (fun y my => hsub y (List.Mem.tail _ my)) h2
    | inl h1 =>
      cases ho : engOrB (engIsEmptyBinder bd) (engNotB (Nat.beq (engPredTag q) 2)) with
      | true => simp only [ho] at h1; exact nomatch h1
      | false =>
        have heb : engIsEmptyBinder bd = false := by cases h0 : engIsEmptyBinder bd <;> first | rfl | (rw [h0] at ho; exact nomatch ho)
        simp only [ho] at h1; split at h1
        . exact nomatch h1
        . rename_i hw; exact engTryInst_hrtb hp hne (engIsEmptyBinder_false heb) (hsub _ (List.Mem.head rest)) (engBuildSubst_len _ _ _ 0 bd.arity) (engAllLtWf_sound G hw) h1
  | .outlivesLt .. :: r, _, hsub, h | .outlivesTy .. :: r, _, hsub, h | .projEq .. :: r, _, hsub, h
  | .wf .. :: r, _, hsub, h | .sized .. :: r, _, hsub, h | .impossible :: r, _, hsub, h => by
    dsimp only [engInstDirect] at h; exact engInstDirect_sound hp hne (fun y my => hsub y (List.Mem.tail _ my)) h
private theorem engInstChain_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev) {act cl' inFn G D b q} (hne : Not (q = .impossible)) :
    forall {xs rem}, MemSub xs D -> (engInstChain prev act cl' inFn G D b q rem xs).val = .t -> ExEnt p ts G D b q
  | [], _, _, h => nomatch h
  | .forAll bd body :: rest, rem, hsub, h => by
    dsimp only [engInstChain] at h; cases engKOr_t h with
    | inr h2 => exact engInstChain_sound hp hne (fun y my => hsub y (List.Mem.tail _ my)) h2
    | inl h1 =>
      let .intro sb hsb := engCappedSearch_t h1
      let .intro th (.intro _ (.intro hl (.intro hw ht))) := engSearchTheta_t G inFn .outlives _ _ bd.arity 0 [] sb (fun _ m => nomatch m) hsb
      exact engTryInst_forAll hp hne (hsub _ (List.Mem.head rest)) (by dsimp only [List.length] at hl; rw [Nat.zero_add] at hl; exact hl) hw ht
  | .traitBound s (.mk bd tr ta ab) :: rest, rem, hsub, h => by
    dsimp only [engInstChain] at h; cases heb : engIsEmptyBinder bd with
    | true => simp only [heb] at h; exact engInstChain_sound hp hne (fun y my => hsub y (List.Mem.tail _ my)) h
    | false =>
      simp only [heb] at h; cases engKOr_t h with
      | inr h2 => exact engInstChain_sound hp hne (fun y my => hsub y (List.Mem.tail _ my)) h2
      | inl h1 =>
        let .intro sb hsb := engCappedSearch_t h1
        let .intro th (.intro _ (.intro hl (.intro hw ht))) := engSearchTheta_t G inFn .traitBound _ _ bd.arity 0 [] sb (fun _ m => nomatch m) hsb
        exact engTryInst_hrtb hp hne (engIsEmptyBinder_false heb) (hsub _ (List.Mem.head rest)) (by dsimp only [List.length] at hl; rw [Nat.zero_add] at hl; exact hl) hw ht
  | .outlivesLt .. :: r, _, hsub, h | .outlivesTy .. :: r, _, hsub, h | .projEq .. :: r, _, hsub, h
  | .wf .. :: r, _, hsub, h | .sized .. :: r, _, hsub, h | .impossible :: r, _, hsub, h => by
    dsimp only [engInstChain] at h; exact engInstChain_sound hp hne (fun y my => hsub y (List.Mem.tail _ my)) h
private theorem cInstPreds_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev) {act cl inFn G D b q rem}
    (hne : Not (q = .impossible)) (h : (cInstPreds prev act cl inFn G D b q rem).val = .t) : ExEnt p ts G D b q := by
  cases engKOr_t h with
  | inl h1 => exact engInstDirect_sound hp hne (fun _ x => x) h1
  | inr h2 => cases cl with | zero => exact nomatch h2 | succ _ => exact engInstChain_sound hp hne (fun _ x => x) h2
private theorem engNormDeep_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev) {actN G D t u rem v rOut}
    (hn : ExNorm p ts G D t u) (h : engNormDeep prev actN G D u rem = .hit v rOut) : ExNorm p ts G D t v := by
  dsimp only [engNormDeep] at h; cases hpr : engTyHasProj u with
  | false => simp only [hpr] at h; cases h; exact hn
  | true => simp only [hpr] at h; cases hr : prev.norm actN G D u rem with
    | miss _ | unk _ => simp only [hr] at h; cases h; exact hn
    | hit w rw0 =>
      simp only [hr] at h; have heq : w = v := NormRes.hit.inj h |>.1; subst heq
      let .intro r1 h1 := hn; let .intro r2 h2 := hp.2.2.2 actN G D u rem w rw0 hr
      exact Exists.intro (max r1 r2 + 1) (Or.inl (Exists.intro u (And.intro (norm_mono (Nat.le_max_left _ _) h1) (norm_mono (Nat.le_max_right _ _) h2))))
private theorem engFindGuardedProjEq_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev) {inFn G D s tr aid ta ga} :
    forall {xs rem u rOut}, MemSub xs D -> engFindGuardedProjEq prev inFn G D s tr aid ta ga rem xs = .hit u rOut ->
      ExEnt p ts G D .soundness (.projEq s tr ta aid ga u)
  | [], _, _, _, _, h => nomatch h
  | .forAll bd (.projEq s0 tr0 ta0 aid0 ga0 rhs0) :: rest, rem, u, rOut, hsub, h => by
    dsimp only [engFindGuardedProjEq] at h
    cases hb : engAndB (Nat.beq tr0 tr) (Nat.beq aid0 aid) with
    | false => simp only [hb] at h; exact engFindGuardedProjEq_sound hp (fun y my => hsub y (List.Mem.tail _ my)) h
    | true =>
      simp only [hb] at h; let .intro etr eaid := andB_true hb
      split at h
      . rename_i v rv hs; cases h
        let .intro th (.intro r1 (.intro hlen (.intro hwth htf))) := engSearchNormTheta_hit G inFn _ _ bd.arity 0 [] rem u rOut (fun _ m => nomatch m) hs
        split at htf
        . exact nomatch htf
        . rename_i heq; let .intro es0 e2 := andB_true heq; let .intro eta0 ega0 := andB_true e2
          split at htf
          . cases htf; rename_i hgr; let .intro hg1 hg2 := engKAnd_t hgr
            let .intro rg hrg := rank_instGuard (by dsimp only [List.length] at hlen; rw [Nat.zero_add] at hlen; exact hlen) hwth fun g mg => let .intro k hk := engKAll_t hg1 g mg; hp.2.1 _ _ _ _ _ _ k hk
            let .intro rw0 hrw0 := rank_ent_of (p := p) (ts := ts) (G := G) (D := D) (b := .soundness) id (xs := extractRefWfPred (openLtPred th (.projEq s0 tr0 ta0 aid0 ga0 rhs0))) fun g mg =>
              let .intro k hk := engKAll_t hg2 g (by rw [engExtractRefWfPred_eq]; exact mg); hp.2.1 _ _ _ _ _ _ k hk
            refine Exists.intro (max (max rg rw0) 1 + 1) (Or.inr (Or.inl (Exists.intro bd (Exists.intro _ (Exists.intro th
              (And.intro (hsub _ (List.Mem.head rest)) (And.intro (instGuardOk_mono (rulesLoop_mono p ts _ (by omega)) hrg)
                (And.intro (listAll_imp (fun _ => ent_mono (by omega)) hrw0) ?_))))))))
            refine ent_mono (by omega : 1 <= max (max rg rw0) 1) (Or.inl (Or.inl ?_))
            change List.Mem (.projEq s tr ta aid ga (openLtTy th rhs0)) (.projEq (openLtTy th s0) tr0 (openLtArgs th ta0) aid0 (openLtArgs th ga0) (openLtTy th rhs0) :: D)
            rw [Nat.eq_of_beq_eq_true etr, Nat.eq_of_beq_eq_true eaid, beqTy_eq _ _ es0, beqArgs_eq _ _ eta0, beqArgs_eq _ _ ega0]; exact List.Mem.head D
          . exact nomatch htf
          . exact nomatch htf
      . exact engFindGuardedProjEq_sound hp (fun y my => hsub y (List.Mem.tail _ my)) h
      . exact nomatch h
  | .forAll _ (.outlivesLt ..) :: r, _, _, _, hsub, h | .forAll _ (.outlivesTy ..) :: r, _, _, _, hsub, h
  | .forAll _ (.traitBound ..) :: r, _, _, _, hsub, h | .forAll _ (.wf ..) :: r, _, _, _, hsub, h
  | .forAll _ (.sized ..) :: r, _, _, _, hsub, h | .forAll _ (.forAll ..) :: r, _, _, _, hsub, h
  | .forAll _ .impossible :: r, _, _, _, hsub, h | .outlivesLt .. :: r, _, _, _, hsub, h
  | .outlivesTy .. :: r, _, _, _, hsub, h | .traitBound .. :: r, _, _, _, hsub, h
  | .projEq .. :: r, _, _, _, hsub, h | .wf .. :: r, _, _, _, hsub, h
  | .sized .. :: r, _, _, _, hsub, h | .impossible :: r, _, _, _, hsub, h => by
    dsimp only [engFindGuardedProjEq] at h; exact engFindGuardedProjEq_sound hp (fun y my => hsub y (List.Mem.tail _ my)) h

private theorem cDynAssocItemBounds_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev)
    (G : Ctx) (D : Delta) (s : Ty) (qtr : TraitId) (qta : List GenericArg) (aid : AssocId) (rhs : Ty) (rem : Nat)
    (h : (cDynAssocItemBounds p prev G D s qtr qta aid rhs rem).val = .t) :
    exists r, dynAssocItemBoundsOk p (rulesAt p ts true r) G D s qtr qta aid rhs := by
  dsimp only [cDynAssocItemBounds, dynAssocItemBoundsOk, engTrait] at h |-; rw [engArrOpt_eq] at h
  cases hq : arrGet? p.traits qtr with
  | none => exact Exists.intro 0 trivial
  | some qtd =>
    simp only [hq, engGetOpt_eq] at h |-
    cases ha : listGetOpt qtd.assocs aid with
    | none => exact Exists.intro 0 trivial
    | some ad =>
      simp only [ha] at h |-
      cases hb : engAndB (Nat.beq ad.arityLt 0) (Nat.beq ad.arityTy 0) with
      | false =>
        have hba : (Nat.beq ad.arityLt 0 && Nat.beq ad.arityTy 0) = false := by
          cases h1 : Nat.beq ad.arityLt 0 <;> cases h2 : Nat.beq ad.arityTy 0 <;> simp only [h1, h2, engAndB] at hb |- <;> first | rfl | exact nomatch hb
        exact Exists.intro 0 (by simp only [hba, Bool.false_eq_true, ite_false])
      | true =>
        simp only [hb] at h
        let .intro h1 h2 := andB_true hb
        simp only [h1, h2, Bool.and_self, ite_true]
        exact rank_ent_of _ fun ib m =>
          let .intro k hk := engKAll_t (engKSetCode_t h) ib m; hp.2.1 _ _ _ _ _ _ k hk
private theorem cDynClauseEnt_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev)
    (G : Ctx) (D : Delta) (ci : Pred) (rem : Nat) (h : (cDynClauseEnt prev G D ci rem).val = .t) :
    exists r, match ci with
      | .forAll cbd cbody => let oe2 := openEnv G D cbd; let cbody' := openLtPred oe2.2.2 cbody; (rulesAt p ts true r).entails oe2.1 (oe2.2.1 ++ extractRefWfPred cbody') .soundness cbody'
      | _ => (rulesAt p ts true r).entails G (D ++ extractRefWfPred ci) .soundness ci := by
  cases ci with
  | forAll cbd cbody =>
    dsimp only [cDynClauseEnt] at h; rw [engOpenEnv_eq, engExtractRefWfPred_eq] at h
    exact hp.2.1 _ _ _ _ _ _ _ (engKSetCode_t h)
  | _ =>
    dsimp only [cDynClauseEnt] at h; rw [engExtractRefWfPred_eq] at h
    exact hp.2.1 _ _ _ _ _ _ _ (engKSetCode_t h)
private theorem cDynClause_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev)
    (G : Ctx) (D : Delta) (s : Ty) (si : Nat) (sa : List GenericArg) (c : Pred) (rem : Nat)
    (h : (cDynClause p prev G D s si sa c rem).val = .t) :
    exists r, dynClauseOk p (rulesAt p ts true r) G D s si sa c := by
  cases c with
  | projEq st qtr qta aid ga rhs =>
    cases st with
    | tvar k => cases ga with
      | nil =>
        dsimp only [cDynClause, dynClauseOk] at h |-
        cases hb : Nat.beq k si with
        | true =>
          simp only [hb, ite_true] at h |-
          let .intro h1 h2 := engKAnd_t h
          let .intro r1 hr1 := hp.1 _ _ _ _ (engKSetCode_t h1)
          let .intro r2 hr2 := cDynAssocItemBounds_sound hp G D s qtr _ aid _ _ h2
          exact Exists.intro (max r1 r2) (And.intro (wf_mono (by omega) hr1) (dynAssocItemBoundsOk_mono (rulesLoop_mono p ts _ (by omega)) _ _ _ _ _ _ _ hr2))
        | false =>
          simp only [hb, Bool.false_eq_true, ite_false] at h |-; rw [engExtractRefWfPred_eq] at h
          exact hp.2.1 _ _ _ _ _ _ _ (engKSetCode_t h)
      | cons _ _ => exact cDynClauseEnt_sound hp G D _ rem h
    | _ => exact cDynClauseEnt_sound hp G D _ rem h
  | _ => exact cDynClauseEnt_sound hp G D _ rem h
private theorem cDynVtable_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev)
    (G : Ctx) (D : Delta) (bd : Binder) (trId : TraitId) (ta : List GenericArg) (ab : List AssocBinding) (l : Lt) (rem : Nat)
    (h : (cDynVtable p prev G D bd trId ta ab l rem).val = .t) :
    exists r, dynVtableOk p (rulesAt p ts true r) G D bd trId ta ab l := by
  dsimp only [cDynVtable, dynVtableOk] at h |-; rw [engOpenEnv_eq, engCollectSuperTraits_eq] at h
  let .intro h1 h2 := engKAnd_t h
  let .intro r1 hr1 := listAll_rank (P := fun r (sp : Prod TraitId (List GenericArg)) => match arrGet? p.traits sp.1 with
      | none => True | some td => listAll (dynClauseOk p (rulesAt p ts true r) (openEnv G D bd).1 (openEnv G D bd).2.1 (.dynTrait (.mk .empty trId (openLtArgs (openEnv G D bd).2.2 ta) (openLtABinds (openEnv G D bd).2.2 ab)) l) td.arityTy sp.2) td.clauses)
    (xs := collectSuperTraits p p.traits.size trId (openLtArgs (openEnv G D bd).2.2 ta))
    (fun _ _ sp hl hsp => by
      cases htd : arrGet? p.traits sp.1 with
      | none => trivial
      | some td => simp only [htd] at hsp |-; exact listAll_imp (fun c => dynClauseOk_mono (rulesLoop_mono p ts _ hl) _ _ _ td.arityTy sp.2 c) hsp)
    fun sp m => by
      let .intro k hk := engKAll_t h1 sp m; dsimp only [engTrait] at hk; rw [engArrOpt_eq] at hk
      cases htd : arrGet? p.traits sp.1 with
      | none => exact Exists.intro 0 trivial
      | some td =>
        simp only [htd] at hk |-
        exact listAll_rank (fun _ _ c hl => dynClauseOk_mono (rulesLoop_mono p ts _ hl) _ _ _ td.arityTy sp.2 c) fun c mc =>
          let .intro k2 hk2 := engKAll_t hk c mc; cDynClause_sound hp _ _ _ td.arityTy sp.2 c k2 hk2
  let .intro r2 hr2 := listAll_rank (P := fun r x => match x with
      | .mk qtr aid u => dynAssocItemBoundsOk p (rulesAt p ts true r) (openEnv G D bd).1 (openEnv G D bd).2.1 (.dynTrait (.mk .empty trId (openLtArgs (openEnv G D bd).2.2 ta) (openLtABinds (openEnv G D bd).2.2 ab)) l) qtr (findSuperArgs qtr (collectSuperTraits p p.traits.size trId (openLtArgs (openEnv G D bd).2.2 ta))) aid u)
    (xs := openLtABinds (openEnv G D bd).2.2 ab)
    (fun _ _ x hl hx => by cases x; exact dynAssocItemBoundsOk_mono (rulesLoop_mono p ts _ hl) _ _ _ _ _ _ _ hx)
    fun x m => by
      cases x with | mk qtr aid u =>
      let .intro k hk := engKAll_t h2 _ m; dsimp only at hk |-; rw [engFindSuperArgs_eq] at hk
      exact cDynAssocItemBounds_sound hp _ _ _ qtr _ aid u k hk
  exact Exists.intro (max r1 r2) (And.intro
    (listAll_imp (fun sp hsp => by
      cases htd : arrGet? p.traits sp.1 with
      | none => trivial
      | some td => simp only [htd] at hsp |-; exact listAll_imp (fun c => dynClauseOk_mono (rulesLoop_mono p ts _ (Nat.le_max_left _ _)) _ _ _ td.arityTy sp.2 c) hsp) hr1)
    (listAll_imp (fun x hx => by cases x; exact dynAssocItemBoundsOk_mono (rulesLoop_mono p ts _ (Nat.le_max_right _ _)) _ _ _ _ _ _ _ hx) hr2))

private theorem engWfStep_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev) (G : Ctx) (D : Delta) (t : Ty) (rem : Nat)
    (h : (engWfStep p prev G D t rem).val = .t) : ExWf p ts G D t := by
  cases rem with | zero => exact nomatch h | succ b =>
  cases t with
  | prim _ => exact Exists.intro 1 trivial
  | tvar id => exact Exists.intro 1 (memNat_mem id G.freeTys (engKBool_t h))
  | rawPtr _ u => let .intro r hr := hp.1 G D u b h; exact Exists.intro (r + 1) hr
  | ref l _ u =>
    let .intro h1 h23 := engKAnd_t h; let .intro h2 h3 := engKAnd_t h23
    let .intro r1 hr1 := hp.1 G D u _ h2; let .intro r2 hr2 := hp.2.1 _ _ G D .soundness (.outlivesTy u l) _ (engKSetCode_t h3)
    exact Exists.intro (max r1 r2 + 1) (And.intro (engLtWf_sound G l (engKBool_t h1)) (And.intro (wf_mono (by omega) hr1) (ent_mono (by omega) hr2)))
  | adt id args =>
    dsimp only [engWfStep, engAdt] at h; rw [engArrOpt_eq] at h
    cases ha : arrGet? p.adts id with | none => simp only [ha] at h; exact nomatch h | some a =>
      simp only [ha] at h; let .intro h1 h23 := engKAnd_t h; let .intro h2 h3 := engKAnd_t h23
      let .intro r1 hr1 := cArgsOk_sound hp h1
      let .intro r2 hr2 := rank_ent_of _ fun cl m => let .intro k hk := engKAll_t h2 cl m; hp.2.1 _ _ _ _ _ _ k hk
      let .intro r3 hr3 := rank_wf_of _ fun ft m => let .intro k hk := engKAll_t (engKSetCode_t h3) ft m; hp.1 _ _ _ k hk
      exact Exists.intro (max r1 (max r2 r3) + 1) (Exists.intro a (And.intro ha (And.intro (argsOk_mono (fun _ => wf_mono (by omega)) hr1)
        (And.intro (listAll_imp (fun _ => ent_mono (by omega)) hr2) (listAll_imp (fun _ => wf_mono (by omega)) hr3)))))
  | proj s tr ta aid ga =>
    dsimp only [engWfStep, engTrait] at h; rw [engArrOpt_eq] at h
    cases ht : arrGet? p.traits tr with | none => simp only [ht] at h; exact nomatch h | some td =>
      simp only [ht, engGetOpt_eq] at h; cases had : listGetOpt td.assocs aid with | none => simp only [had] at h; exact nomatch h | some ad =>
        simp only [had] at h; let .intro h1 h := engKAnd_t h; let .intro h2 h := engKAnd_t h
        let .intro h3 h := engKAnd_t h; let .intro h4 h5 := engKAnd_t h
        let .intro r1 hr1 := cArgsOk_sound hp h1; let .intro r2 hr2 := cArgsOk_sound hp h2
        let .intro r3 hr3 := hp.1 _ _ _ _ h3; let .intro r4 hr4 := hp.2.1 _ _ _ _ _ _ _ h4
        let .intro r5 hr5 := rank_ent_of _ fun cl m => let .intro k hk := engKAll_t (engKSetCode_t h5) cl m; hp.2.1 _ _ _ _ _ _ k hk
        let R := max r1 (max r2 (max r3 (max r4 r5)))
        exact Exists.intro (R + 1) (Exists.intro td (Exists.intro ad (And.intro ht (And.intro had (And.intro (argsOk_mono (fun _ => wf_mono (by omega)) hr1)
          (And.intro (argsOk_mono (fun _ => wf_mono (by omega)) hr2) (And.intro (wf_mono (by omega) hr3)
            (And.intro (ent_mono (by omega) hr4) (listAll_imp (fun _ => ent_mono (by omega)) hr5)))))))))
  | dynTrait ptr l =>
    cases ptr with | mk bd tr ta abs =>
    dsimp only [engWfStep, engTrait] at h; rw [engArrOpt_eq] at h
    cases ht : arrGet? p.traits tr with | none => simp only [ht] at h; exact nomatch h | some td =>
      simp only [ht, engOpenEnv_eq, engLtRep_eq] at h; let .intro h1 h := engKAnd_t h; let .intro h2 h34 := engKAnd_t h; let .intro h3 h4 := engKAnd_t h34
      let .intro hlw har := andB_true (engKBool_t h1)
      let .intro r1 hr1 := listAll_rank (P := fun r a => ArgWf (HasWf p ts r (openEnv G D bd).1 (openEnv G D bd).2.1) (openEnv G D bd).1 a) (fun _ _ _ hl => argWf_mono (fun _ => wf_mono hl)) fun a m =>
        let .intro k hk := engKAll_t h2 a m; match a, hk with | .lt _, x => Exists.intro 0 (engLtWf_sound _ _ (engKBool_t x)) | .const _, _ => Exists.intro 0 trivial | .ty _, x => hp.1 _ _ _ k x
      let .intro r2 hr2 := listAll_rank (P := fun r x => match x with | .mk qtr _ u => isSupertrait p tr qtr /\ HasWf p ts r (openEnv G D bd).1 (openEnv G D bd).2.1 (openLtTy (openEnv G D bd).2.2 u) /\ Entails p ts r (openEnv G D bd).1 (openEnv G D bd).2.1 .soundness (.outlivesTy (openLtTy (ltReplicate bd.arity .static) u) l)) (fun _ _ x hl hx => by cases x; exact And.intro hx.1 (And.intro (wf_mono hl hx.2.1) (ent_mono hl hx.2.2)))
        (xs := abs) fun ab m => by
          cases ab with | mk qtr _ u =>
          let .intro k hk := engKAll_t (engKSetCode_t h3) _ m
          let .intro a1 hk := engKAnd_t hk; let .intro a2 a3 := engKAnd_t hk
          let .intro rw0 hrw := hp.1 _ _ _ _ a2; let .intro re hre := hp.2.1 _ _ _ _ _ _ _ a3
          exact Exists.intro (max rw0 re) (And.intro (engCheckSupertrait_sound (engKBool_t a1)) (And.intro (wf_mono (by omega) hrw) (ent_mono (by omega) hre)))
      let .intro r3 hr3 := cDynVtable_sound hp G D bd tr ta abs l _ h4
      let R := max r1 (max r2 r3)
      exact Exists.intro (R + 1) (And.intro (And.intro (engLtWf_sound G l hlw) (dynVtableOk_mono (rulesLoop_mono p ts _ (by omega)) _ _ _ _ _ _ _ hr3))
        (Exists.intro td (And.intro ht (And.intro (engArityEq_sound har)
          (And.intro (listAll_imp (fun _ => argWf_mono (fun _ => wf_mono (by omega))) hr1)
            (listAll_imp (fun x hx => by cases x; exact And.intro hx.1 (And.intro (wf_mono (by omega) hx.2.1) (ent_mono (by omega) hx.2.2))) hr2))))))
  | fnPtr bd ps ret =>
    dsimp only [engWfStep] at h; rw [engOpenEnv_eq] at h; let .intro h1 h2 := engKAnd_t h
    let .intro r1 hr1 := rank_wf_of _ fun pt m => let .intro k hk := engKAll_t (engKSetCode_t h1) pt m; hp.1 _ _ _ k hk
    let .intro r2 hr2 := hp.1 _ _ _ _ (engKSetCode_t h2)
    exact Exists.intro (max r1 r2 + 1) (And.intro (listAll_imp (fun _ => wf_mono (by omega)) hr1) (wf_mono (by omega) hr2))
  | opaqueRef oid args =>
    dsimp only [engWfStep, engOpaq] at h; rw [engArrOpt_eq] at h
    cases ho : arrGet? p.opaques oid with | none => simp only [ho] at h; exact nomatch h | some o =>
      simp only [ho] at h; let .intro h1 h := engKAnd_t h; let .intro h2 h3 := engKAnd_t h
      let .intro r1 hr1 := cArgsOk_sound hp h1
      let .intro r2 hr2 := rank_ent_of _ fun pt m => let .intro k hk := engKAll_t h2 pt m; hp.2.1 _ _ _ _ _ _ k hk
      let .intro r3 hr3 := rank_ent_of _ fun lo m => let .intro k hk := engKAll_t (engKSetCode_t h3) lo m; hp.2.1 _ _ _ _ _ _ k hk
      exact Exists.intro (max r1 (max r2 r3) + 1) (Exists.intro o (And.intro ho (And.intro (argsOk_mono (fun _ => wf_mono (by omega)) hr1)
        (And.intro (listAll_imp (fun _ => ent_mono (by omega)) hr2) (listAll_imp (fun _ => ent_mono (by omega)) hr3)))))
  | closureRef cid args =>
    dsimp only [engWfStep, engClos] at h; rw [engArrOpt_eq] at h
    cases hk : arrGet? p.closures cid with | none => simp only [hk] at h; exact nomatch h | some k =>
      simp only [hk] at h; let .intro h1 h2 := engKAnd_t h; let .intro r1 hr1 := cArgsOk_sound hp h1
      let .intro r2 hr2 := rank_wf_of _ fun u m => let .intro j hj := engKAll_t (engKSetCode_t h2) u m; hp.1 _ _ _ j hj
      exact Exists.intro (max r1 r2 + 1) (Exists.intro k (And.intro hk (And.intro (argsOk_mono (fun _ => wf_mono (by omega)) hr1) (listAll_imp (fun _ => wf_mono (by omega)) hr2))))

private theorem engOutlivesTyStep_sound {p : Prog} {ts : TraitSystem p} {prev : EngCore} (hp : ExCore p ts prev) {act cl G D b t l rem}
    (h : (engOutlivesTyStep p prev act cl G D b t l rem).val = .t) : ExEnt p ts G D b (.outlivesTy t l) := by
  dsimp only [engOutlivesTyStep] at h
  cases hd : engCheckDirectOutlivesTy G D t l D with
  | true => cases engDirectOutTy_sound (fun _ x => x) hd with
    | inl x => exact Exists.intro 1 (Or.inl (Or.inl x))
    | inr x => exact Exists.intro 1 (Or.inl (Or.inr (Or.inl x)))
  | false =>
    simp only [hd] at h; cases t with
    | prim _ => exact Exists.intro 1 (Or.inl (Or.inr (Or.inr (checkLtGe_sound (engKBool_t h)))))
    | dynTrait => exact Exists.intro 1 (Or.inl (Or.inr (Or.inr (checkLtGe_sound (engKBool_t h)))))
    | tvar _ => let .intro a c := andB_true (engKBool_t h); exact Exists.intro 1 (Or.inl (Or.inr (Or.inr (And.intro (memNat_mem _ _ a) (checkLtGe_sound c)))))
    | rawPtr => let .intro r hr := hp.2.1 _ _ _ _ _ _ _ h; exact Exists.intro (r + 1) (Or.inl (Or.inr (Or.inr hr)))
    | ref => let .intro h1 h2 := engKAnd_t h; let .intro r hr := hp.2.1 _ _ _ _ _ _ _ h2; exact Exists.intro (r + 1) (Or.inl (Or.inr (Or.inr (And.intro (checkLtGe_sound (engKBool_t h1)) hr))))
    | adt =>
      let .intro h1 h2 := engKAnd_t h
      let .intro r hr := rank_ent_of _ fun u m => let .intro k hk := engKAll_t h2 u m; hp.2.1 _ _ _ _ _ _ k hk
      exact Exists.intro (r + 1) (Or.inl (Or.inr (Or.inr (And.intro (engAllLtGe_sound (engKBool_t h1)) hr))))
    | proj => cases engKOr_t h with
      | inl hc =>
        let .intro h1 h := engKAnd_t hc; let .intro h2 h3 := engKAnd_t h
        let .intro r1 hr1 := hp.2.1 _ _ _ _ _ _ _ h1
        let .intro r2 hr2 := rank_ent_of _ fun u m => let .intro k hk := engKAll_t h3 u m; hp.2.1 _ _ _ _ _ _ k hk
        exact Exists.intro (max r1 r2 + 1) (Or.inl (Or.inr (Or.inr (Or.inl (And.intro (ent_mono (by omega) hr1) (And.intro (engAllLtGe_sound (engKBool_t h2)) (listAll_imp (fun _ => ent_mono (by omega)) hr2)))))))
      | inr hn =>
        split at hn
        . rename_i u ru hr; let .intro r1 h1 := hp.2.2.2 _ _ _ _ _ _ _ hr; let .intro r2 h2 := hp.2.1 _ _ _ _ _ _ _ hn
          exact Exists.intro (max r1 r2 + 1) (Or.inl (Or.inr (Or.inr (Or.inr (Exists.intro u (And.intro (norm_mono (by omega) h1) (ent_mono (by omega) h2)))))))
        . exact nomatch hn
        . exact nomatch hn
    | fnPtr bd _ _ =>
      cases bd; dsimp only [engLtRep] at h |-; rw [engLtRep_eq] at h
      let .intro r hr := rank_ent_of _ fun u m => let .intro k hk := engKAll_t h u m; hp.2.1 _ _ _ _ _ _ k hk
      exact Exists.intro (r + 1) (Or.inl (Or.inr (Or.inr hr)))
    | opaqueRef oid args =>
      dsimp only [engOpaq] at h; rw [engArrOpt_eq] at h
      cases ho : arrGet? p.opaques oid with | none => simp only [ho] at h; exact nomatch h | some o =>
        simp only [ho] at h; cases engKOr_t h with
        | inl h1 =>
          let .intro lo (.intro _ (.intro mlo hge)) := engKAny_t h1
          exact Exists.intro 1 (Or.inl (Or.inr (Or.inr (Exists.intro o (And.intro ho (Or.inr (Exists.intro lo (And.intro mlo (checkLtGe_sound (engKBool_t hge))))))))))
        | inr h2 =>
          let .intro a1 a2 := engKAnd_t h2; rw [engSelectIdx_eq] at a1 a2; let .intro r hr := rank_ent_of _ fun u m => let .intro k hk := engKAll_t a2 u m; hp.2.1 _ _ _ _ _ _ k hk
          exact Exists.intro (r + 1) (Or.inl (Or.inr (Or.inr (Exists.intro o (And.intro ho (Or.inl (And.intro (engAllLtGe_sound (engKBool_t a1)) (by rw [<- engSelectIdx_eq]; exact hr))))))))
    | closureRef cid args =>
      dsimp only [engClos] at h; rw [engArrOpt_eq] at h
      cases hk : arrGet? p.closures cid with | none => simp only [hk] at h; exact nomatch h | some k =>
        simp only [hk] at h
        let .intro r hr := rank_ent_of _ fun u m => let .intro j hj := engKAll_t h u m; hp.2.1 _ _ _ _ _ _ j hj
        exact Exists.intro (r + 1) (Or.inl (Or.inr (Or.inr (Exists.intro k (And.intro hk hr)))))

private theorem k3_or_unk_val {r : KRes} {fb : KRes} (h : (match r.val with | .t | .unknown => r | .f => fb).val = .t)
    (hfb : r.val = .f -> fb.val = .t -> False) : r.val = .t := by
  cases r with | mk v _ _ =>
  cases v with
  | t => rfl
  | unknown => exact nomatch h
  | f => exact False.elim (hfb rfl h)
private theorem engEntailsCoreStep_sound {p : Prog} {ts : TraitSystem p} {res : EngResolver}
    {toId : Nat -> Ty -> List GenericArg -> ts.ImplId} (hrs : ResolverSound p ts res toId)
    {depth : Nat} {inFn : Bool} {prev : EngCore} (hp : ExCore p ts prev)
    {act cl G D b q rem} (h : (engEntailsCoreStep p res depth inFn prev act cl G D b q rem).val = .t) : ExEnt p ts G D b q := by
  cases q with
  | impossible => exact nomatch h
  | outlivesLt a c => exact Exists.intro 1 (Or.inl (checkLtGe_sound (engKBool_t h)))
  | outlivesTy t l => exact engOutlivesTyStep_sound hp h
  | wf t => let .intro r hr := hp.1 G D t rem h; exact Exists.intro (r + 1) (Or.inl hr)
  | forAll bd body => dsimp only [engEntailsCoreStep] at h; rw [engOpenEnv_eq] at h; let .intro r hr := hp.2.1 _ _ _ _ _ _ _ h; exact Exists.intro (r + 1) (Or.inl hr)
  | projEq s tr ta aid ga rhs =>
    dsimp only [engEntailsCoreStep] at h; cases hm : engMemTy rhs (engFindProjEqIn s tr ta aid ga D) with
    | true => exact Exists.intro 1 (Or.inl (engFindProjEqIn_sound (engMemTy_mem rhs _ hm)))
    | false =>
      simp only [hm] at h; split at h
      . rename_i u _ hn; let .intro r hr := hp.2.2.2 _ _ _ _ _ _ _ hn; rw [beqTy_eq u rhs (engKBool_t h)] at hr; exact Exists.intro (r + 1) (Or.inl (Or.inr (Or.inr hr)))
      . exact nomatch h
      . exact nomatch h
  | sized t =>
    dsimp only [engEntailsCoreStep] at h; cases hm : engMemPred (.sized t) D with
    | true => exact Exists.intro 1 (Or.inl (Or.inl (engMemPred_mem _ _ hm)))
    | false => simp only [hm] at h; cases t with
      | prim pr => cases pr <;> first | exact Exists.intro 1 (Or.inl (Or.inr trivial)) | exact nomatch h
      | ref | rawPtr | fnPtr => exact Exists.intro 1 (Or.inl (Or.inr trivial))
      | tvar _ | proj | dynTrait | opaqueRef => exact nomatch h
      | adt id args =>
        dsimp only [engAdt] at h; rw [engArrOpt_eq] at h; cases ha : arrGet? p.adts id with
        | none => simp only [ha] at h; exact nomatch h
        | some a => simp only [ha] at h; let .intro r hr := rank_ent_of (p := p) (ts := ts) (G := G) (D := D) (b := b) (fun ft => .sized (instTy args ft)) fun ft m => let .intro k hk := engKAll_t h ft m; hp.2.1 _ _ _ _ _ _ k hk
                    exact Exists.intro (r + 1) (Or.inl (Or.inr (Exists.intro a (And.intro ha hr))))
      | closureRef cid args =>
        dsimp only [engClos] at h; rw [engArrOpt_eq] at h; cases hk : arrGet? p.closures cid with
        | none => simp only [hk] at h; exact nomatch h
        | some k => simp only [hk] at h; let .intro r hr := rank_ent_of (p := p) (ts := ts) (G := G) (D := D) (b := b) (fun u => .sized (instTy args u)) fun u m => let .intro j hj := engKAll_t h u m; hp.2.1 _ _ _ _ _ _ j hj
                    exact Exists.intro (r + 1) (Or.inl (Or.inr (Exists.intro k (And.intro hk hr))))
  | traitBound s ptr =>
    cases ptr with | mk bd tr ta ab =>
    dsimp only [engEntailsCoreStep] at h
    cases heb : engIsEmptyBinder bd with
    | false =>
      simp only [heb, engOpenEnv_eq] at h; let .intro r hr := hp.2.1 _ _ _ _ _ _ _ h
      cases bd with | mk k gs => cases k with | succ _ => exact Exists.intro (r + 1) (Or.inl hr) | zero => cases gs with
        | cons _ _ => exact Exists.intro (r + 1) (Or.inl hr) | nil => exact nomatch heb
    | true =>
      have hbd := engIsEmptyBinder_true heb; subst hbd
      dsimp only [engIsEmptyBinder, Binder.empty] at h
      let el := match Nat.beq (engLen (engSeedOpaqueBounds p s D)) (engLen D) with
        | true => (D, (true, rem)) | false => engElabTraits p (engNatMax depth (p.traits.size + 1)) rem (engSeedOpaqueBounds p s D)
      have hLift : ExEnt p ts G el.1 b (.traitBound s (.mk .empty tr ta ab)) -> ExEnt p ts G D b (.traitBound s (.mk .empty tr ta ab)) := fun he => by
        dsimp only [el] at he; cases hb : Nat.beq (engLen (engSeedOpaqueBounds p s D)) (engLen D) with
        | true => simp only [hb] at he; exact he | false => simp only [hb] at he; exact engSeedOpaque_lift D (engElabTraits_lift (q := .traitBound s (.mk .empty tr ta ab)) (fun x => nomatch x) _ _ _ he)
      apply hLift
      split at h
      . rename_i hor; cases orB_true hor with
        | inl htb => exact Exists.intro 1 (Or.inl (Or.inl (engFindTB_sound htb)))
        | inr hd =>
          cases s with
          | dynTrait p1 _ => cases p1 with | mk b1 tr1 ta1 ab1 => cases b1 with | mk k1 g1 => cases k1 with
            | succ _ => exact nomatch hd | zero => cases g1 with
              | cons _ _ => exact nomatch hd
              | nil =>
                let .intro e1 e2 := andB_true hd; let .intro e3 e4 := andB_true e2
                have hm := engMatchAbExact_sound e4; rw [engSuperAssocEqs_eq] at hm
                exact Exists.intro 1 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (And.intro (Nat.eq_of_beq_eq_true e1) (And.intro (beqArgs_eq _ _ e3) hm)))))))
          | prim _ | ref | rawPtr | adt | tvar _ | proj | fnPtr | opaqueRef | closureRef => exact nomatch hd
      . cases engKOr_t h with
        | inl him =>
          split at him
          . exact nomatch him
          . rename_i ii hres; dsimp only [engImpl] at him; rw [engArrOpt_eq] at him
            split at him
            . exact nomatch him
            . rename_i im hi; split at him
              . rename_i ls tys _ hm; let .intro rm hrm := engMatchImpl_sound hp hm
                exact Exists.intro (rm + 1) (Or.inl (Or.inr (Or.inl (Exists.intro (toId ii s ta) (Exists.intro ii (Exists.intro im (Exists.intro ls (Exists.intro tys
                  (And.intro (hrs.1 _ _ _ _ _ _ ii hres) (And.intro hi (And.intro hrm (engCheckImplAb_sound hrs (engKBool_t him)))))))))))))
              . exact nomatch him
              . exact nomatch him
        | inr ha =>
          have hta : (match Nat.beq (engLen el.1) (engLen D) with
              | true => engKFail .traitBound _ | false => cInstPreds prev act cl inFn G el.1 b (.traitBound s (.mk .empty tr ta ab)) _).val = .t :=
            k3_or_unk_val ha fun hf hfb => by
              split at hfb
              . have h2 := engKSetCode_t hfb; exact nomatch (hf.symm.trans h2)
              . cases hfb
          split at hta
          . exact nomatch hta
          . exact cInstPreds_sound hp (fun x => nomatch x) hta

private theorem normStep_proj {p : Prog} {ts : TraitSystem p} {res : EngResolver}
    {toId : Nat -> Ty -> List GenericArg -> ts.ImplId} (hrs : ResolverSound p ts res toId)
    {depth : Nat} {inFn : Bool} {prev : EngCore} (hp : ExCore p ts prev)
    (actN : List Ty) (G : Ctx) (D : Delta) (s : Ty) (tr : TraitId) (ta : List GenericArg) (aid : AssocId) (ga : List GenericArg)
    (b : Nat) {u rOut} (h : engNormStep p res depth inFn prev actN G D (.proj s tr ta aid ga) (b + 1) = .hit u rOut) :
    ExNorm p ts G D (.proj s tr ta aid ga) u := by
  dsimp only [engNormStep] at h
  cases hm : engMemTy (.proj s tr ta aid ga) actN with
  | true => simp only [hm] at h; exact nomatch h
  | false =>
    simp only [hm] at h; clear hm; revert h
    let t := Ty.proj s tr ta aid ga
    let inner : NormRes := match engTyHasProj s with
      | false => .miss b | true => match prev.norm (t :: actN) G D s b with
        | .hit s' r1 => match beqTy s s' with | true => .miss r1 | false => prev.norm (t :: actN) G D (.proj s' tr ta aid ga) r1
        | .miss r1 => .miss r1 | .unk r1 => .unk r1
    let byDyn : Option Ty := match ga with
      | _ :: _ => none
      | [] => match s with
        | .dynTrait (.mk (.mk 0 []) tr1 ta1 ab1) _ =>
          match engAndB (Nat.beq tr1 tr) (beqGenericArgs ta1 ta) with
          | false => none | true => match engCollectAb tr aid (ab1 ++ engSuperAssocEqs p p.traits.size tr1 ta1) with | [] => none | rhs :: _ => some rhs
        | .dynTrait (.mk (.mk 0 (_ :: _)) _ _ _) _ | .dynTrait (.mk (.mk (_ + 1) _) _ _ _) _
        | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
    have hA : forall (inn : NormRes), inn = inner ->
        (match inn with
         | .hit u0 r1 => engNormDeep prev (t :: actN) G D u0 r1
         | .unk r1 => .unk r1
         | .miss r1 => let wr := prev.wf G D t r1; match wr.val with
           | .unknown => .unk wr.rem | .f => .miss wr.rem
           | .t =>
             let byImpl : NormRes := match res.resolve G D .soundness s tr ta with
               | none => .miss wr.rem
               | some id => match res.assocOwner id aid s ta with
                 | none => .miss wr.rem
                 | some imIdx => match engImpl p imIdx with
                   | none => .miss wr.rem
                   | some im => match engFindImplAssoc aid im.abinds with
                     | none => .miss wr.rem
                     | some iab => match engOptSome (res.assocOf id s ta aid ga) with
                       | false => .miss wr.rem
                       | true => match engMatchImpl prev [] inFn G D .soundness s tr ta im wr.rem with
                         | .hit imLts imTys r2 => .hit (substItemTy (imLts ++ engArgsLts ga) (imTys ++ engArgsTys ga) iab.rhs) r2
                         | .miss r2 => .miss r2 | .unk r2 => .unk r2
             match byImpl with
             | .hit rhs r2 => engNormDeep prev (t :: actN) G D rhs r2
             | .unk r2 => .unk r2
             | .miss r2 =>
               match byDyn with
               | some rhs => engNormDeep prev (t :: actN) G D rhs r2
               | none => match engFindProjEqIn s tr ta aid ga D with
                 | rhs :: _ => engNormDeep prev (t :: actN) G D rhs r2
                 | [] =>
                   let el := engElabTraits p (engNatMax depth (p.traits.size + 1)) r2 D
                   let nr := match engFindProjEqIn s tr ta aid ga el.1 with
                     | rhs :: _ => engNormDeep prev (t :: actN) G D rhs el.2.2
                     | [] => match engFindGuardedProjEq prev inFn G el.1 s tr aid ta ga el.2.2 el.1 with
                       | .hit rhs r3 => engNormDeep prev (t :: actN) G D rhs r3 | .miss r3 => .miss r3 | .unk r3 => .unk r3
                   match nr with | .hit .. | .unk .. => nr | .miss r3 => match el.2.1 with | true => .miss r3 | false => .unk r3) = .hit u rOut ->
        ExNorm p ts G D t u := by
      intro inn hi hm0
      cases inn with
      | unk _ => exact nomatch hm0
      | hit u0 _ =>
        have hi' := hi.symm; dsimp only [inner] at hi'
        cases hps : engTyHasProj s with | false => simp only [hps] at hi'; exact nomatch hi' | true =>
        simp only [hps] at hi'; cases hns : prev.norm (t :: actN) G D s b with | miss _ | unk _ => simp only [hns] at hi'; exact nomatch hi' | hit s' r1 =>
        simp only [hns] at hi'; cases hbe : beqTy s s' with | true => simp only [hbe] at hi'; exact nomatch hi' | false =>
        simp only [hbe] at hi'
        have hne : Not (s = s') := fun he => by subst he; rw [beqTy_refl] at hbe; exact nomatch hbe
        let .intro rA hA' := hp.2.2.2 _ _ _ _ _ _ _ hns; let .intro rB hB' := hp.2.2.2 _ _ _ _ _ _ _ hi'
        exact engNormDeep_sound hp (Exists.intro (max rA rB + 1) (Or.inr (Or.inl (Exists.intro s' (And.intro (norm_mono (by omega) hA') (And.intro hne (norm_mono (by omega) hB'))))))) hm0
      | miss r1 =>
        cases hwr : prev.wf G D t r1 with | mk vw _ rw =>
        simp only [hwr] at hm0; cases vw with | unknown | f => exact nomatch hm0 | t =>
        let .intro rwf hrwf := hp.1 G D t r1 (by rw [hwr])
        have ofPe : forall rhs, ExEnt p ts G D .soundness (.projEq s tr ta aid ga rhs) -> ExNorm p ts G D t rhs := fun rhs (.intro re hre) =>
          Exists.intro (max rwf re + 1) (Or.inr (Or.inr (Or.inr (Or.inr (And.intro (wf_mono (by omega) hrwf) (ent_mono (by omega) hre))))))
        cases hB : (match res.resolve G D .soundness s tr ta with | none => NormRes.miss rw | some id => match res.assocOwner id aid s ta with | none => .miss rw | some ii => match engImpl p ii with | none => .miss rw | some im => match engFindImplAssoc aid im.abinds with | none => .miss rw | some iab => match engOptSome (res.assocOf id s ta aid ga) with | false => .miss rw | true => match engMatchImpl prev [] inFn G D .soundness s tr ta im rw with | .hit ls tys r2 => .hit (substItemTy (ls ++ engArgsLts ga) (tys ++ engArgsTys ga) iab.rhs) r2 | .miss r2 => .miss r2 | .unk r2 => .unk r2) with
        | unk _ => simp only [hB] at hm0; exact nomatch hm0
        | hit rhs _ =>
          simp only [hB] at hm0
          cases hres : res.resolve G D .soundness s tr ta with | none => simp only [hres] at hB; exact nomatch hB | some id =>
          simp only [hres] at hB; cases hown : res.assocOwner id aid s ta with | none => simp only [hown] at hB; exact nomatch hB | some ii =>
          simp only [hown, engImpl, engArrOpt_eq] at hB; cases hii : arrGet? p.impls ii with | none => simp only [hii] at hB; exact nomatch hB | some im =>
          simp only [hii, engFindImplAssoc_eq] at hB; cases hf : findImplAssoc aid im.abinds with | none => simp only [hf] at hB; exact nomatch hB | some iab =>
          simp only [hf] at hB; cases ha : engOptSome (res.assocOf id s ta aid ga) with | false => simp only [ha] at hB; exact nomatch hB | true =>
          simp only [ha] at hB; cases hmm : engMatchImpl prev [] inFn G D .soundness s tr ta im rw with | miss _ | unk _ => simp only [hmm] at hB; exact nomatch hB | hit ls tys _ =>
          simp only [hmm] at hB; cases hB; let .intro u0 hu0 := engOptSome_eq _ ha; let .intro u' hu' := hrs.2 id aid s ta ga u0 hu0
          let .intro rm hrm := engMatchImpl_sound hp hmm
          exact engNormDeep_sound hp (Exists.intro (max rwf rm + 1) (Or.inr (Or.inr (Or.inl (And.intro (wf_mono (by omega) hrwf)
            (Exists.intro (toId id s ta) (Exists.intro ii (Exists.intro im (Exists.intro ls (Exists.intro tys (Exists.intro iab (Exists.intro u'
              (And.intro (hrs.1 _ _ _ _ _ _ id hres) (And.intro hu' (And.intro hii (And.intro (implMatches_mono (rulesLoop_mono p ts _ (by omega)) hrm) (And.intro hf rfl))))))))))))))))) hm0
        | miss r2 =>
          simp only [hB] at hm0
          cases hbd : byDyn with
          | some rhs =>
            simp only [hbd] at hm0; dsimp only [byDyn] at hbd
            cases ga with | cons _ _ => exact nomatch hbd | nil =>
            cases s with
            | dynTrait p1 _ => cases p1 with | mk b1 tr1 ta1 ab1 => cases b1 with | mk k1 g1 => cases k1 with
              | succ _ => exact nomatch hbd | zero => cases g1 with
                | cons _ _ => exact nomatch hbd
                | nil =>
                  cases he : engAndB (Nat.beq tr1 tr) (beqGenericArgs ta1 ta) with | false => simp only [he] at hbd; exact nomatch hbd | true =>
                  simp only [he] at hbd; cases hc : engCollectAb tr aid (ab1 ++ engSuperAssocEqs p p.traits.size tr1 ta1) with
                  | nil => simp only [hc] at hbd; exact nomatch hbd
                  | cons rhs0 _ =>
                    simp only [hc] at hbd; cases hbd; let .intro e1 e2 := andB_true he
                    have hmem := engCollectAb_mem (by rw [hc]; exact List.Mem.head _); rw [engSuperAssocEqs_eq] at hmem
                    exact engNormDeep_sound hp (Exists.intro (rwf + 1) (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hrwf (And.intro rfl (And.intro (Nat.eq_of_beq_eq_true e1) (And.intro (beqArgs_eq _ _ e2) hmem))))))))) hm0
            | prim _ | ref | rawPtr | adt | tvar _ | proj | fnPtr | opaqueRef | closureRef => exact nomatch hbd
          | none =>
            simp only [hbd] at hm0
            cases hpe : engFindProjEqIn s tr ta aid ga D with
            | cons rhs _ => simp only [hpe] at hm0; exact engNormDeep_sound hp (ofPe rhs (Exists.intro 1 (Or.inl (engFindProjEqIn_sound (by rw [hpe]; exact List.Mem.head _))))) hm0
            | nil =>
              simp only [hpe] at hm0; let el := engElabTraits p (engNatMax depth (p.traits.size + 1)) r2 D
              have hnr : forall (nr : NormRes), (match nr with | .hit .. | .unk .. => nr | .miss r3 => match el.2.1 with | true => .miss r3 | false => .unk r3) = .hit u rOut -> nr = .hit u rOut := by
                intro nr hn; cases nr with | hit _ _ => exact hn | unk _ => exact nomatch hn | miss _ => cases hsat : el.2.1 <;> simp only [hsat] at hn <;> cases hn
              have h2 := hnr _ hm0
              split at h2
              . rename_i rhs _ hpe2; exact engNormDeep_sound hp (ofPe rhs (engElabTraits_lift (q := .projEq s tr ta aid ga rhs) (fun x => nomatch x) _ _ D (Exists.intro 1 (Or.inl (engFindProjEqIn_sound (by rw [hpe2]; exact List.Mem.head _)))))) h2
              . split at h2
                . rename_i rhs _ hgp; exact engNormDeep_sound hp (ofPe rhs (engElabTraits_lift (q := .projEq s tr ta aid ga rhs) (fun x => nomatch x) _ _ D (engFindGuardedProjEq_sound hp (fun _ x => x) hgp))) h2
                . cases h2
                . cases h2
    intro h; exact hA inner rfl (by exact h)
private theorem engNormStep_sound {p : Prog} {ts : TraitSystem p} {res : EngResolver}
    {toId : Nat -> Ty -> List GenericArg -> ts.ImplId} (hrs : ResolverSound p ts res toId)
    {depth : Nat} {inFn : Bool} {prev : EngCore} (hp : ExCore p ts prev)
    {actN G D t rem u rOut} (h : engNormStep p res depth inFn prev actN G D t rem = .hit u rOut) : ExNorm p ts G D t u := by
  cases rem with | zero => exact nomatch h | succ b =>
  cases t with
  | proj s tr ta aid ga => exact normStep_proj hrs hp actN G D s tr ta aid ga b h
  | prim _ | ref | rawPtr | adt | tvar _ | dynTrait | fnPtr | opaqueRef | closureRef =>
    dsimp only [engNormStep] at h; split at h <;> exact nomatch h

private theorem engEntailsStep_ne {p : Prog} {ts : TraitSystem p} {res : EngResolver}
    {toId : Nat -> Ty -> List GenericArg -> ts.ImplId} (hrs : ResolverSound p ts res toId)
    {d : Nat} {inFn : Bool} {prev : EngCore} (hp : ExCore p ts prev)
    (act : List Pred) (cl : Nat) (G : Ctx) (D : Delta) (b : Bias) (q : Pred) (b0 : Nat)
    (hne : Not (q = .impossible))
    (h : (match engMemPred q act with
      | true => engKFail (engPredCode q) b0
      | false =>
        let el := match act with | [] => engElabTraits p (engNatMax d (p.traits.size + 1)) b0 D | _ :: _ => (D, (true, b0))
        let resK := engKOr (engEntailsCoreStep p res d inFn prev (q :: act) cl G el.1 b q el.2.2) fun r1 =>
          cInstPreds prev (q :: act) cl inFn G el.1 b q r1
        match resK.val with | .t | .unknown => resK | .f => match el.2.1 with | true => resK | false => engKUnk resK.rem).val = .t) :
    ExEnt p ts G D b q := by
  cases hm : engMemPred q act with
  | true => simp only [hm] at h; exact nomatch h
  | false =>
    simp only [hm] at h
    let el := match act with | [] => engElabTraits p (engNatMax d (p.traits.size + 1)) b0 D | _ :: _ => (D, (true, b0))
    have hLift : ExEnt p ts G el.1 b q -> ExEnt p ts G D b q := fun he => by
      dsimp only [el] at he; cases act with | nil => exact engElabTraits_lift hne _ _ D he | cons _ _ => exact he
    have hres : (engKOr (engEntailsCoreStep p res d inFn prev (q :: act) cl G el.1 b q el.2.2) fun r1 =>
        cInstPreds prev (q :: act) cl inFn G el.1 b q r1).val = .t :=
      k3_or_unk_val h fun hf hfb => by split at hfb <;> first | (rw [hf] at hfb; cases hfb) | (have h2 := engKSetCode_t hfb; rw [hf] at h2; cases h2) | cases hfb
    exact hLift (match engKOr_t hres with | .inl a => engEntailsCoreStep_sound hrs hp a | .inr c => cInstPreds_sound hp hne c)

theorem engCoreLoopWith_sound (p : Prog) (ts : TraitSystem p) (res : EngResolver)
    (toId : Nat -> Ty -> List GenericArg -> ts.ImplId) (hrs : ResolverSound p ts res toId) (inFn : Bool) :
    forall d, ExCore p ts (engCoreLoopWith p res (computeAdtVariances p true) inFn d)
  | 0 => And.intro (fun _ _ _ _ h => nomatch h) (And.intro (fun _ _ _ _ _ _ _ h => nomatch h) (And.intro (fun _ _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ h => nomatch h)))
  | d + 1 =>
    let ih := engCoreLoopWith_sound p ts res toId hrs inFn d
    And.intro (engWfStep_sound ih) (And.intro
      (fun act cl G D b q rem h => by
        cases rem with | zero => exact nomatch h | succ b0 =>
        cases q with
        | impossible => exact nomatch h
        | outlivesLt | outlivesTy | traitBound | projEq | wf | sized | forAll => exact engEntailsStep_ne hrs ih act cl G D b _ b0 (fun x => nomatch x) h)
      (And.intro
        (fun G D pol t1 t2 rem h => by
          cases rem with | zero => exact nomatch h | succ b =>
          have vL : forall x y r0, (engSubViaNormL (engCoreLoopWith p res (computeAdtVariances p true) inFn d) G D pol x y r0).val = .t -> exists u, ExNorm p ts G D x u /\ ExSub p ts G D pol u y := fun x y r0 hv => by
            dsimp only [engSubViaNormL] at hv; cases hn : (engCoreLoopWith p res (computeAdtVariances p true) inFn d).norm [] G D x r0 with
            | miss _ | unk _ => simp only [hn] at hv; exact nomatch hv | hit u _ => simp only [hn] at hv; exact Exists.intro u (And.intro (ih.2.2.2 _ _ _ _ _ _ _ hn) (ih.2.2.1 _ _ _ _ _ _ hv))
          have vR : forall x y r0, (engSubViaNormR (engCoreLoopWith p res (computeAdtVariances p true) inFn d) G D pol x y r0).val = .t -> exists u, ExNorm p ts G D y u /\ ExSub p ts G D pol x u := fun x y r0 hv => by
            dsimp only [engSubViaNormR] at hv; cases hn : (engCoreLoopWith p res (computeAdtVariances p true) inFn d).norm [] G D y r0 with
            | miss _ | unk _ => simp only [hn] at hv; exact nomatch hv | hit u _ => simp only [hn] at hv; exact Exists.intro u (And.intro (ih.2.2.2 _ _ _ _ _ _ _ hn) (ih.2.2.1 _ _ _ _ _ _ hv))
          have mkR : forall x y, (exists u, ExNorm p ts G D y u /\ ExSub p ts G D pol x u) -> exists r u, Norm p ts r G D y u /\ SubTy p ts r G D pol x u :=
            fun _ _ (.intro u (.intro (.intro r1 h1) (.intro r2 h2))) => Exists.intro (max r1 r2) (Exists.intro u (And.intro (norm_mono (by omega) h1) (sub_mono (by omega) h2)))
          dsimp only [engCoreLoopWith, engSubTyStep] at h
          cases t1 with
          | proj => cases t2 with
            | proj =>
              rcases engKOr_t h with h1 | h23
              . split at h1
                . exact nomatch h1
                . rename_i hb; let .intro a c := engKAnd_t h1; let .intro r1 hr1 := ih.1 _ _ _ _ (engKSetCode_t a); let .intro r2 hr2 := ih.1 _ _ _ _ (engKSetCode_t c)
                  exact Exists.intro (max r1 r2 + 1) (Or.inl (And.intro (beqTy_eq _ _ hb) (And.intro (wf_mono (by omega) hr1) (wf_mono (by omega) hr2))))
              . rcases engKOr_t h23 with h2 | h3
                . let .intro u (.intro (.intro r1 h1) (.intro r2 h2')) := vL _ _ _ h2; exact Exists.intro (max r1 r2 + 1) (Or.inr (Or.inl (Exists.intro u (And.intro (norm_mono (by omega) h1) (sub_mono (by omega) h2')))))
                . let .intro r (.intro u hu) := mkR _ _ (vR _ _ _ h3); exact Exists.intro (r + 1) (Or.inr (Or.inr (Exists.intro u hu)))
            | prim _ | ref | rawPtr | adt | tvar _ | dynTrait | fnPtr | opaqueRef | closureRef =>
              let .intro u (.intro (.intro r1 h1) (.intro r2 h2)) := vL _ _ _ h; exact Exists.intro (max r1 r2 + 1) (Exists.intro u (And.intro (norm_mono (by omega) h1) (sub_mono (by omega) h2)))
          | prim a => cases t2 with | prim c => exact Exists.intro 1 (beqPrim_eq a c (engKBool_t h)) | proj => let .intro r hu := mkR _ _ (vR _ _ _ h); exact Exists.intro (r + 1) hu | _ => exact nomatch h
          | tvar a => cases t2 with | tvar c => exact Exists.intro 1 (Nat.eq_of_beq_eq_true (engKBool_t h)) | proj => let .intro r hu := mkR _ _ (vR _ _ _ h); exact Exists.intro (r + 1) hu | _ => exact nomatch h
          | ref _ m1 _ => cases t2 with
            | ref _ m2 _ =>
              let .intro h1 h := engKAnd_t h; let .intro h2 h3 := engKAnd_t h; have hm := beqMut_eq m1 m2 (engKBool_t h1)
              cases m1
              . let .intro r hr := ih.2.2.1 _ _ _ _ _ _ h3; exact Exists.intro (r + 1) (And.intro hm (And.intro (checkLtGe_sound (engKBool_t h2)) hr))
              . let .intro a c := engKAnd_t h3; let .intro r1 hr1 := ih.2.2.1 _ _ _ _ _ _ a; let .intro r2 hr2 := ih.2.2.1 _ _ _ _ _ _ c
                exact Exists.intro (max r1 r2 + 1) (And.intro hm (And.intro (checkLtGe_sound (engKBool_t h2)) (And.intro (sub_mono (by omega) hr1) (sub_mono (by omega) hr2))))
            | proj => let .intro r hu := mkR _ _ (vR _ _ _ h); exact Exists.intro (r + 1) hu
            | _ => exact nomatch h
          | rawPtr m1 _ => cases t2 with
            | rawPtr m2 _ =>
              let .intro h1 h2 := engKAnd_t h; have hm := beqMut_eq m1 m2 (engKBool_t h1)
              cases m1
              . let .intro r hr := ih.2.2.1 _ _ _ _ _ _ h2; exact Exists.intro (r + 1) (And.intro hm hr)
              . let .intro a c := engKAnd_t h2; let .intro r1 hr1 := ih.2.2.1 _ _ _ _ _ _ a; let .intro r2 hr2 := ih.2.2.1 _ _ _ _ _ _ c
                exact Exists.intro (max r1 r2 + 1) (And.intro hm (And.intro (sub_mono (by omega) hr1) (sub_mono (by omega) hr2)))
            | proj => let .intro r hu := mkR _ _ (vR _ _ _ h); exact Exists.intro (r + 1) hu
            | _ => exact nomatch h
          | adt i1 _ => cases t2 with
            | adt i2 _ => let .intro h1 h2 := engKAnd_t h; let .intro r hr := cSubArgs_adt ih G D pol _ i1 0 0 _ _ _ h2; exact Exists.intro (r + 1) (And.intro (Nat.eq_of_beq_eq_true (engKBool_t h1)) hr)
            | proj => let .intro r hu := mkR _ _ (vR _ _ _ h); exact Exists.intro (r + 1) hu
            | _ => exact nomatch h
          | dynTrait p1 _ => cases p1 with | mk b1 tr1 a1 ab1 => cases t2 with
            | dynTrait p2 _ =>
              cases p2 with | mk b2 tr2 a2 ab2 =>
              let .intro h1 h := engKAnd_t h; let .intro h2 h := engKAnd_t h; let .intro h3 h := engKAnd_t h; let .intro h4 h5 := engKAnd_t h
              rw [engOpenEnv_eq] at h5
              let .intro r1 hr1 := ih.1 _ _ _ _ h3; let .intro r2 hr2 := ih.1 _ _ _ _ h4
              let .intro th (.intro _ (.intro hlen (.intro hwth htf))) := engSearchTheta_t _ inFn .subTy _ _ b1.arity 0 [] _ (fun _ m => nomatch m) h5
              let .intro hg htf := engKAnd_t htf; let .intro ha hab := engKAnd_t htf
              let .intro rg hrg := rank_instGuard (by dsimp only [List.length] at hlen; rw [Nat.zero_add] at hlen; exact hlen) hwth fun g m => let .intro k hk := engKAll_t hg g m; ih.2.1 _ _ _ _ _ _ k hk
              have hA : exists ra, tr1 = tr2 -> subArgsInv (rulesAt p ts true ra) (openEnv G D b2).1 (openEnv G D b2).2.1 pol (openLtArgs th a1) (openLtArgs (openEnv G D b2).2.2 a2) := by
                cases he : Nat.beq tr1 tr2 with
                | false => exact Exists.intro 0 fun eq => by rw [eq, Nat.beq_refl] at he; exact nomatch he
                | true => simp only [he] at ha; let .intro ra hra := cSubArgs_inv ih _ _ pol 0 0 _ _ _ ha; exact Exists.intro ra fun _ => hra
              let .intro ra hra := hA; rw [engSuperAssocEqs_eq] at hab
              let .intro rb hrb := listAll_rank (P := fun r x => match x with | AssocBinding.mk qtr aid u2 => hasMatchingAssoc (eqTyOf (rulesAt p ts true r) (openEnv G D b2).1 (openEnv G D b2).2.1 pol) (openLtABinds th ab1 ++ superAssocEqs p p.traits.size tr1 (openLtArgs th a1)) qtr aid u2) (fun _ _ x hl hx => by cases x; let .intro u hu := hx; exact Exists.intro u (And.intro hu.1 (And.intro (sub_mono hl hu.2.1) (sub_mono hl hu.2.2)))) (xs := openLtABinds (openEnv G D b2).2.2 ab2)
                fun ab m => by
                  cases ab with | mk qtr aid u2 =>
                  let .intro k hk := engKAll_t hab _ m; let .intro u1 (.intro j (.intro mu hj)) := cHasAssocEq_sound hk
                  let .intro x y := engKAnd_t hj; let .intro rx hrx := ih.2.2.1 _ _ _ _ _ _ x; let .intro ry hry := ih.2.2.1 _ _ _ _ _ _ y
                  exact Exists.intro (max rx ry) (Exists.intro u1 (And.intro mu (And.intro (sub_mono (by omega) hrx) (sub_mono (by omega) hry))))
              let R := max r1 (max r2 (max rg (max ra rb)))
              exact Exists.intro (R + 1) (And.intro (checkLtGe_sound (engKBool_t h1)) (And.intro (wf_mono (by omega) hr1) (And.intro (wf_mono (by omega) hr2)
                (And.intro (engCheckSupertrait_sound (engKBool_t h2)) (Exists.intro th (And.intro (instGuardOk_mono (rulesLoop_mono p ts _ (by omega)) hrg)
                  (And.intro (fun eq => subArgsInv_mono (rulesLoop_mono p ts _ (by omega)) _ _ pol _ _ (hra eq))
                    (listAll_imp (fun x hx => by cases x; let .intro u hu := hx; exact Exists.intro u (And.intro hu.1 (And.intro (sub_mono (by omega) hu.2.1) (sub_mono (by omega) hu.2.2)))) hrb))))))))
            | proj => let .intro r hu := mkR _ _ (vR _ _ _ h); exact Exists.intro (r + 1) hu
            | _ => exact nomatch h
          | fnPtr b1 _ _ => cases t2 with
            | fnPtr b2 ps2 _ =>
              dsimp only [engIsProj] at h; split at h
              . exact nomatch h
              . simp only [engOpenEnv_eq] at h
                let .intro th (.intro _ (.intro hlen (.intro hwth htf))) := engSearchTheta_t _ inFn .subTy _ _ b1.arity 0 [] _ (fun _ m => nomatch m) h
                let .intro hg htf := engKAnd_t htf; let .intro hps hrt := engKAnd_t htf
                let .intro rg hrg := rank_instGuard (by dsimp only [List.length] at hlen; rw [Nat.zero_add] at hlen; exact hlen) hwth fun g m => let .intro k hk := engKAll_t hg g m; ih.2.1 _ _ _ _ _ _ k hk
                let .intro rp hrp := listAll2_rank (P := fun r p2 p1 => SubTy p ts r (openEnv G D b2).1 (openEnv G D b2).2.1 pol.flip p2 p1) (fun _ _ _ _ hle => sub_mono hle) (xs := openLtTys (openEnv G D b2).2.2 ps2) (listAll2_imp (fun _ _ (.intro k hk) => ih.2.2.1 _ _ _ _ _ k hk) (engKAll2_t hps))
                let .intro rr hrr := ih.2.2.1 _ _ _ _ _ _ hrt
                let R := max rg (max rp rr)
                exact Exists.intro (R + 1) (Exists.intro th (And.intro (instGuardOk_mono (rulesLoop_mono p ts _ (by omega)) hrg)
                  (And.intro (listAll2_imp (fun _ _ => sub_mono (by omega)) hrp) (sub_mono (by omega) hrr))))
            | proj => let .intro r hu := mkR _ _ (vR _ _ _ h); exact Exists.intro (r + 1) hu
            | _ => exact nomatch h
          | opaqueRef => cases t2 with
            | opaqueRef =>
              let .intro h1 h := engKAnd_t h; let .intro h2 h := engKAnd_t h; let .intro h3 h4 := engKAnd_t h
              let .intro r1 hr1 := ih.1 _ _ _ _ h2; let .intro r2 hr2 := ih.1 _ _ _ _ h3; let .intro r3 hr3 := cSubArgs_inv ih G D pol 0 0 _ _ _ h4
              let R := max r1 (max r2 r3)
              exact Exists.intro (R + 1) (And.intro (Nat.eq_of_beq_eq_true (engKBool_t h1)) (And.intro (wf_mono (by omega) hr1)
                (And.intro (wf_mono (by omega) hr2) (subArgsInv_mono (rulesLoop_mono p ts _ (by omega)) G D pol _ _ hr3))))
            | proj => let .intro r hu := mkR _ _ (vR _ _ _ h); exact Exists.intro (r + 1) hu
            | _ => exact nomatch h
          | closureRef => cases t2 with
            | closureRef => let .intro h1 h2 := engKAnd_t h; let .intro r hr := cSubArgs_inv ih G D pol 0 0 _ _ _ h2; exact Exists.intro (r + 1) (And.intro (Nat.eq_of_beq_eq_true (engKBool_t h1)) hr)
            | proj => let .intro r hu := mkR _ _ (vR _ _ _ h); exact Exists.intro (r + 1) hu
            | _ => exact nomatch h)
        (fun _ _ _ _ _ _ _ h => engNormStep_sound hrs ih h)))

theorem engCoreLoop_sound (p : Prog) (inFn : Bool) (d : Nat) :
    ExCore p (DTS p) (engCoreLoop p (computeAdtVariances p true) inFn d) :=
  engCoreLoopWith_sound p (DTS p) (defaultResolver p) (fun n _ _ => n) (defaultResolverSound p) inFn d


end MiniRustTy
