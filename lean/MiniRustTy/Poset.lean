/-
  MiniRustTy.Poset
  Bottom-free posets with top (Pos_top), dual outlives relations (ge vs gt),
  non-lattice downward-closed ideals, TwoChain, initial-poset chase quotient
  M(n, E), and strictly zero-axiom decidable reachability decReach.
  Pure core Lean v4.34.0 (zero Mathlib).
-/

namespace MiniRustTy

/-- Bottom-free poset with a distinguished top element ('static). -/
structure Poset where
  Carrier : Type
  ge      : Carrier -> Carrier -> Prop
  top     : Carrier
  refl    : forall x, ge x x
  trans   : forall x y z, ge x y -> ge y z -> ge x z
  antisym : forall x y, ge x y -> ge y x -> x = y
  top_ge  : forall x, ge top x

/-- Strict outlives `a > b` (used for drop-point liveness). -/
def Poset.gt (M : Poset) (a b : M.Carrier) : Prop :=
  M.ge a b /\ Not (a = b)

/-- Non-lattice downward-closed ideal intersection. -/
def Poset.inIdeal (M : Poset) (rs : List M.Carrier) (c : M.Carrier) : Prop :=
  forall r, List.Mem r rs -> M.ge r c

theorem Poset.ge_top_eq (M : Poset) {x : M.Carrier} (h : M.ge x M.top) : x = M.top :=
  M.antisym x M.top h (M.top_ge x)

theorem Poset.gt_irrefl (M : Poset) (x : M.Carrier) : Not (M.gt x x) := fun h => h.2 rfl

theorem Poset.gt_trans (M : Poset) {a b c : M.Carrier} (h1 : M.gt a b) (h2 : M.gt b c) : M.gt a c :=
  And.intro (M.trans a b c h1.1 h2.1) fun heq =>
    h1.2 (M.antisym a b h1.1 (Eq.subst (motive := fun t => M.ge b t) heq.symm h2.1))

theorem Poset.ge_gt_trans (M : Poset) {a b c : M.Carrier} (h1 : M.ge a b) (h2 : M.gt b c) : M.gt a c :=
  And.intro (M.trans a b c h1 h2.1) fun heq =>
    h2.2 (M.antisym b c h2.1 (Eq.subst (motive := fun t => M.ge t b) heq h1))

theorem Poset.gt_ge_trans (M : Poset) {a b c : M.Carrier} (h1 : M.gt a b) (h2 : M.ge b c) : M.gt a c :=
  And.intro (M.trans a b c h1.1 h2) fun heq =>
    h1.2 (M.antisym a b h1.1 (Eq.subst (motive := fun t => M.ge b t) heq.symm h2))

theorem Poset.inIdeal_downward (M : Poset) {rs : List M.Carrier} {c d : M.Carrier}
    (h : M.inIdeal rs c) (hcd : M.ge c d) : M.inIdeal rs d := fun r hr => M.trans r c d (h r hr) hcd

/-- Morphism in Pos_top preserving top and non-strict order `ge`. -/
structure PosetHom (A B : Poset) where
  fn      : A.Carrier -> B.Carrier
  map_top : fn A.top = B.top
  map_ge  : forall x y, A.ge x y -> B.ge (fn x) (fn y)

theorem PosetHom.ext {A B : Poset} {f g : PosetHom A B} (h : forall x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; cases funext h; rfl

def PosetHom.id (A : Poset) : PosetHom A A := PosetHom.mk (fun x => x) rfl (fun _ _ h => h)

def PosetHom.comp {A B C : Poset} (g : PosetHom B C) (f : PosetHom A B) : PosetHom A C :=
  { fn := fun x => g.fn (f.fn x)
    map_top := Eq.trans (congrArg g.fn f.map_top) g.map_top
    map_ge := fun x y h => g.map_ge _ _ (f.map_ge x y h) }

theorem PosetHom.map_inIdeal {A B : Poset} (f : PosetHom A B)
    {rs : List A.Carrier} {c : A.Carrier} (h : A.inIdeal rs c) :
    B.inIdeal (rs.map f.fn) (f.fn c) := by
  intro r hr
  induction rs with
  | nil => cases hr
  | cons a rest ih =>
    cases hr with
    | head => exact f.map_ge a c (h a (List.Mem.head rest))
    | tail _ htail => exact ih (fun x hx => h x (List.Mem.tail a hx)) htail

/-- Two-element chain (`true = top > false`). -/
def twoChainGe : Bool -> Bool -> Prop
  | true, _ => True
  | false, false => True
  | false, true => False

def TwoChain : Poset where
  Carrier := Bool
  ge      := twoChainGe
  top     := true
  refl    := fun b => by cases b <;> trivial
  trans   := fun x y z h1 h2 => by
    cases x <;> cases y <;> cases z <;> first | trivial | exact False.elim h1 | exact False.elim h2
  antisym := fun x y h1 h2 => by
    cases x <;> cases y <;> first | rfl | exact False.elim h1 | exact False.elim h2
  top_ge  := fun _ => trivial

theorem TwoChain.top_gt_false : TwoChain.gt true false :=
  And.intro trivial Bool.noConfusion

/-- Canonical top index `0` inside `Fin (n + 1)`. -/
def finTop (n : Nat) : Fin (n + 1) := Fin.mk 0 (Nat.zero_lt_succ n)

/-- Reflexive-transitive closure on `Fin (n + 1)` with `0` as top. -/
inductive Reach {n : Nat} (E : List (Prod (Fin (n + 1)) (Fin (n + 1)))) :
    Fin (n + 1) -> Fin (n + 1) -> Prop where
  | refl (x : Fin (n + 1)) : Reach E x x
  | top (x : Fin (n + 1)) : Reach E (finTop n) x
  | edge {a b c : Fin (n + 1)} : List.Mem (a, b) E -> Reach E b c -> Reach E a c

theorem Reach.single {n : Nat} {E : List (Prod (Fin (n + 1)) (Fin (n + 1)))}
    {a b : Fin (n + 1)} (h : List.Mem (a, b) E) : Reach E a b :=
  Reach.edge h (Reach.refl b)

theorem Reach.trans {n : Nat} {E : List (Prod (Fin (n + 1)) (Fin (n + 1)))}
    {a b c : Fin (n + 1)} (h1 : Reach E a b) (h2 : Reach E b c) : Reach E a c := by
  induction h1 with
  | refl => exact h2
  | top _ => exact Reach.top c
  | edge hm _ ih => exact Reach.edge hm (ih h2)

/-- Strongly connected component equivalence on `Fin (n + 1)`. -/
def sccEquiv {n : Nat} (E : List (Prod (Fin (n + 1)) (Fin (n + 1))))
    (x y : Fin (n + 1)) : Prop :=
  Reach E x y /\ Reach E y x

def chaseSetoid (n : Nat) (E : List (Prod (Fin (n + 1)) (Fin (n + 1)))) :
    Setoid (Fin (n + 1)) where
  r := sccEquiv E
  iseqv :=
    { refl := fun x => And.intro (Reach.refl x) (Reach.refl x)
      symm := fun h => And.intro h.2 h.1
      trans := fun h1 h2 => And.intro (h1.1.trans h2.1) (h2.2.trans h1.2) }

private def chaseGeRow {n : Nat} (E : List (Prod (Fin (n + 1)) (Fin (n + 1))))
    (a : Fin (n + 1)) : Quotient (chaseSetoid n E) -> Prop :=
  Quotient.lift (s := chaseSetoid n E) (fun b => Reach E a b) fun _ _ hb =>
    propext (Iff.intro (fun h => h.trans hb.1) (fun h => h.trans hb.2))

def chaseGe {n : Nat} (E : List (Prod (Fin (n + 1)) (Fin (n + 1)))) :
    Quotient (chaseSetoid n E) -> Quotient (chaseSetoid n E) -> Prop :=
  Quotient.lift (s := chaseSetoid n E) (chaseGeRow E) fun a b ha =>
    funext fun q =>
      @Quotient.ind _ (chaseSetoid n E)
        (fun x => chaseGeRow E a x = chaseGeRow E b x)
        (fun _ => propext (Iff.intro (fun h => ha.2.trans h) (fun h => ha.1.trans h))) q

/-- Initial-poset chase M(n, E): SCC quotient of `Fin (n + 1)` with `0 = top`. -/
def chasePoset (n : Nat) (E : List (Prod (Fin (n + 1)) (Fin (n + 1)))) : Poset where
  Carrier := Quotient (chaseSetoid n E)
  ge      := chaseGe E
  top     := Quotient.mk (chaseSetoid n E) (finTop n)
  refl    := fun x => by cases Quot.exists_rep x with | intro a ha => subst ha; exact Reach.refl a
  trans   := fun x y z => by
    cases Quot.exists_rep x with | intro a ha =>
    cases Quot.exists_rep y with | intro b hb =>
    cases Quot.exists_rep z with | intro c hc =>
    subst ha; subst hb; subst hc; exact Reach.trans
  antisym := fun x y => by
    cases Quot.exists_rep x with | intro a ha =>
    cases Quot.exists_rep y with | intro b hb =>
    subst ha; subst hb; exact fun h1 h2 => Quot.sound (And.intro h1 h2)
  top_ge  := fun x => by cases Quot.exists_rep x with | intro a ha => subst ha; exact Reach.top a

/-- Canonical generator injection into `chasePoset n E`. -/
def chaseInj (n : Nat) (E : List (Prod (Fin (n + 1)) (Fin (n + 1))))
    (x : Fin (n + 1)) : (chasePoset n E).Carrier :=
  Quotient.mk (chaseSetoid n E) x

theorem chaseInj_top (n : Nat) (E : List (Prod (Fin (n + 1)) (Fin (n + 1)))) :
    chaseInj n E (finTop n) = (chasePoset n E).top := rfl

theorem chaseInj_ge_iff {n : Nat} {E : List (Prod (Fin (n + 1)) (Fin (n + 1)))}
    {x y : Fin (n + 1)} :
    (chasePoset n E).ge (chaseInj n E x) (chaseInj n E y) <-> Reach E x y := Iff.rfl

theorem chaseInj_edge {n : Nat} {E : List (Prod (Fin (n + 1)) (Fin (n + 1)))}
    {a b : Fin (n + 1)} (h : List.Mem (a, b) E) :
    (chasePoset n E).ge (chaseInj n E a) (chaseInj n E b) := Reach.single h

theorem reach_map_ge {n : Nat} {E : List (Prod (Fin (n + 1)) (Fin (n + 1)))}
    {R : Poset} {f : Fin (n + 1) -> R.Carrier}
    (htop : f (finTop n) = R.top)
    (hedge : forall a b, List.Mem (a, b) E -> R.ge (f a) (f b))
    {x y : Fin (n + 1)} (hr : Reach E x y) : R.ge (f x) (f y) := by
  induction hr with
  | refl a => exact R.refl (f a)
  | top a => exact Eq.subst (motive := fun t => R.ge t (f a)) htop.symm (R.top_ge (f a))
  | edge hm _ ih => exact R.trans _ _ _ (hedge _ _ hm) ih

/-- Universal Pos_top morphism out of `chasePoset n E` into any `R : Poset`. -/
def chaseHom (n : Nat) (E : List (Prod (Fin (n + 1)) (Fin (n + 1)))) (R : Poset)
    (f : Fin (n + 1) -> R.Carrier) (htop : f (finTop n) = R.top)
    (hedge : forall a b, List.Mem (a, b) E -> R.ge (f a) (f b)) : PosetHom (chasePoset n E) R where
  fn := Quotient.lift (s := chaseSetoid n E) f fun _ _ h =>
    R.antisym _ _ (reach_map_ge htop hedge h.1) (reach_map_ge htop hedge h.2)
  map_top := htop
  map_ge := fun x y => by
    cases Quot.exists_rep x with | intro a ha =>
    cases Quot.exists_rep y with | intro b hb =>
    subst ha; subst hb; exact reach_map_ge htop hedge

theorem chaseHom_inj (n : Nat) (E : List (Prod (Fin (n + 1)) (Fin (n + 1)))) (R : Poset)
    (f : Fin (n + 1) -> R.Carrier) (htop : f (finTop n) = R.top)
    (hedge : forall a b, List.Mem (a, b) E -> R.ge (f a) (f b)) (x : Fin (n + 1)) :
    (chaseHom n E R f htop hedge).fn (chaseInj n E x) = f x := rfl

/-- Uniqueness of the universal morphism out of `chasePoset n E`. -/
theorem chaseHom_unique {n : Nat} {E : List (Prod (Fin (n + 1)) (Fin (n + 1)))}
    {R : Poset} (h1 h2 : PosetHom (chasePoset n E) R)
    (heq : forall x : Fin (n + 1), h1.fn (chaseInj n E x) = h2.fn (chaseInj n E x)) :
    h1 = h2 :=
  PosetHom.ext fun q => by cases Quot.exists_rep q with | intro a ha => subst ha; exact heq a

/-- Combined existence and uniqueness of the initial-poset chase morphism. -/
theorem initial_poset_chase (n : Nat) (E : List (Prod (Fin (n + 1)) (Fin (n + 1))))
    (R : Poset) (f : Fin (n + 1) -> R.Carrier)
    (htop : f (finTop n) = R.top)
    (hedge : forall a b, List.Mem (a, b) E -> R.ge (f a) (f b)) :
    Exists fun h : PosetHom (chasePoset n E) R =>
      (forall x, h.fn (chaseInj n E x) = f x) /\
      (forall h' : PosetHom (chasePoset n E) R,
        (forall x, h'.fn (chaseInj n E x) = f x) -> h' = h) :=
  Exists.intro (chaseHom n E R f htop hedge)
    (And.intro (fun _ => rfl) (fun h' hh => chaseHom_unique h' (chaseHom n E R f htop hedge) hh))

/-! Strictly zero-axiom decidable reachability on `Nat` (0 = top). -/

private def natEq : Nat -> Nat -> Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEq a b

private def memNat (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys => match natEq x y with | true => true | false => memNat x ys

private def relaxEdges (acc : List Nat) (changed : Bool) : List (Prod Nat Nat) -> Prod (List Nat) Bool
  | [] => (acc, changed)
  | (a, b) :: rest =>
    match memNat a acc with
    | false => relaxEdges acc changed rest
    | true =>
      match memNat b acc with
      | true => relaxEdges acc changed rest
      | false => relaxEdges (b :: acc) true rest

private def closeReach (E : List (Prod Nat Nat)) : Nat -> List Nat -> List Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    match relaxEdges acc false E with
    | (acc', false) => acc'
    | (acc', true) => closeReach E fuel acc'

/-- Decidable reachability on `Nat` nodes with `0 = top`, bounded recursion on `n + 1`. -/
def decReach (n : Nat) (E : List (Prod Nat Nat)) (src dst : Nat) : Bool :=
  match natEq src dst with
  | true => true
  | false =>
    match natEq src 0 with
    | true => true
    | false =>
      let closed := closeReach E (n + 1) [src]
      match memNat dst closed with
      | true => true
      | false => memNat 0 closed

/-- Reflexive-transitive closure on `Nat` with `0` as top. -/
inductive NatReach (E : List (Prod Nat Nat)) : Nat -> Nat -> Prop where
  | refl (x : Nat) : NatReach E x x
  | top (x : Nat) : NatReach E 0 x
  | edge {a b c : Nat} : List.Mem (a, b) E -> NatReach E b c -> NatReach E a c

theorem NatReach.trans {E : List (Prod Nat Nat)} {a b c : Nat}
    (h1 : NatReach E a b) (h2 : NatReach E b c) : NatReach E a c := by
  induction h1 with
  | refl => exact h2
  | top _ => exact NatReach.top c
  | edge hm _ ih => exact NatReach.edge hm (ih h2)

theorem NatReach.toPoset {E : List (Prod Nat Nat)} {src dst : Nat}
    (h : NatReach E src dst) (R : Poset) (f : Nat -> R.Carrier)
    (htop : f 0 = R.top)
    (hedge : forall a b, List.Mem (a, b) E -> R.ge (f a) (f b)) :
    R.ge (f src) (f dst) := by
  induction h with
  | refl a => exact R.refl (f a)
  | top a => exact Eq.subst (motive := fun t => R.ge t (f a)) htop.symm (R.top_ge (f a))
  | edge hm _ ih => exact R.trans _ _ _ (hedge _ _ hm) ih

private theorem natEq_eq : forall {a b : Nat}, natEq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEq_eq h)

private theorem relaxEdges_sound {allE : List (Prod Nat Nat)} {src : Nat} :
    forall (subE : List (Prod Nat Nat)) (acc : List Nat) (changed : Bool),
      (forall e, List.Mem e subE -> List.Mem e allE) ->
      (forall x, memNat x acc = true -> NatReach allE src x) ->
      forall x, memNat x (relaxEdges acc changed subE).1 = true -> NatReach allE src x
  | [], _, _, _, hacc, x, hx => hacc x hx
  | (a, b) :: rest, acc, changed, hsub, hacc, x, hx => by
    have hsr := fun e he => hsub e (List.Mem.tail (a, b) he)
    dsimp only [relaxEdges] at hx
    cases ha : memNat a acc with
    | false => rw [ha] at hx; exact relaxEdges_sound rest acc changed hsr hacc x hx
    | true =>
      rw [ha] at hx
      cases hb : memNat b acc with
      | true => rw [hb] at hx; exact relaxEdges_sound rest acc changed hsr hacc x hx
      | false =>
        rw [hb] at hx
        refine relaxEdges_sound rest (b :: acc) true hsr ?_ x hx
        intro z hz; dsimp only [memNat] at hz
        cases hzb : natEq z b with
        | false => rw [hzb] at hz; exact hacc z hz
        | true =>
          have hsb := (hacc a ha).trans (NatReach.edge (hsub _ (List.Mem.head rest)) (NatReach.refl b))
          exact Eq.subst (motive := fun t => NatReach allE src t) (natEq_eq hzb).symm hsb

private theorem closeReach_sound {E : List (Prod Nat Nat)} {src : Nat} :
    forall (fuel : Nat) (acc : List Nat),
      (forall x, memNat x acc = true -> NatReach E src x) ->
      forall x, memNat x (closeReach E fuel acc) = true -> NatReach E src x
  | 0, _, hacc, x, hx => hacc x hx
  | fuel + 1, acc, hacc, x, hx => by
    dsimp only [closeReach] at hx
    have hstep := relaxEdges_sound E acc false (fun _ he => he) hacc
    cases hrel : relaxEdges acc false E with
    | mk acc' changed =>
      rw [hrel] at hx hstep
      cases changed with
      | false => exact hstep x hx
      | true => exact closeReach_sound fuel acc' hstep x hx

/-- Soundness of `decReach` with respect to `NatReach`. -/
theorem decReach_sound {n : Nat} {E : List (Prod Nat Nat)} {src dst : Nat}
    (h : decReach n E src dst = true) : NatReach E src dst := by
  dsimp only [decReach] at h
  cases hsd : natEq src dst with
  | true => exact Eq.subst (motive := fun t => NatReach E src t) (natEq_eq hsd) (NatReach.refl src)
  | false =>
    rw [hsd] at h
    cases hs0 : natEq src 0 with
    | true => exact Eq.subst (motive := fun t => NatReach E t dst) (natEq_eq hs0).symm (NatReach.top dst)
    | false =>
      rw [hs0] at h
      have hinit : forall x, memNat x [src] = true -> NatReach E src x := by
        intro x hx; dsimp only [memNat] at hx
        cases hxs : natEq x src with
        | true => exact Eq.subst (motive := fun t => NatReach E src t) (natEq_eq hxs).symm (NatReach.refl src)
        | false => rw [hxs] at hx; exact Bool.noConfusion hx
      have hcl := closeReach_sound (n + 1) [src] hinit
      cases hmd : memNat dst (closeReach E (n + 1) [src]) with
      | true => exact hcl dst hmd
      | false => rw [hmd] at h; exact (hcl 0 h).trans (NatReach.top dst)

/-- Direct soundness of `decReach` interpreted in any bottom-free `Poset`. -/
theorem decReach_sound_poset {n : Nat} {E : List (Prod Nat Nat)} {src dst : Nat}
    (h : decReach n E src dst = true) (R : Poset) (f : Nat -> R.Carrier)
    (htop : f 0 = R.top)
    (hedge : forall a b, List.Mem (a, b) E -> R.ge (f a) (f b)) :
    R.ge (f src) (f dst) :=
  (decReach_sound h).toPoset R f htop hedge

/-- Erase `Fin (n + 1)` edge endpoints to `Nat`. -/
def eraseFinEdges {n : Nat} (E : List (Prod (Fin (n + 1)) (Fin (n + 1)))) :
    List (Prod Nat Nat) :=
  E.map (fun e => (e.1.val, e.2.val))

private theorem natReach_to_fin {n : Nat} {E : List (Prod (Fin (n + 1)) (Fin (n + 1)))}
    {a b : Nat} (hr : NatReach (eraseFinEdges E) a b) :
    forall (fa fb : Fin (n + 1)), fa.val = a -> fb.val = b -> Reach E fa fb := by
  induction hr with
  | refl _ =>
    intro fa fb ha hb
    exact Eq.subst (motive := fun t => Reach E fa t) (Fin.ext (Eq.trans ha hb.symm)) (Reach.refl fa)
  | top _ =>
    intro fa fb ha _
    exact Eq.subst (motive := fun t => Reach E t fb) (Fin.ext ha.symm) (Reach.top fb)
  | edge hm _ ih =>
    intro fa fb ha hb
    cases List.mem_map.mp hm with
    | intro e he =>
      cases e with
      | mk ea eb =>
        have hp := Prod.mk.inj he.2
        have hstep := Eq.subst (motive := fun t => Reach E t eb)
          (Fin.ext (Eq.trans ha hp.1.symm)).symm (Reach.single he.1)
        exact hstep.trans (ih eb fb hp.2 hb)

/-- Soundness of `decReach` directly against `Reach` on `Fin (n + 1)`. -/
theorem decReach_sound_fin {n : Nat} {E : List (Prod (Fin (n + 1)) (Fin (n + 1)))}
    {src dst : Fin (n + 1)}
    (h : decReach n (eraseFinEdges E) src.val dst.val = true) :
    Reach E src dst :=
  natReach_to_fin (decReach_sound h) src dst rfl rfl

end MiniRustTy
