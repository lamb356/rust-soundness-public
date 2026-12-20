/-
  MiniRustTy.Soundness.Retag
  Shared association-list, store-extension, erasure-substitution, `tyHeadsOk`,
  `LtGe` soundness (`pres_ltGe_sound`), and `decSuper` completeness helpers
  used by `Preservation.lean` and `Progress.lean`.
  Pure core Lean v4.34.0 (pure ASCII, LF-only, 0 sorry, zero Mathlib).
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.Variance
import MiniRustTy.TraitSystem
import MiniRustTy.Rules
import MiniRustTy.Semantics

namespace MiniRustTy

universe u

/-! 1. Association-list, list, and array lemmas -/

theorem lookupAssoc_eq_localLookup (x : LocalId) :
    forall L : LocalEnv, lookupAssoc x L = LocalEnv.lookup L x
  | [] => rfl
  | (k, v) :: r => by
    dsimp [lookupAssoc, LocalEnv.lookup]
    change (match Nat.beq k x with | true => some v | false => lookupAssoc x r) =
      if Nat.beq k x then some v else LocalEnv.lookup r x
    cases Nat.beq k x
    . exact lookupAssoc_eq_localLookup x r
    . rfl

theorem lookupAssoc_eq_assocLookup {a : Type} (x : Nat) :
    forall L : List (Prod Nat a), lookupAssoc x L = assocLookup L x
  | [] => rfl
  | (k, _) :: r => by
    dsimp [lookupAssoc, assocLookup]
    cases Nat.beq k x
    . exact lookupAssoc_eq_assocLookup x r
    . rfl

theorem natBeq_false_of_ne {x y : Nat} (h : Not (x = y)) : Nat.beq x y = false := by
  cases hb : Nat.beq x y with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))

theorem lookupAssoc_cons_eq {a : Type u} (k : Nat) (v : a) (r : List (Prod Nat a)) :
    lookupAssoc k ((k, v) :: r) = some v := by
  dsimp [lookupAssoc]; rw [Nat.beq_refl]

theorem lookupAssoc_cons_ne {a : Type u} {x k : Nat} (hne : Not (x = k)) (v : a)
    (r : List (Prod Nat a)) : lookupAssoc x ((k, v) :: r) = lookupAssoc x r := by
  dsimp [lookupAssoc]; rw [natBeq_false_of_ne (Ne.symm hne)]

theorem lookupAssoc_remove_ne {a : Type u} {y k : Nat} (hne : Not (y = k)) :
    forall L : List (Prod Nat a), lookupAssoc y (removeAssoc k L) = lookupAssoc y L
  | [] => rfl
  | (x, _) :: r => by
    dsimp [removeAssoc]
    cases hb : Nat.beq x k with
    | true =>
      have hxk := Nat.eq_of_beq_eq_true hb; subst hxk
      rw [lookupAssoc_cons_ne hne]; exact lookupAssoc_remove_ne hne r
    | false =>
      dsimp [lookupAssoc]
      cases Nat.beq x y with
      | true => rfl
      | false => exact lookupAssoc_remove_ne hne r

theorem lookupAssoc_eq_localRemove (y k : LocalId) :
    forall L : LocalEnv, lookupAssoc y (L.remove k) = if y = k then none else lookupAssoc y L
  | [] => by split <;> rfl
  | (x, v) :: r => by
    dsimp [LocalEnv.remove]
    change lookupAssoc y (if Nat.beq x k then LocalEnv.remove r k else (x, v) :: LocalEnv.remove r k) = _
    cases hb : Nat.beq x k with
    | true =>
      have hxk := Nat.eq_of_beq_eq_true hb; subst hxk; simp only [ite_true]
      rw [lookupAssoc_eq_localRemove y x r]
      by_cases hyx : y = x
      . subst hyx; simp
      . rw [lookupAssoc_cons_ne hyx]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases hyx : y = x
      . subst hyx; rw [lookupAssoc_cons_eq, lookupAssoc_cons_eq]
        have hne : Not (y = k) := fun h => by subst h; rw [Nat.beq_refl] at hb; exact nomatch hb
        rw [ite_eq_right (fun hc => False.elim (hne hc))]
      . rw [lookupAssoc_cons_ne hyx, lookupAssoc_cons_ne hyx, lookupAssoc_eq_localRemove y k r]

theorem lookupAssoc_assocSet {a : Type} (y k : Nat) (v : a) :
    forall L : List (Prod Nat a),
      lookupAssoc y (assocSet L k v) = if y = k then some v else lookupAssoc y L
  | [] => by
    dsimp [assocSet]
    by_cases h : y = k
    . subst h; rw [lookupAssoc_cons_eq]; simp
    . rw [lookupAssoc_cons_ne h, ite_eq_right (fun hc => False.elim (h hc))]
  | (x, _) :: r => by
    dsimp [assocSet]
    cases hb : Nat.beq x k with
    | true =>
      have hxk := Nat.eq_of_beq_eq_true hb; subst hxk; simp only [ite_true]
      by_cases h : y = x
      . subst h; rw [lookupAssoc_cons_eq]; simp
      . rw [lookupAssoc_cons_ne h, lookupAssoc_cons_ne h, ite_eq_right (fun hc => False.elim (h hc))]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases h : y = x
      . subst h; rw [lookupAssoc_cons_eq, lookupAssoc_cons_eq]
        have hne : Not (y = k) := fun hc => by subst hc; rw [Nat.beq_refl] at hb; exact nomatch hb
        rw [ite_eq_right (fun hc => False.elim (hne hc))]
      . rw [lookupAssoc_cons_ne h, lookupAssoc_cons_ne h, lookupAssoc_assocSet y k v r]

theorem lookupAssoc_assocUpdate {a : Type} (y k : Nat) (v : a) :
    forall L : List (Prod Nat a), (Exists fun old => lookupAssoc k L = some old) ->
      lookupAssoc y (assocUpdate L k v) = if y = k then some v else lookupAssoc y L
  | [], h => by cases h with | intro _ ho => exact nomatch ho
  | (x, _) :: r, h => by
    dsimp [assocUpdate]
    cases hb : Nat.beq x k with
    | true =>
      have hxk := Nat.eq_of_beq_eq_true hb; subst hxk; simp only [ite_true]
      by_cases hy : y = x
      . subst hy; rw [lookupAssoc_cons_eq]; simp
      . rw [lookupAssoc_cons_ne hy, lookupAssoc_cons_ne hy, ite_eq_right (fun hc => False.elim (hy hc))]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hne : Not (k = x) := fun hc => by subst hc; rw [Nat.beq_refl] at hb; exact nomatch hb
      rw [lookupAssoc_cons_ne hne] at h
      by_cases hy : y = x
      . subst hy; rw [lookupAssoc_cons_eq, lookupAssoc_cons_eq, ite_eq_right (fun hc => False.elim (hne hc.symm))]
      . rw [lookupAssoc_cons_ne hy, lookupAssoc_cons_ne hy, lookupAssoc_assocUpdate y k v r h]

theorem listGetSem_eq_listGetOpt {a : Type} : forall (xs : List a) (i : Nat), listGetSem xs i = listGetOpt xs i
  | [], _ => rfl | _ :: _, 0 => rfl | _ :: xs, i + 1 => listGetSem_eq_listGetOpt xs i

theorem listGetSem_mem {a : Type u} : forall {xs : List a} {i : Nat} {x : a}, listGetSem xs i = some x -> List.Mem x xs
  | [], _, _, h => nomatch h
  | _ :: xs, 0, _, h => by cases Option.some.inj h; exact List.Mem.head xs
  | y :: xs, _ + 1, _, h => List.Mem.tail y (listGetSem_mem h)

theorem listGetSem_of_lt {a : Type u} : forall (xs : List a) (i : Nat), i < xs.length -> Exists fun x => listGetSem xs i = some x
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | x :: _, 0, _ => Exists.intro x rfl
  | _ :: xs, i + 1, h => listGetSem_of_lt xs i (Nat.lt_of_succ_lt_succ h)

theorem listGetSem_lt {a : Type u} : forall {xs : List a} {i : Nat} {x : a}, listGetSem xs i = some x -> i < xs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: _, _ + 1, _, h => Nat.succ_lt_succ (listGetSem_lt h)



theorem lookupAssoc_plainSlots (args : List GenericArg) :
    forall (idx fi : Nat) (xs : List Ty),
      lookupAssoc fi (plainSlots args idx xs) =
        if fi < idx then none
        else match listGetSem xs (fi - idx) with | some raw => some (.plain (instTy args raw)) | none => none
  | _, fi, [] => by dsimp [plainSlots, lookupAssoc, listGetSem]; split <;> rfl
  | idx, fi, _ :: r => by
    dsimp [plainSlots]
    by_cases h : fi = idx
    . subst h; rw [lookupAssoc_cons_eq, ite_eq_right (fun hc => False.elim (Nat.lt_irrefl _ hc)), Nat.sub_self]; rfl
    . rw [lookupAssoc_cons_ne h, lookupAssoc_plainSlots args (idx + 1) fi r]
      by_cases hlt : fi < idx
      . have h1 : fi < idx + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, h1, ite_true]
      . have h1 : Not (fi < idx + 1) := by omega
        have hsub : fi - idx = (fi - (idx + 1)) + 1 := by omega
        simp only [hlt, h1, ite_false]; rw [hsub]; rfl

theorem arrGet?_spec {a : Type} [Inhabited a] {arr : Array a} {i : Nat} {x : a}
    (h : arrGet? arr i = some x) : i < arr.size /\ arr.getD i default = x := by
  dsimp [arrGet?] at h
  by_cases hi : i < arr.size
  . simp only [hi, dite_true] at h; cases Option.some.inj h
    exact And.intro hi (by simp [Array.getD, hi])
  . simp only [hi, dite_false] at h; exact nomatch h

theorem slotsListFitOuter_lookup {P : Prog} {ts : TraitSystem P} {r : Nat} {G : Ctx} {D : Delta}
    {fi : FieldId} {fst : LocalState} :
    forall slots, slotsListFitOuter P ts r G D slots -> lookupAssoc fi slots = some fst ->
      slotsFitOuter P ts r G D fst
  | [], _, h => nomatch h
  | (k, _) :: rest, hall, h => by
    dsimp [lookupAssoc] at h
    cases hb : Nat.beq k fi with
    | true => rw [hb] at h; cases Option.some.inj h; exact hall.1
    | false => rw [hb] at h; exact slotsListFitOuter_lookup rest hall.2 h

theorem allBound_of_listAll2 {M : Poset} {P : Prog} {ts : TraitSystem P} {r : Nat}
    {G : Ctx} {D : Delta} {rho : Val M} {now : M.Carrier} {st : Store M} {L : LocalEnv}
    {args : List GenericArg} (hWf : StoreWf P ts M rho now st L) :
    forall callArgs params,
      listAll2 (fun loc pty => exists lst, L.lookup loc = some lst /\ slotsFitOuter P ts r G D lst /\
        subAnchored P ts r G D lst.outerTy (instTy args pty)) callArgs params ->
      allBound st.locals callArgs = true
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => False.elim h
  | loc :: ca, _ :: ps, h => by
    cases h.1 with
    | intro lst hl =>
      have hloc := hl.1; rw [<- lookupAssoc_eq_localLookup] at hloc
      cases hWf.1 loc lst hloc with
      | intro _ hv => dsimp [allBound]; rw [hv.1]; exact allBound_of_listAll2 hWf ca ps h.2

theorem listAll2_len {a b : Type} {r : a -> b -> Prop} :
    forall xs ys, listAll2 r xs ys -> xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => False.elim h
  | _ :: xs, _ :: ys, h => congrArg Nat.succ (listAll2_len xs ys h.2)

/-! 2. Store extension and `ValWf` monotonicity -/

def StoreBounds {M : Poset} (st : Store M) : Prop :=
  forall a, st.alive a = true -> a < st.nextAddr

def StoreExt {M : Poset} (st st' : Store M) : Prop :=
  st.nextAddr <= st'.nextAddr /\ StoreBounds st' /\
  (forall a, st.alive a = true ->
    st'.alive a = true /\ st'.allocReg a = st.allocReg a /\
    st'.vtables a = st.vtables a /\ st'.pinImpl a = st.pinImpl a) /\
  st'.locals = st.locals

theorem StoreExt.refl {M : Poset} {st : Store M} (hb : StoreBounds st) : StoreExt st st :=
  And.intro (Nat.le_refl _) (And.intro hb (And.intro (fun _ h => And.intro h (And.intro rfl (And.intro rfl rfl))) rfl))

theorem StoreExt.trans {M : Poset} {s1 s2 s3 : Store M} (h1 : StoreExt s1 s2) (h2 : StoreExt s2 s3) :
    StoreExt s1 s3 :=
  And.intro (Nat.le_trans h1.1 h2.1) (And.intro h2.2.1 (And.intro (fun a ha =>
    let p1 := h1.2.2.1 a ha; let p2 := h2.2.2.1 a p1.1
    And.intro p2.1 (And.intro (Eq.trans p2.2.1 p1.2.1) (And.intro (Eq.trans p2.2.2.1 p1.2.2.1) (Eq.trans p2.2.2.2 p1.2.2.2))))
    (Eq.trans h2.2.2.2 h1.2.2.2)))

private theorem updFn_eq {a : Type u} (k : Addr) (v : a) (f : Addr -> a) : updFn k v f k = v := by
  dsimp [updFn]; rw [Nat.beq_refl]

private theorem updFn_ne {a : Type u} {x k : Addr} (hne : Not (x = k)) (v : a) (f : Addr -> a) :
    updFn k v f x = f x := by
  dsimp [updFn]; rw [natBeq_false_of_ne hne]

theorem allocCell_ext {M : Poset} (st : Store M) (reg : M.Carrier) (hv : Option RVal) (vt : Option VTable)
    (hb : StoreBounds st) :
    let r := allocCell st reg hv vt
    StoreExt st r.1 /\ r.1.alive r.2 = true /\ r.1.allocReg r.2 = reg /\
    r.1.vtables r.2 = vt /\ r.1.pinImpl r.2 = none := by
  dsimp [allocCell]
  refine And.intro (And.intro (Nat.le_succ _) (And.intro ?_ (And.intro ?_ rfl)))
    (And.intro (updFn_eq ..) (And.intro (updFn_eq ..) (And.intro (updFn_eq ..) (updFn_eq ..))))
  . intro a ha
    dsimp only at ha; dsimp only
    by_cases he : a = st.nextAddr
    . subst he; exact Nat.lt_succ_self _
    . rw [updFn_ne he] at ha; exact Nat.lt_succ_of_lt (hb a ha)
  . intro a ha
    dsimp only
    have hne : Not (a = st.nextAddr) := Nat.ne_of_lt (hb a ha)
    rw [updFn_ne hne, updFn_ne hne, updFn_ne hne, updFn_ne hne]
    exact And.intro ha (And.intro rfl (And.intro rfl rfl))

abbrev LivePres {M : Poset} (st st' : Store M) : Prop :=
  forall a, st.alive a = true ->
    st'.alive a = true /\ st'.allocReg a = st.allocReg a /\
    st'.vtables a = st.vtables a /\ st'.pinImpl a = st.pinImpl a

mutual
  theorem valWf_ext {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
      {st st' : Store M} (he : LivePres st st') (v : RVal) (t : Ty)
      (h : ValWf P ts M rho now st v t) : ValWf P ts M rho now st' v t := by
    cases v with
    | ref a m1 u1 =>
      cases t with
      | ref l m2 u2 =>
        dsimp [ValWf] at h; dsimp [ValWf]; have p := he a h.2.2.1; rw [p.1, p.2.1, p.2.2.2]
        exact And.intro h.1 (And.intro h.2.1 (And.intro rfl h.2.2.2))
      | _ => exact h
    | dyn a tr ta ab =>
      cases t with
      | dynTrait ptr l =>
        dsimp [ValWf] at h; dsimp [ValWf]; have p := he a h.2.2.1; rw [p.1, p.2.1, p.2.2.1]
        exact And.intro h.1 (And.intro h.2.1 (And.intro rfl h.2.2.2))
      | _ => exact h
    | adt aid eargs fvs =>
      cases t with
      | adt aid2 args => exact And.intro h.1 (And.intro h.2.1 (plainFieldsWf_ext he (P.adts.getD aid default).fields args fvs h.2.2))
      | _ => exact h
    | _ => exact h
  theorem plainFieldsWf_ext {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
      {st st' : Store M} (he : LivePres st st') (ft : List Ty) (args : List GenericArg) :
      forall fvs, PlainFieldsWf P ts M rho now st ft args fvs -> PlainFieldsWf P ts M rho now st' ft args fvs
    | [], _ => trivial
    | (_, fv) :: r, h => And.intro (fun raw hr => valWf_ext he fv _ (h.1 raw hr)) (plainFieldsWf_ext he ft args r h.2)
  theorem slotFieldsWf_ext {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
      {st st' : Store M} (he : LivePres st st') (ft : List Ty) (args : List GenericArg)
      (slots : List (Prod FieldId LocalState)) :
      forall fvs, SlotFieldsWf P ts M rho now st ft args slots fvs -> SlotFieldsWf P ts M rho now st' ft args slots fvs
    | [], _ => trivial
    | (fi, fv) :: r, h => And.intro (fun raw hr => by
      have hi := h.1 raw hr
      cases hsl : lookupAssoc fi slots with
      | some fst => rw [hsl] at hi; exact localStateWfAux_ext he fv fst hi
      | none => rw [hsl] at hi; exact valWf_ext he fv _ hi) (slotFieldsWf_ext he ft args slots r h.2)
  theorem localStateWfAux_ext {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
      {st st' : Store M} (he : LivePres st st') (v : RVal) (lst : LocalState)
      (h : LocalStateWfAux P ts M rho now st v lst) : LocalStateWfAux P ts M rho now st' v lst := by
    cases lst with
    | plain t => unfold LocalStateWfAux at h; unfold LocalStateWfAux; exact valWf_ext he v t h
    | adtState aid args slots =>
      cases v with
      | adt aid' eargs fvs =>
        exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1
          (slotFieldsWf_ext he (P.adts.getD aid default).fields args slots fvs h.2.2.2.2.2)))))
      | _ => exact h
end

theorem localStateWf_setLocal {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} {x : LocalId} {w v : RVal} {lst : LocalState}
    (h : LocalStateWf P ts M rho now st lst v) : LocalStateWf P ts M rho now (st.setLocal x w) lst v :=
  @localStateWfAux_ext P ts M rho now st (st.setLocal x w) (fun _ ha => And.intro ha (And.intro rfl (And.intro rfl rfl))) v lst h

theorem storeWf_ext_insert {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st st' : Store M} {L : LocalEnv} {dst : LocalId} {v : RVal} {lst : LocalState}
    (hWf : StoreWf P ts M rho now st L) (he : StoreExt st st')
    (hv : LocalStateWf P ts M rho now st' lst v) :
    StoreWf P ts M rho now (st'.setLocal dst v) (L.insert dst lst) := by
  refine And.intro (fun x lx hx => ?_) he.2.1
  dsimp [LocalEnv.insert] at hx
  by_cases hxd : x = dst
  . subst hxd; rw [lookupAssoc_cons_eq] at hx; cases Option.some.inj hx
    exact Exists.intro v (And.intro (lookupAssoc_cons_eq ..) (localStateWf_setLocal hv))
  . rw [lookupAssoc_cons_ne hxd] at hx
    cases hWf.1 x lx hx with
    | intro vx hvx =>
      refine Exists.intro vx (And.intro (by dsimp [Store.setLocal]; rw [lookupAssoc_cons_ne hxd, he.2.2.2]; exact hvx.1) ?_)
      exact localStateWf_setLocal (localStateWfAux_ext he.2.2.1 vx lx hvx.2)

theorem valWf_erased {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} (v : RVal) (t : Ty) (h : ValWf P ts M rho now st v t) :
    v.erasedTy = eraseTy t /\ tyHeadsOk P t := by
  cases v with
  | ref _ _ _ => cases t with | ref _ _ _ => exact And.intro h.1 h.2.1 | _ => exact h
  | dyn _ _ _ _ => cases t with | dynTrait _ _ => exact And.intro h.1 h.2.1 | _ => exact h
  | adt _ _ _ => cases t with | adt _ _ => exact And.intro h.1 h.2.1 | _ => exact h
  | _ => exact h

theorem localStateWf_erased {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} : forall lst v, LocalStateWf P ts M rho now st lst v ->
      v.erasedTy = eraseTy lst.outerTy /\ tyHeadsOk P lst.outerTy /\ isLiveVal st v = true
  | .plain t, v, h => by
    dsimp only [LocalStateWf] at h; unfold LocalStateWfAux at h
    have he := valWf_erased v t h
    refine And.intro he.1 (And.intro he.2 ?_)
    cases v with
    | ref _ _ _ => cases t with | ref _ _ _ => exact h.2.2.1 | dynTrait ptr _ => cases ptr; cases he.1 | _ => cases he.1
    | dyn _ _ _ _ => cases t with | dynTrait _ _ => exact h.2.2.1 | prim _ => cases he.1 | ref _ _ _ => cases he.1 | rawPtr _ _ => cases he.1 | adt _ _ => cases he.1 | tvar _ => cases he.1 | proj _ _ _ _ _ => cases he.1 | fnPtr _ _ _ => cases he.1 | opaqueRef _ _ => cases he.1 | closureRef _ _ => cases he.1
    | _ => rfl
  | .adtState _ _ _, v, h => by
    cases v with
    | adt _ _ _ => dsimp [LocalStateWf, LocalStateWfAux] at h; rw [h.1, h.2.1]; exact And.intro rfl (And.intro h.2.2.1 rfl)
    | _ => exact False.elim h

theorem allocDefault_ok {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} {t : Ty} (hb : StoreBounds st) (ht : tyHeadsOk P t) :
    let r := allocDefault st (eraseTy t)
    StoreExt st r.1 /\ ValWf P ts M rho now r.1 r.2 t /\ rvalDepth r.2 = 0 := by
  cases t with
  | prim _ | rawPtr _ _ | tvar _ | proj _ _ _ _ _ | fnPtr _ _ _ | opaqueRef _ _ | closureRef _ _ =>
    exact And.intro (StoreExt.refl hb) (And.intro (And.intro rfl ht) rfl)
  | adt _ _ =>
    exact And.intro (StoreExt.refl hb) (And.intro (And.intro rfl (And.intro ht trivial)) rfl)
  | ref l m u =>
    have hc := allocCell_ext st M.top none none hb
    dsimp [allocDefault, eraseTy]
    refine And.intro hc.1 (And.intro (And.intro rfl (And.intro ht (And.intro hc.2.1
      (And.intro (by rw [hc.2.2.1]; exact M.top_ge _) (And.intro (by rw [hc.2.2.1]; exact M.top_ge _) ?_))))) rfl)
    intro _ _ _ hp; rw [hc.2.2.2.2] at hp; exact nomatch hp
  | dynTrait ptr _ =>
    cases ptr with
    | mk _ tr ta ab =>
      have hc := allocCell_ext st M.top none (some (tr, (eraseArgs ta, eraseABinds ab))) hb
      dsimp [allocDefault, eraseTy]
      exact And.intro hc.1 (And.intro (And.intro rfl (And.intro ht (And.intro hc.2.1
        (And.intro (by rw [hc.2.2.1]; exact M.top_ge _) hc.2.2.2.1)))) rfl)

theorem plainFieldsWf_lookup {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} {ft : List Ty} {args : List GenericArg} {fi : FieldId} {fv : RVal} :
    forall fvs, PlainFieldsWf P ts M rho now st ft args fvs -> lookupAssoc fi fvs = some fv ->
      forall raw, listGetSem ft fi = some raw -> ValWf P ts M rho now st fv (instTy args raw)
  | [], _, h => nomatch h
  | (k, _) :: r, hw, h => by
    dsimp [lookupAssoc] at h
    cases hb : Nat.beq k fi with
    | true =>
      have hk := Nat.eq_of_beq_eq_true hb; subst hk; rw [Nat.beq_refl] at h
      cases Option.some.inj h; exact hw.1
    | false => rw [hb] at h; exact plainFieldsWf_lookup r hw.2 h

theorem slotFieldsWf_lookup {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} {ft : List Ty} {args : List GenericArg} {slots : List (Prod FieldId LocalState)}
    {fi : FieldId} {fv : RVal} :
    forall fvs, SlotFieldsWf P ts M rho now st ft args slots fvs -> lookupAssoc fi fvs = some fv ->
      forall raw, listGetSem ft fi = some raw ->
        match lookupAssoc fi slots with
        | some fst => LocalStateWf P ts M rho now st fst fv
        | none => ValWf P ts M rho now st fv (instTy args raw)
  | [], _, h => nomatch h
  | (k, _) :: r, hw, h => by
    dsimp [lookupAssoc] at h
    cases hb : Nat.beq k fi with
    | true =>
      have hk := Nat.eq_of_beq_eq_true hb; subst hk; rw [Nat.beq_refl] at h
      cases Option.some.inj h; exact hw.1
    | false => rw [hb] at h; exact slotFieldsWf_lookup r hw.2 h

/-! 3. Erasure substitution & `tyHeadsOk` preservation -/

theorem erasedArgsTys_eraseArgs : forall xs, erasedArgsTys (eraseArgs xs) = eraseTys (argsTys xs)
  | [] => rfl
  | .lt _ :: r | .const _ :: r => erasedArgsTys_eraseArgs r
  | .ty t :: r => congrArg (fun tl => eraseTy t :: tl) (erasedArgsTys_eraseArgs r)

private theorem listGet_eraseTys (d : Ty) : forall tys i,
    listGet (eraseTys tys) i (eraseTy d) = eraseTy (listGet tys i d)
  | [], _ => rfl | _ :: _, 0 => rfl | _ :: ts, i + 1 => listGet_eraseTys d ts i

mutual
  private theorem substErasedArgs_erase_aux (lts : List Lt) (tys : List Ty) :
      forall xs k, substErasedArgs (eraseTys tys) (eraseArgs xs) =
        eraseArgs (mapAstArgs (fun _ _ => 0) (fun _ => substFvarLt (fun i => listGet lts i (.fvar i))) (fun i => listGet tys i (.tvar i)) xs k)
    | [], _ => rfl
    | .lt _ :: r, k => substErasedArgs_erase_aux lts tys r k
    | .ty t :: r, k => by dsimp [eraseArgs, substErasedArgs, substErasedArg, mapAstArgs, mapAstArg]; rw [substErasedTy_erase_aux lts tys t k, substErasedArgs_erase_aux lts tys r k]
    | .const _ :: r, k => by dsimp [eraseArgs, substErasedArgs, substErasedArg, mapAstArgs, mapAstArg]; rw [substErasedArgs_erase_aux lts tys r k]
  private theorem substErasedAbinds_erase_aux (lts : List Lt) (tys : List Ty) :
      forall xs k, substErasedAbinds (eraseTys tys) (eraseABinds xs) =
        eraseABinds (mapAstABinds (fun _ _ => 0) (fun _ => substFvarLt (fun i => listGet lts i (.fvar i))) (fun i => listGet tys i (.tvar i)) xs k)
    | [], _ => rfl
    | .mk _ _ t :: r, k => by dsimp [eraseABinds, substErasedAbinds, mapAstABinds, mapAstABind]; rw [substErasedTy_erase_aux lts tys t k, substErasedAbinds_erase_aux lts tys r k]
  private theorem substErasedTys_erase_aux (lts : List Lt) (tys : List Ty) :
      forall xs k, substErasedTys (eraseTys tys) (eraseTys xs) =
        eraseTys (mapAstTys (fun _ _ => 0) (fun _ => substFvarLt (fun i => listGet lts i (.fvar i))) (fun i => listGet tys i (.tvar i)) xs k)
    | [], _ => rfl
    | t :: r, k => by dsimp [eraseTys, substErasedTys, mapAstTys]; rw [substErasedTy_erase_aux lts tys t k, substErasedTys_erase_aux lts tys r k]
  private theorem substErasedTy_erase_aux (lts : List Lt) (tys : List Ty) :
      forall t k, substErasedTy (eraseTys tys) (eraseTy t) =
        eraseTy (mapAstTy (fun _ _ => 0) (fun _ => substFvarLt (fun i => listGet lts i (.fvar i))) (fun i => listGet tys i (.tvar i)) t k)
    | .prim _, _ => rfl
    | .ref _ _ t, k => congrArg (ErasedTy.ref _) (substErasedTy_erase_aux lts tys t k)
    | .rawPtr _ t, k => congrArg (ErasedTy.rawPtr _) (substErasedTy_erase_aux lts tys t k)
    | .adt _ xs, k => congrArg (ErasedTy.adt _) (substErasedArgs_erase_aux lts tys xs k)
    | .tvar i, _ => listGet_eraseTys (.tvar i) tys i
    | .proj s _ ta _ ga, k => by
      dsimp [eraseTy, substErasedTy, mapAstTy]
      rw [substErasedTy_erase_aux lts tys s k, substErasedArgs_erase_aux lts tys ta k, substErasedArgs_erase_aux lts tys ga k]
    | .dynTrait (.mk _ _ ta ab) _, _ => by
      dsimp [eraseTy, substErasedTy, mapAstTy, mapAstPTR]
      rw [substErasedArgs_erase_aux lts tys ta 0, substErasedAbinds_erase_aux lts tys ab 0]
    | .fnPtr _ ps r, _ => by
      dsimp [eraseTy, substErasedTy, mapAstTy]
      rw [substErasedTys_erase_aux lts tys ps 0, substErasedTy_erase_aux lts tys r 0]
    | .opaqueRef _ xs, k => congrArg (ErasedTy.opaqueRef _) (substErasedArgs_erase_aux lts tys xs k)
    | .closureRef _ xs, k => congrArg (ErasedTy.closureRef _) (substErasedArgs_erase_aux lts tys xs k)
end

theorem substErasedTy_instTy (args : List GenericArg) (t : Ty) :
    substErasedTy (erasedArgsTys (eraseArgs args)) (eraseTy t) = eraseTy (instTy args t) := by
  rw [erasedArgsTys_eraseArgs]; exact substErasedTy_erase_aux (argsLts args) (argsTys args) t 0

mutual
  private theorem argsHeadsOk_map (P : Prog) (step : Nat -> Nat -> Nat) (fl : Nat -> Lt -> Lt)
      (ft : TyVarId -> Ty) (hft : forall i, tyHeadsOk P (ft i)) :
      forall xs k, argsHeadsOk P xs -> argsHeadsOk P (mapAstArgs step fl ft xs k)
    | [], _, _ => trivial
    | .lt _ :: r, k, h | .const _ :: r, k, h => And.intro trivial (argsHeadsOk_map P step fl ft hft r k h.2)
    | .ty t :: r, k, h => And.intro (tyHeadsOk_map P step fl ft hft t k h.1) (argsHeadsOk_map P step fl ft hft r k h.2)
  private theorem abindsHeadsOk_map (P : Prog) (step : Nat -> Nat -> Nat) (fl : Nat -> Lt -> Lt)
      (ft : TyVarId -> Ty) (hft : forall i, tyHeadsOk P (ft i)) :
      forall xs k, abindsHeadsOk P xs -> abindsHeadsOk P (mapAstABinds step fl ft xs k)
    | [], _, _ => trivial
    | .mk _ _ t :: r, k, h => And.intro (tyHeadsOk_map P step fl ft hft t k h.1) (abindsHeadsOk_map P step fl ft hft r k h.2)
  private theorem tysHeadsOk_map (P : Prog) (step : Nat -> Nat -> Nat) (fl : Nat -> Lt -> Lt)
      (ft : TyVarId -> Ty) (hft : forall i, tyHeadsOk P (ft i)) :
      forall xs k, tysHeadsOk P xs -> tysHeadsOk P (mapAstTys step fl ft xs k)
    | [], _, _ => trivial
    | t :: r, k, h => And.intro (tyHeadsOk_map P step fl ft hft t k h.1) (tysHeadsOk_map P step fl ft hft r k h.2)
  private theorem tyHeadsOk_map (P : Prog) (step : Nat -> Nat -> Nat) (fl : Nat -> Lt -> Lt)
      (ft : TyVarId -> Ty) (hft : forall i, tyHeadsOk P (ft i)) :
      forall t k, tyHeadsOk P t -> tyHeadsOk P (mapAstTy step fl ft t k)
    | .prim _, _, _ => trivial
    | .tvar i, _, _ => hft i
    | .ref _ _ u, k, h | .rawPtr _ u, k, h => tyHeadsOk_map P step fl ft hft u k h
    | .adt _ gs, k, h | .opaqueRef _ gs, k, h | .closureRef _ gs, k, h =>
      And.intro h.1 (argsHeadsOk_map P step fl ft hft gs k h.2)
    | .proj s _ ta _ ga, k, h =>
      And.intro h.1 (And.intro (tyHeadsOk_map P step fl ft hft s k h.2.1)
        (And.intro (argsHeadsOk_map P step fl ft hft ta k h.2.2.1) (argsHeadsOk_map P step fl ft hft ga k h.2.2.2)))
    | .dynTrait (.mk _ _ ta ab) _, _, h =>
      And.intro h.1 (And.intro (argsHeadsOk_map P step fl ft hft ta _ h.2.1) (abindsHeadsOk_map P step fl ft hft ab _ h.2.2))
    | .fnPtr _ ps r, _, h =>
      And.intro (tysHeadsOk_map P step fl ft hft ps _ h.1) (tyHeadsOk_map P step fl ft hft r _ h.2)
end

mutual
  private theorem argsHeadsOk_of_open (P : Prog) (us : List Lt) :
      forall xs k, argsHeadsOk P (openLtAtArgs k us xs) -> argsHeadsOk P xs
    | [], _, _ => trivial
    | .lt _ :: r, k, h | .const _ :: r, k, h => And.intro trivial (argsHeadsOk_of_open P us r k h.2)
    | .ty t :: r, k, h => And.intro (tyHeadsOk_of_open P us t k h.1) (argsHeadsOk_of_open P us r k h.2)
  private theorem tysHeadsOk_of_open (P : Prog) (us : List Lt) :
      forall xs k, tysHeadsOk P (openLtAtTys k us xs) -> tysHeadsOk P xs
    | [], _, _ => trivial
    | t :: r, k, h => And.intro (tyHeadsOk_of_open P us t k h.1) (tysHeadsOk_of_open P us r k h.2)
  private theorem abindsHeadsOk_of_open (P : Prog) (us : List Lt) :
      forall xs k, abindsHeadsOk P (openLtAtABinds k us xs) -> abindsHeadsOk P xs
    | [], _, _ => trivial
    | .mk _ _ t :: r, k, h => And.intro (tyHeadsOk_of_open P us t k h.1) (abindsHeadsOk_of_open P us r k h.2)
  private theorem tyHeadsOk_of_open (P : Prog) (us : List Lt) :
      forall t k, tyHeadsOk P (openLtAtTy k us t) -> tyHeadsOk P t
    | .prim _, _, _ | .tvar _, _, _ => trivial
    | .ref _ _ u, k, h | .rawPtr _ u, k, h => tyHeadsOk_of_open P us u k h
    | .adt _ gs, k, h | .opaqueRef _ gs, k, h | .closureRef _ gs, k, h =>
      And.intro h.1 (argsHeadsOk_of_open P us gs k h.2)
    | .proj s _ ta _ ga, k, h =>
      And.intro h.1 (And.intro (tyHeadsOk_of_open P us s k h.2.1)
        (And.intro (argsHeadsOk_of_open P us ta k h.2.2.1) (argsHeadsOk_of_open P us ga k h.2.2.2)))
    | .dynTrait (.mk _ _ ta ab) _, _, h =>
      And.intro h.1 (And.intro (argsHeadsOk_of_open P us ta _ h.2.1) (abindsHeadsOk_of_open P us ab _ h.2.2))
    | .fnPtr _ ps r, _, h =>
      And.intro (tysHeadsOk_of_open P us ps _ h.1) (tyHeadsOk_of_open P us r _ h.2)
end

private theorem listGet_tyHeadsOk (P : Prog) (d : Ty) (hd : tyHeadsOk P d) :
    forall tys i, tysHeadsOk P tys -> tyHeadsOk P (listGet tys i d)
  | [], _, _ => hd | _ :: _, 0, h => h.1 | _ :: ts, i + 1, h => listGet_tyHeadsOk P d hd ts i h.2

private theorem tysHeadsOk_argsTys (P : Prog) : forall args, argsHeadsOk P args -> tysHeadsOk P (argsTys args)
  | [], _ => trivial | .lt _ :: r, h | .const _ :: r, h => tysHeadsOk_argsTys P r h.2
  | .ty _ :: r, h => And.intro h.1 (tysHeadsOk_argsTys P r h.2)

theorem tyHeadsOk_instTy {P : Prog} {args : List GenericArg} {t : Ty}
    (ht : tyHeadsOk P t) (ha : argsHeadsOk P args) : tyHeadsOk P (instTy args t) :=
  tyHeadsOk_map P _ _ _ (fun i => listGet_tyHeadsOk P (.tvar i) trivial (argsTys args) i (tysHeadsOk_argsTys P args ha)) t 0 ht

private theorem argsHeadsOk_of_listAll {P : Prog} {wfTy : Ty -> Prop} {G : Ctx}
    (hw : forall t, wfTy t -> tyHeadsOk P t) : forall xs, listAll (ArgWf wfTy G) xs -> argsHeadsOk P xs
  | [], _ => trivial
  | .lt _ :: r, h | .const _ :: r, h => And.intro trivial (argsHeadsOk_of_listAll hw r fun x hx => h x (List.Mem.tail _ hx))
  | .ty t :: r, h => And.intro (hw t (h (.ty t) (List.Mem.head r))) (argsHeadsOk_of_listAll hw r fun x hx => h x (List.Mem.tail _ hx))

private theorem tysHeadsOk_of_listAll {P : Prog} {wfTy : Ty -> Prop}
    (hw : forall t, wfTy t -> tyHeadsOk P t) : forall xs, listAll wfTy xs -> tysHeadsOk P xs
  | [], _ => trivial
  | t :: r, h => And.intro (hw t (h t (List.Mem.head r))) (tysHeadsOk_of_listAll hw r fun x hx => h x (List.Mem.tail _ hx))

private theorem abindsHeadsOk_of_listAll {P : Prog} {Q : AssocBinding -> Prop}
    (hw : forall qtr aid u, Q (.mk qtr aid u) -> tyHeadsOk P u) :
    forall xs, listAll Q xs -> abindsHeadsOk P xs
  | [], _ => trivial
  | .mk qtr aid u :: r, h =>
    And.intro (hw qtr aid u (h (.mk qtr aid u) (List.Mem.head r)))
      (abindsHeadsOk_of_listAll hw r fun x hx => h x (List.Mem.tail _ hx))

theorem hasWf_tyHeadsOk {P : Prog} {ts : TraitSystem P} :
    forall r G D t, HasWf P ts r G D t -> tyHeadsOk P t
  | 0, _, _, _, h => False.elim h
  | r + 1, G, D, t, h => by
    have ih : forall G' D' u, HasWf P ts r G' D' u -> tyHeadsOk P u := fun G' D' u hu => hasWf_tyHeadsOk r G' D' u hu
    cases t with
    | prim _ | tvar _ => exact trivial
    | ref _ _ u => exact ih G D u h.2.1
    | rawPtr _ u => exact ih G D u h
    | adt _ gs =>
      cases h with | intro _ ha => exact And.intro (arrGet?_spec ha.1).1 (argsHeadsOk_of_listAll (ih G D) gs ha.2.1.2)
    | proj s _ ta _ ga =>
      cases h with | intro _ h1 => cases h1 with | intro _ h2 =>
      exact And.intro (arrGet?_spec h2.1).1 (And.intro (ih G D s h2.2.2.2.2.1)
        (And.intro (argsHeadsOk_of_listAll (ih G D) ta h2.2.2.1.2) (argsHeadsOk_of_listAll (ih G D) ga h2.2.2.2.1.2)))
    | dynTrait ptr _ =>
      cases ptr with | mk bd _ ta ab =>
      cases h.2 with | intro _ h1 =>
      have hta' := argsHeadsOk_of_open P (openEnv G D bd).2.2 ta 0 (argsHeadsOk_of_listAll (ih _ _) _ h1.2.2.1)
      exact And.intro (arrGet?_spec h1.1).1 (And.intro hta'
        (abindsHeadsOk_of_listAll (fun _ _ u hb => tyHeadsOk_of_open P (openEnv G D bd).2.2 u 0 (ih _ _ _ hb.2.1)) ab h1.2.2.2))
    | fnPtr bd ps ret =>
      exact And.intro (tysHeadsOk_of_open P (openEnv G D bd).2.2 ps 0 (tysHeadsOk_of_listAll (ih _ _) _ h.1))
        (tyHeadsOk_of_open P (openEnv G D bd).2.2 ret 0 (ih _ _ _ h.2))
    | opaqueRef _ gs | closureRef _ gs =>
      cases h with | intro _ ha => exact And.intro (arrGet?_spec ha.1).1 (argsHeadsOk_of_listAll (ih G D) gs ha.2.1.2)

theorem validProg_field_headsOk {P : Prog} {ts : TraitSystem P} (hP : ValidProg P ts)
    {aid : AdtId} (ha : aid < P.adts.size) {args : List GenericArg} (hargs : argsHeadsOk P args)
    {fi : FieldId} {raw : Ty} (hf : listGetSem (P.adts.getD aid default).fields fi = some raw) :
    tyHeadsOk P (instTy args raw) := by
  have hva := hP.2.1 aid
  have hget : P.adts.getD aid default = P.adts[aid]'ha := by simp [Array.getD, ha]
  rw [hget] at hf
  dsimp [ValidAdt, arrGet?] at hva; simp only [ha, dite_true] at hva
  cases hva with | intro rf hwf =>
  exact tyHeadsOk_instTy (hasWf_tyHeadsOk rf _ _ raw (hwf raw (List.mem_append_left _ (listGetSem_mem hf)))) hargs

/-! 4. Soundness of `LtGe` and completeness of `decSuper` -/

private def natValLt {M : Poset} (rho : Val M) : Nat -> M.Carrier
  | 0 => M.top | 1 => rho.fnBody | id + 2 => rho.lt id

private theorem ltToNat_eval {M : Poset} (rho : Val M) :
    forall l n, ltToNat l = some n -> natValLt rho n = evalLt rho l
  | .static, _, h | .fnBody, _, h | .fvar _, _, h => by cases Option.some.inj h; rfl
  | .bvar _, _, h => nomatch h

private theorem dropChain_sound {M : Poset} (rho : Val M) :
    forall ds u v, dropChainSat M rho ds -> List.Mem (u, v) (dropChainEdges ds) ->
      M.ge (natValLt rho u) (natValLt rho v)
  | [], _, _, _, h | [_], _, _, _, h => nomatch h
  | _ :: _ :: _, _, _, hs, List.Mem.head _ => hs.1
  | _ :: b :: r, u, v, hs, List.Mem.tail _ ht => dropChain_sound rho (b :: r) u v hs.2 ht

private theorem outlivesPredEdges_sound {M : Poset} {rho : Val M} :
    forall ps u v, (forall a b, List.Mem (.outlivesLt a b) ps -> M.ge (evalLt rho a) (evalLt rho b)) ->
      List.Mem (u, v) (outlivesPredEdges ps) -> M.ge (natValLt rho u) (natValLt rho v)
  | [], _, _, _, h => nomatch h
  | p :: r, u, v, hs, hm => by
    have ihr := outlivesPredEdges_sound r u v (fun a b h => hs a b (List.Mem.tail p h))
    cases p with
    | outlivesLt a b =>
      dsimp [outlivesPredEdges] at hm
      cases ha : ltToNat a with
      | none => rw [ha] at hm; exact ihr hm
      | some ua =>
        rw [ha] at hm
        cases hb : ltToNat b with
        | none => rw [hb] at hm; exact ihr hm
        | some vb =>
          rw [hb] at hm
          cases hm with
          | head => rw [ltToNat_eval rho a _ ha, ltToNat_eval rho b _ hb]; exact hs a b (List.Mem.head r)
          | tail _ ht => exact ihr ht
    | _ => exact ihr hm

mutual
  private theorem decomposeOutlivesTy_sound {P : Prog} {M : Poset} {rho : Val M} (l : Lt) :
      forall t a b, semTyIdealAux P M t rho (evalLt rho l) ->
        List.Mem (.outlivesLt a b) (decomposeOutlivesTy l t) -> M.ge (evalLt rho a) (evalLt rho b)
    | .ref r _ inner, a, b, hs, hm => by
      dsimp [decomposeOutlivesTy] at hm
      cases hm with
      | head => exact hs.1
      | tail _ ht => exact decomposeOutlivesTy_sound l inner a b hs.2 ht
    | .rawPtr _ inner, a, b, hs, hm => decomposeOutlivesTy_sound l inner a b hs hm
    | .adt _ args, a, b, hs, hm => decomposeOutlivesArgs_sound l args a b hs hm
    | .dynTrait _ lObj, a, b, hs, hm => by
      dsimp [decomposeOutlivesTy] at hm
      cases hm with | head => exact hs | tail _ ht => exact nomatch ht
    | .prim _, _, _, _, hm | .tvar _, _, _, _, hm | .proj .., _, _, _, hm
    | .fnPtr .., _, _, _, hm | .opaqueRef .., _, _, _, hm | .closureRef .., _, _, _, hm => by
      dsimp [decomposeOutlivesTy] at hm
      cases hm with | tail _ ht => exact nomatch ht
  private theorem decomposeOutlivesArgs_sound {P : Prog} {M : Poset} {rho : Val M} (l : Lt) :
      forall gs a b, semArgsIdealAux P M gs rho (evalLt rho l) ->
        List.Mem (.outlivesLt a b) (decomposeOutlivesArgs l gs) -> M.ge (evalLt rho a) (evalLt rho b)
    | [], _, _, _, hm => nomatch hm
    | .lt r :: rest, a, b, hs, hm => by
      dsimp [decomposeOutlivesArgs] at hm
      cases hm with
      | head => exact hs.1
      | tail _ ht => exact decomposeOutlivesArgs_sound l rest a b hs.2 ht
    | .ty t :: rest, a, b, hs, hm => by
      dsimp [decomposeOutlivesArgs] at hm
      cases List.mem_append.mp hm with
      | inl h1 => exact decomposeOutlivesTy_sound l t a b hs.1 h1
      | inr h2 => exact decomposeOutlivesArgs_sound l rest a b hs.2 h2
    | .const _ :: rest, a, b, hs, hm => decomposeOutlivesArgs_sound l rest a b hs.2 hm
end

private theorem deltaLtEdges_sound {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} :
    forall D u v, SatDelta P ts M rho D -> List.Mem (u, v) (deltaLtEdges D) ->
      M.ge (natValLt rho u) (natValLt rho v)
  | [], _, _, _, h => nomatch h
  | p :: r, u, v, hD, hm => by
    have ihr := deltaLtEdges_sound r u v fun q hq hn => hD q (List.Mem.tail p hq) hn
    cases p with
    | outlivesLt a b =>
      dsimp [deltaLtEdges] at hm
      cases ha : ltToNat a with
      | none => rw [ha] at hm; exact ihr hm
      | some ua =>
        rw [ha] at hm
        cases hb : ltToNat b with
        | none => rw [hb] at hm; exact ihr hm
        | some vb =>
          rw [hb] at hm
          cases hm with
          | head =>
            rw [ltToNat_eval rho a _ ha, ltToNat_eval rho b _ hb]
            exact hD (.outlivesLt a b) (List.Mem.head r) (fun hc => Pred.noConfusion hc)
          | tail _ ht => exact ihr ht
    | outlivesTy t l =>
      dsimp [deltaLtEdges] at hm
      cases List.mem_append.mp hm with
      | inr ht => exact ihr ht
      | inl hd =>
        exact outlivesPredEdges_sound _ u v
          (fun a b => decomposeOutlivesTy_sound l t a b (hD (.outlivesTy t l) (List.Mem.head r) (fun hc => Pred.noConfusion hc))) hd
    | _ => exact ihr hm

theorem pres_ltGe_sound {P : Prog} {ts : TraitSystem P} {M : Poset} {G : Ctx} {D : Delta} {rho : Val M}
    (hCtx : SatCtx M G rho) (hD : SatDelta P ts M rho D) {a b : Lt} (h : LtGe G D a b) :
    M.ge (evalLt rho a) (evalLt rho b) := by
  dsimp [LtGe] at h
  cases ha : ltToNat a with
  | none => rw [ha] at h; exact False.elim h
  | some ua =>
    rw [ha] at h
    cases hb : ltToNat b with
    | none => rw [hb] at h; exact False.elim h
    | some vb =>
      rw [hb] at h
      rw [<- ltToNat_eval rho a ua ha, <- ltToNat_eval rho b vb hb]
      refine h.toPoset M (natValLt rho) rfl fun u v hm => ?_
      dsimp [ltEdges] at hm
      cases List.mem_append.mp hm with
      | inr hmD => exact deltaLtEdges_sound D u v hD hmD
      | inl hm1 =>
        cases List.mem_append.mp hm1 with
        | inr hmC => exact dropChain_sound rho G.dropLts u v hCtx.dropChain hmC
        | inl hm2 =>
          cases List.mem_append.mp hm2 with
          | inl hmL =>
            cases List.mem_map.mp hmL with | intro l hl =>
            have hp := Prod.mk.inj hl.2; rw [<- hp.1, <- hp.2]; exact hCtx.loc l hl.1
          | inr hmDr =>
            cases List.mem_map.mp hmDr with | intro d hd =>
            have hp := Prod.mk.inj hd.2; rw [<- hp.1, <- hp.2]; exact hCtx.drop d hd.1

private theorem memNat_iff (x : Nat) : forall xs, memNat x xs = true <-> List.Mem x xs
  | [] => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | y :: ys => by
    dsimp [memNat]
    cases hb : Nat.beq x y with
    | true =>
      have he := Nat.eq_of_beq_eq_true hb; subst he
      exact Iff.intro (fun _ => List.Mem.head ys) (fun _ => rfl)
    | false =>
      have hne : Not (x = y) := fun h => by subst h; rw [Nat.beq_refl] at hb; exact nomatch hb
      exact Iff.intro (fun h => List.Mem.tail y ((memNat_iff x ys).mp h))
        (fun | List.Mem.head _ => False.elim (hne rfl) | List.Mem.tail _ ht => (memNat_iff x ys).mpr ht)

private theorem reachRelax_true_stays : forall subE acc, (reachRelax acc true subE).2 = true
  | [], _ => rfl
  | (a, b) :: rest, acc => by
    dsimp [reachRelax]
    cases memNat a acc
    . exact reachRelax_true_stays rest acc
    . cases memNat b acc
      . exact reachRelax_true_stays rest (b :: acc)
      . exact reachRelax_true_stays rest acc

private theorem reachRelax_false_eq :
    forall subE acc, (reachRelax acc false subE).2 = false ->
      (reachRelax acc false subE).1 = acc /\
      (forall a b, List.Mem (a, b) subE -> List.Mem a acc -> List.Mem b acc)
  | [], _, _ => And.intro rfl (fun _ _ h => nomatch h)
  | (a, b) :: rest, acc, hr => by
    dsimp [reachRelax] at hr; dsimp [reachRelax]
    cases ha : memNat a acc with
    | false =>
      rw [ha] at hr; simp only [Bool.false_eq_true, ite_false] at hr; simp only [Bool.false_eq_true, ite_false]
      have ih := reachRelax_false_eq rest acc hr
      refine And.intro ih.1 fun u v hm hu => ?_
      cases hm with
      | head => have := (memNat_iff a acc).mpr hu; rw [ha] at this; exact nomatch this
      | tail _ ht => exact ih.2 u v ht hu
    | true =>
      rw [ha] at hr; simp only [ite_true] at hr; simp only [ite_true]
      cases hb : memNat b acc with
      | true =>
        rw [hb] at hr; simp only [ite_true] at hr; simp only [ite_true]
        have ih := reachRelax_false_eq rest acc hr
        refine And.intro ih.1 fun u v hm hu => ?_
        cases hm with
        | head => exact (memNat_iff b acc).mp hb
        | tail _ ht => exact ih.2 u v ht hu
      | false =>
        rw [hb] at hr; simp only [Bool.false_eq_true, ite_false] at hr
        rw [reachRelax_true_stays] at hr; exact nomatch hr

private theorem reachRelax_spec (bound : Nat) :
    forall subE acc ch,
      acc.Nodup -> (forall x, List.Mem x acc -> x < bound) ->
      (forall a b, List.Mem (a, b) subE -> b < bound) ->
      let res := reachRelax acc ch subE
      res.1.Nodup /\ (forall x, List.Mem x res.1 -> x < bound) /\
      (forall x, List.Mem x acc -> List.Mem x res.1) /\
      acc.length <= res.1.length /\
      (ch = false -> res.2 = true -> acc.length < res.1.length)
  | [], acc, ch, hnd, hlt, _ =>
    And.intro hnd (And.intro hlt (And.intro (fun _ h => h) (And.intro (Nat.le_refl _)
      (fun hc hr => by rw [hc] at hr; exact nomatch hr))))
  | (a, b) :: rest, acc, ch, hnd, hlt, hE => by
    have hEr := fun u v hm => hE u v (List.Mem.tail _ hm)
    dsimp [reachRelax]
    cases ha : memNat a acc with
    | false => simp only [Bool.false_eq_true, ite_false]; exact reachRelax_spec bound rest acc ch hnd hlt hEr
    | true =>
      simp only [ite_true]
      cases hb : memNat b acc with
      | true => simp only [ite_true]; exact reachRelax_spec bound rest acc ch hnd hlt hEr
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hnb : Not (List.Mem b acc) := fun hc => by have := (memNat_iff b acc).mpr hc; rw [hb] at this; exact nomatch this
        have hnd' : (b :: acc).Nodup := List.nodup_cons.mpr (And.intro hnb hnd)
        have hlt' : forall x, List.Mem x (b :: acc) -> x < bound :=
          fun | _, List.Mem.head _ => hE a b (List.Mem.head rest) | _, List.Mem.tail _ ht => hlt _ ht
        have ih := reachRelax_spec bound rest (b :: acc) true hnd' hlt' hEr
        have hlen := ih.2.2.2.1; dsimp [List.length] at hlen
        exact And.intro ih.1 (And.intro ih.2.1 (And.intro (fun x hx => ih.2.2.1 x (List.Mem.tail b hx))
          (And.intro (by omega) (fun _ _ => by omega))))

private theorem nodup_lt_len : forall (n : Nat) (xs : List Nat),
    xs.Nodup -> (forall x, List.Mem x xs -> x < n) -> xs.length <= n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => False.elim (Nat.not_lt_zero x (h x (List.Mem.head _)))
  | n + 1, xs, hnd, h => by
    have hylt : forall x, List.Mem x (xs.erase n) -> x < n := fun x hx => by
      have hne : Not (x = n) := fun he => by subst he; exact hnd.not_mem_erase hx
      have := h x (List.mem_of_mem_erase hx); omega
    have ih := nodup_lt_len n (xs.erase n) (hnd.erase n) hylt
    by_cases hn : List.Mem n xs
    . have := List.length_erase_of_mem hn; omega
    . have heq : xs.erase n = xs := List.erase_of_not_mem hn; rw [heq] at ih; omega

private theorem reachClose_spec (bound : Nat) (E : List (Prod Nat Nat))
    (hE : forall a b, List.Mem (a, b) E -> b < bound) :
    forall fuel acc, acc.Nodup -> (forall x, List.Mem x acc -> x < bound) ->
      bound <= acc.length + fuel ->
      (forall x, List.Mem x acc -> List.Mem x (reachClose E fuel acc)) /\
      (forall a b, List.Mem (a, b) E -> List.Mem a (reachClose E fuel acc) -> List.Mem b (reachClose E fuel acc))
  | 0, acc, hnd, hlt, hlen => by
    dsimp [reachClose]
    have hfull := nodup_lt_len bound acc hnd hlt
    refine And.intro (fun _ h => h) fun a b hm _ => ?_
    cases hmem : memNat b acc with
    | true => exact (memNat_iff b acc).mp hmem
    | false =>
      have hnb : Not (List.Mem b acc) := fun hc => by have := (memNat_iff b acc).mpr hc; rw [hmem] at this; exact nomatch this
      have hlt' : forall x, List.Mem x (b :: acc) -> x < bound :=
        fun | _, List.Mem.head _ => hE a b hm | _, List.Mem.tail _ ht => hlt _ ht
      have hlen' := nodup_lt_len bound (b :: acc) (List.nodup_cons.mpr (And.intro hnb hnd)) hlt'
      dsimp [List.length] at hlen'; omega
  | fuel + 1, acc, hnd, hlt, hlen => by
    dsimp [reachClose]
    have hr := reachRelax_spec bound E acc false hnd hlt hE
    cases hrr : reachRelax acc false E with
    | mk acc' ch =>
      rw [hrr] at hr
      cases ch with
      | false =>
        dsimp only
        have hfe := reachRelax_false_eq E acc (by rw [hrr])
        rw [hrr] at hfe; dsimp only at hfe; rw [hfe.1]
        exact And.intro (fun _ h => h) hfe.2
      | true =>
        dsimp only at hr
        have hinc : acc.length < acc'.length := hr.2.2.2.2 rfl rfl
        have ih := reachClose_spec bound E hE fuel acc' hr.1 hr.2.1 (by omega)
        exact And.intro (fun x hx => ih.1 x (hr.2.2.1 x hx)) ih.2

theorem decSuper_refl (P : Prog) (t : TraitId) : decSuper P t t = true := by
  dsimp [decSuper]
  have hrel : forall s a c x, List.Mem x a -> List.Mem x (reachRelax a c s).1 := by
    intro s; induction s with
    | nil => intro _ _ _ h; exact h
    | cons e r ihr =>
      intro a c x ha; dsimp [reachRelax]
      cases memNat e.1 a
      . exact ihr a c x ha
      . cases memNat e.2 a
        . exact ihr (e.2 :: a) true x (List.Mem.tail _ ha)
        . exact ihr a c x ha
  have hsub : forall fuel acc x, List.Mem x acc -> List.Mem x (reachClose (superEdgesAux P.traits 0 P.traits.size) fuel acc) := by
    intro f; induction f with
    | zero => intro _ _ h; exact h
    | succ f ih =>
      intro acc x hx; dsimp [reachClose]
      cases hrr : reachRelax acc false (superEdgesAux P.traits 0 P.traits.size) with
      | mk acc' ch =>
        have hx' : List.Mem x acc' := by
          have := hrel (superEdgesAux P.traits 0 P.traits.size) acc false x hx; rw [hrr] at this; exact this
        cases ch with | false => exact hx' | true => exact ih acc' x hx'
  rw [(memNat_iff (t + 1) _).mpr (hsub (P.traits.size + 1) [t + 1] (t + 1) (List.Mem.head []))]; rfl

private theorem superEdgesAux_eq (ts : Array TraitDef) :
    forall i rem, superEdgesAux ts i rem = traitSuperEdgesAux ts i rem
  | _, 0 => rfl
  | i, rem + 1 => by
    dsimp [superEdgesAux, traitSuperEdgesAux, arrGet?]
    rw [superEdgesAux_eq ts (i + 1) rem]
    by_cases h : i < ts.size <;> simp [h]

private theorem superEdges_bound {P : Prog} {ts : TraitSystem P} (hP : ValidProg P ts) :
    forall i rem a b, List.Mem (a, b) (superEdgesAux P.traits i rem) -> b < P.traits.size + 1
  | _, 0, _, _, h => nomatch h
  | i, rem + 1, a, b, h => by
    dsimp [superEdgesAux] at h
    cases List.mem_append.mp h with
    | inr hr => exact superEdges_bound hP (i + 1) rem a b hr
    | inl hc =>
      by_cases hi : i < P.traits.size
      . simp only [hi, dite_true] at hc
        cases List.mem_map.mp hc with | intro s hs =>
        have hvt := hP.2.2.1 i; dsimp [ValidTrait, arrGet?] at hvt; simp only [hi, dite_true] at hvt
        cases hvt with | intro _ hall =>
        cases s with | mk _ sid _ _ =>
        have hb : sid + 1 = b := (Prod.mk.inj hs.2).2
        cases hall _ hs.1 with | intro _ hsid =>
        have hlt := (arrGet?_spec hsid.1).1; cases hb; exact Nat.succ_lt_succ hlt
      . simp only [hi, dite_false] at hc; exact nomatch hc

theorem decSuper_of_isSupertrait {P : Prog} {ts : TraitSystem P} (hP : ValidProg P ts)
    {sub sup : TraitId} (hsub : sub < P.traits.size) (hr : isSupertrait P sub sup) :
    decSuper P sub sup = true := by
  dsimp [decSuper]; dsimp [isSupertrait] at hr; rw [<- superEdgesAux_eq] at hr
  have hcl := reachClose_spec (P.traits.size + 1) (superEdgesAux P.traits 0 P.traits.size)
    (superEdges_bound hP 0 P.traits.size) (P.traits.size + 1) [sub + 1]
    (List.nodup_cons.mpr (And.intro (fun hc => nomatch hc) List.nodup_nil))
    (fun | _, List.Mem.head _ => Nat.succ_lt_succ hsub | _, List.Mem.tail _ h => nomatch h) (by simp)
  have hreach : forall u v, NatReach (superEdgesAux P.traits 0 P.traits.size) u v ->
      List.Mem u (reachClose (superEdgesAux P.traits 0 P.traits.size) (P.traits.size + 1) [sub + 1]) ->
      List.Mem v (reachClose (superEdgesAux P.traits 0 P.traits.size) (P.traits.size + 1) [sub + 1]) \/
      List.Mem 0 (reachClose (superEdgesAux P.traits 0 P.traits.size) (P.traits.size + 1) [sub + 1]) := by
    intro u v hrr; induction hrr with
    | refl _ => exact Or.inl
    | top _ => exact Or.inr
    | edge hm _ ih => intro hu; exact ih (hcl.2 _ _ hm hu)
  cases hreach (sub + 1) (sup + 1) hr (hcl.1 (sub + 1) (List.Mem.head [])) with
  | inl hv => rw [(memNat_iff (sup + 1) _).mpr hv]; rfl
  | inr h0 => rw [(memNat_iff 0 _).mpr h0]; simp


end MiniRustTy
