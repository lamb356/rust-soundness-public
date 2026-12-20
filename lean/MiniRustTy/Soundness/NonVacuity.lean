/-
  MiniRustTy.Soundness.NonVacuity
  Theorems 1, 2, 3, and 5:
  - `entails_sound` (with `hasWf_sound` / `wf_sound` and `norm_sound`)
  - `no_ex_falso` (using `TwoChain`, #165176) and `no_ex_falso_impossible`
  - `no_static_forgery`
  - `frame_containment_sound` (re-exported from `MiniRustTy.Semantics`, plus companions)
  Pure core Lean v4.34.0 (pure ASCII, LF-only, zero sorry, zero Mathlib).
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.TraitSystem
import MiniRustTy.Rules
import MiniRustTy.Semantics

namespace MiniRustTy

universe u

/-! 1. Frame containment companions (`frame_containment_sound` is in `Semantics`) -/

theorem frame_containment_ty {P : Prog} {M : Poset} {G : Ctx} {rho : Val M}
    {t : TyVarId} {loc : LtId}
    (hCtx : SatCtx M G rho) (ht : List.Mem t G.frameTys) (hl : List.Mem loc G.localLts) :
    semTyIdeal P M rho (.tvar t) (evalLt rho (.fvar loc)) :=
  frame_containment_sound hCtx ht hl

theorem frame_containment_entails {P : Prog} {ts : TraitSystem P} {r : Nat}
    {G : Ctx} {D : Delta} {b : Bias} {t : TyVarId} {loc : LtId}
    (ht : List.Mem t G.frameTys) (hl : List.Mem loc G.localLts) :
    Entails P ts (r + 1) G D b (.outlivesTy (.tvar t) (.fvar loc)) :=
  Or.inl (Or.inr (Or.inr (And.intro ht
    (NatReach.edge (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hl))))
      (NatReach.refl (loc + 2))))))

/-! 2. List, range, lookup, and `overrideLt` helpers -/

private def zipList {a b : Type u} : List a -> List b -> List (Prod a b)
  | x :: xs, y :: ys => (x, y) :: zipList xs ys | [], _ | _, [] => []

private theorem castP {a b : Nat} {f : Nat -> Prop} (e : a = b) (h : f a) : f b := Eq.subst (motive := f) e h
private theorem c2 {f : a -> b -> c} (h1 : x1 = y1) (h2 : x2 = y2) : f x1 x2 = f y1 y2 := by cases h1; cases h2; rfl
private theorem c3 {f : a -> b -> c -> d} (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) : f x1 x2 x3 = f y1 y2 y3 := by cases h1; cases h2; cases h3; rfl
private theorem c4 {f : a -> b -> c -> d -> e} (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) (h4 : x4 = y4) : f x1 x2 x3 x4 = f y1 y2 y3 y4 := by cases h1; cases h2; cases h3; cases h4; rfl
private theorem c5 {f : a -> b -> c -> d -> e -> g} (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) (h4 : x4 = y4) (h5 : x5 = y5) : f x1 x2 x3 x4 x5 = f y1 y2 y3 y4 y5 := by cases h1; cases h2; cases h3; cases h4; cases h5; rfl
private theorem add_rc (k a m : Nat) : (k + m) + a = (k + a) + m := Nat.add_right_comm k m a
private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem hadd_zero_l (a : Nat) : 0 + a = a := Nat.zero_add a

private theorem listGet_irrel {a : Type u} :
    forall (xs : List a) (i : Nat) (d1 d2 : a), i < xs.length -> listGet xs i d1 = listGet xs i d2
  | [], _, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, i + 1, d1, d2, h => listGet_irrel xs i d1 d2 (Nat.lt_of_succ_lt_succ h)

private theorem listGet_app_l {a : Type u} :
    forall (xs ys : List a) (i : Nat) (d : a), i < xs.length -> listGet (xs ++ ys) i d = listGet xs i d
  | [], _, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: xs, ys, i + 1, d, h => listGet_app_l xs ys i d (Nat.lt_of_succ_lt_succ h)

private theorem listGet_app_r {a : Type u} :
    forall (xs ys : List a) (i : Nat) (d : a), listGet (xs ++ ys) (xs.length + i) d = listGet ys i d
  | [], _, _, _ => by simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | _ :: xs, ys, i, d => by
    rw [List.cons_append, List.length_cons, Nat.add_right_comm]; exact listGet_app_r xs ys i d

private theorem listGet_map {a b : Type u} (f : a -> b) :
    forall (xs : List a) (i : Nat) (da : a) (db : b), i < xs.length -> listGet (xs.map f) i db = f (listGet xs i da)
  | [], _, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, i + 1, da, db, h => listGet_map f xs i da db (Nat.lt_of_succ_lt_succ h)

private theorem listGet_mem {a : Type u} : forall (xs : List a) (i : Nat) (d : a), i < xs.length -> List.Mem (listGet xs i d) xs
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: xs, 0, _, _ => List.Mem.head xs
  | x :: xs, i + 1, d, h => List.Mem.tail x (listGet_mem xs i d (Nat.lt_of_succ_lt_succ h))

private theorem len_range : forall s n, (rangeList s n).length = n
  | _, 0 => rfl | s, n + 1 => congrArg Nat.succ (len_range (s + 1) n)

private theorem mem_range : forall {s n x}, List.Mem x (rangeList s n) -> x < s + n
  | _, 0, _, h => nomatch h
  | s, n + 1, _, List.Mem.head _ => Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)
  | s, n + 1, _, List.Mem.tail _ ht => by have := mem_range ht; rw [Nat.add_assoc, Nat.add_comm 1 n] at this; exact this

private theorem listGet_range : forall s n i d, i < n -> listGet (rangeList s n) i d = s + i
  | _, 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | s, _ + 1, 0, _, _ => (Nat.add_zero s).symm
  | s, n + 1, i + 1, d, h => by
    dsimp only [rangeList, listGet]; rw [listGet_range (s + 1) n i d (Nat.lt_of_succ_lt_succ h), Nat.add_assoc, Nat.add_comm 1 i]

private theorem overrideLt_lt {M : Poset} (base : LtId -> M.Carrier) :
    forall (s : Nat) (vs : List M.Carrier) (x : LtId),
      x < s -> overrideLt base (zipList (rangeList s vs.length) vs) x = base x
  | _, [], _, _ => rfl
  | s, _ :: vs, x, hx => by
    dsimp only [List.length_cons, rangeList, zipList, overrideLt]
    cases hb : Nat.beq x s with
    | true => exact False.elim (Nat.ne_of_lt hx (Nat.eq_of_beq_eq_true hb))
    | false => exact overrideLt_lt base (s + 1) vs x (Nat.lt_succ_of_lt hx)

private theorem overrideLt_hit {M : Poset} (base : LtId -> M.Carrier) :
    forall (s : Nat) (vs : List M.Carrier) (j : Nat),
      j < vs.length -> overrideLt base (zipList (rangeList s vs.length) vs) (s + j) = listGet vs j M.top
  | _, [], _, h => False.elim (Nat.not_lt_zero _ h)
  | s, _ :: _, 0, _ => by dsimp only [List.length_cons, rangeList, zipList, overrideLt, listGet]; rw [Nat.add_zero, Nat.beq_refl]
  | s, _ :: vs, j + 1, h => by
    dsimp only [List.length_cons, rangeList, zipList, overrideLt, listGet]
    cases hb : Nat.beq (s + (j + 1)) s with
    | true => exact False.elim (Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ j)) (Nat.eq_of_beq_eq_true hb))
    | false =>
      have heq : s + (j + 1) = (s + 1) + j := by rw [Nat.add_assoc, Nat.add_comm 1 j]
      rw [heq]; exact overrideLt_hit base (s + 1) vs j (Nat.lt_of_succ_lt_succ h)

private theorem len_ltRep : forall n l, (ltReplicate n l).length = n | 0, _ => rfl | n + 1, l => congrArg Nat.succ (len_ltRep n l)
private theorem listGet_ltRep : forall n l i d, i < n -> listGet (ltReplicate n l) i d = l
  | 0, _, _, _, h => False.elim (Nat.not_lt_zero _ h) | _ + 1, _, 0, _, _ => rfl | n + 1, l, i + 1, d, h => listGet_ltRep n l i d (Nat.lt_of_succ_lt_succ h)
private theorem len_repTop (M : Poset) : forall n, (repTop M n).length = n | 0 => rfl | n + 1 => congrArg Nat.succ (len_repTop M n)
private theorem listGet_repTop (M : Poset) : forall n i d, i < n -> listGet (repTop M n) i d = M.top
  | 0, _, _, h => False.elim (Nat.not_lt_zero _ h) | _ + 1, 0, _, _ => rfl | n + 1, i + 1, d, h => listGet_repTop M n i d (Nat.lt_of_succ_lt_succ h)
private theorem listGetOpt_lt : forall {a : Type} {xs : List a} {i : Nat} {x : a}, listGetOpt xs i = some x -> i < xs.length
  | _, [], _, _, h => nomatch h | _, _ :: _, 0, _, _ => Nat.zero_lt_succ _ | _, _ :: _, _ + 1, _, h => Nat.succ_lt_succ (listGetOpt_lt h)
private theorem listGetOpt_mem : forall {a : Type} {xs : List a} {i : Nat} {x : a}, listGetOpt xs i = some x -> List.Mem x xs
  | _, [], _, _, h => nomatch h | _, _ :: _, 0, _, h => by cases Option.some.inj h; exact List.Mem.head _ | _, _ :: _, _ + 1, _, h => List.Mem.tail _ (listGetOpt_mem h)

private theorem arrGet_spec {a : Type} [Inhabited a] {arr : Array a} {i : Nat} {v : a}
    (h : arrGet? arr i = some v) : i < arr.size /\ arr.getD i default = v := by
  dsimp only [arrGet?] at h; split at h
  . next hi => exact And.intro hi (by simp [Array.getD, hi, Option.some.inj h])
  . exact nomatch h

private theorem mem_of_memNat : forall {x : Nat} {xs : List Nat}, memNat x xs = true -> List.Mem x xs
  | _, [], h => Bool.noConfusion h
  | x, y :: ys, h => by
    dsimp only [memNat] at h
    cases hb : Nat.beq x y with
    | true => cases Nat.eq_of_beq_eq_true hb; exact List.Mem.head ys
    | false => rw [hb] at h; exact List.Mem.tail y (mem_of_memNat h)

private theorem mem_selectByIdx {a : Type} {xs : List a} {i : Nat} {x : a}
    (hg : listGetOpt xs i = some x) : forall {idxs : List Nat}, List.Mem i idxs -> List.Mem x (selectByIdx idxs xs)
  | [], h => nomatch h
  | _ :: _, List.Mem.head _ => by dsimp only [selectByIdx]; rw [hg]; exact List.Mem.head _
  | j :: _, List.Mem.tail _ ht => by
    dsimp only [selectByIdx]; cases listGetOpt xs j with | none => exact mem_selectByIdx hg ht | some y => exact List.Mem.tail y (mem_selectByIdx hg ht)

private theorem listAll_of_predsCl {n k : Nat} : forall {ps}, predsClosed n ps k -> listAll (fun p => predClosed n p k) ps
  | [], _, _, h => nomatch h | _ :: _, hp, _, List.Mem.head _ => hp.1 | _ :: _, hp, q, List.Mem.tail _ ht => listAll_of_predsCl hp.2 q ht
private theorem mem_args_tyCl {n k : Nat} : forall {xs : List GenericArg} {u}, argsClosed n xs k -> List.Mem (.ty u) xs -> tyClosed n u k
  | [], _, _, h => nomatch h | .ty _ :: _, _, hc, List.Mem.head _ => hc.1 | _ :: _, _, hc, List.Mem.tail _ ht => mem_args_tyCl hc.2 ht
private theorem mem_argsTys_cl {n k : Nat} : forall {xs : List GenericArg} {u}, argsClosed n xs k -> List.Mem u (argsTys xs) -> tyClosed n u k
  | [], _, _, h => nomatch h | .lt _ :: _, _, hc, h | .const _ :: _, _, hc, h => mem_argsTys_cl hc.2 h
  | .ty _ :: _, _, hc, List.Mem.head _ => hc.1 | .ty _ :: _, _, hc, List.Mem.tail _ ht => mem_argsTys_cl hc.2 ht
private theorem mem_tys_cl {n k : Nat} : forall {xs : List Ty} {u}, tysClosed n xs k -> List.Mem u xs -> tyClosed n u k
  | [], _, _, h => nomatch h | _ :: _, _, hc, List.Mem.head _ => hc.1 | _ :: _, _, hc, List.Mem.tail _ ht => mem_tys_cl hc.2 ht
private theorem mem_abinds_cl {n : Nat} : forall {xs : List AssocBinding} {q a u}, abindsClosed n xs 0 -> List.Mem (.mk q a u) xs -> tyClosed n u 0
  | [], _, _, _, _, h => nomatch h | .mk _ _ _ :: _, _, _, _, hc, List.Mem.head _ => hc.1 | .mk _ _ _ :: _, _, _, _, hc, List.Mem.tail _ ht => mem_abinds_cl hc.2 ht

private theorem satPreds_iff {P : Prog} {M : Poset} {rho : Val M} :
    forall {ps}, satPreds P M ps rho <-> (forall p, List.Mem p ps -> satPredAux P M p rho)
  | [] => Iff.intro (fun _ _ h => nomatch h) (fun _ => trivial)
  | p :: r => Iff.intro
    (fun h q hq => match hq with | List.Mem.head _ => h.1 | List.Mem.tail _ ht => satPreds_iff.mp h.2 q ht)
    (fun h => And.intro (h p (List.Mem.head r)) (satPreds_iff.mpr fun q hq => h q (List.Mem.tail p hq)))

private theorem satWfArgs_of_all {P : Prog} {M : Poset} {rho : Val M} {G : Ctx} {wf : Ty -> Prop}
    {n : Nat} (hw : forall t, wf t -> tyClosed n t 0 -> satWfTy P M t rho) :
    forall {xs}, argsClosed n xs 0 -> listAll (ArgWf wf G) xs -> satWfArgs P M xs rho
  | [], _, _ => trivial
  | .lt _ :: _, hc, ha | .const _ :: _, hc, ha => And.intro trivial (satWfArgs_of_all hw hc.2 fun x hx => ha x (List.Mem.tail _ hx))
  | .ty t :: _, hc, ha => And.intro (hw t (ha (.ty t) (List.Mem.head _)) hc.1) (satWfArgs_of_all hw hc.2 fun x hx => ha x (List.Mem.tail _ hx))

private theorem satWfTys_of_all {P : Prog} {M : Poset} {rho : Val M} :
    forall {ts}, (forall t, List.Mem t ts -> satWfTy P M t rho) -> satWfTys P M ts rho
  | [], _ => trivial | t :: _, h => And.intro (h t (List.Mem.head _)) (satWfTys_of_all fun u hu => h u (List.Mem.tail _ hu))

private theorem satWfABinds_of_all {P : Prog} {M : Poset} {rho : Val M} :
    forall {xs}, (forall q a u, List.Mem (.mk q a u) xs -> satWfTy P M u rho) -> satWfABinds P M xs rho
  | [], _ => trivial | .mk q a u :: _, h => And.intro (h q a u (List.Mem.head _)) (satWfABinds_of_all fun q' a' u' hm => h q' a' u' (List.Mem.tail _ hm))

private theorem semTysIdeal_of_all {P : Prog} {M : Poset} {rho : Val M} {c : M.Carrier} :
    forall {ts}, (forall t, List.Mem t ts -> semTyIdeal P M rho t c) -> semTysIdealAux P M ts rho c
  | [], _ => trivial | t :: _, h => And.intro (h t (List.Mem.head _)) (semTysIdeal_of_all fun u hu => h u (List.Mem.tail _ hu))

private theorem satABindsEq_mem {P : Prog} {M : Poset} {s : Ty} {tr : TraitId}
    {ta : List GenericArg} {evS : Lt -> M.Carrier} {rho : Val M} :
    forall {xs : List AssocBinding} {q a u}, satABindsEq P M s tr ta xs evS rho -> List.Mem (.mk q a u) xs ->
      forall c, rho.projAt evS (evalLt rho) s tr ta a [] c <-> semTyIdeal P M rho u c
  | [], _, _, _, _, h => nomatch h | .mk _ _ _ :: _, _, _, _, hs, List.Mem.head _ => hs.1
  | .mk _ _ _ :: _, _, _, _, hs, List.Mem.tail _ ht => satABindsEq_mem hs.2 ht

private theorem satABindsEq_of_all {P : Prog} {M : Poset} {s : Ty} {tr : TraitId}
    {ta : List GenericArg} {evS : Lt -> M.Carrier} {rho : Val M} :
    forall {xs : List AssocBinding},
      (forall q a u, List.Mem (.mk q a u) xs -> forall c, rho.projAt evS (evalLt rho) s tr ta a [] c <-> semTyIdeal P M rho u c) ->
      satABindsEq P M s tr ta xs evS rho
  | [], _ => trivial | .mk q a u :: _, h => And.intro (h q a u (List.Mem.head _)) (satABindsEq_of_all fun q' a' u' hm => h q' a' u' (List.Mem.tail _ hm))

private theorem semArgsIdeal_of_split {P : Prog} {M : Poset} {rho : Val M} {c : M.Carrier} :
    forall (args : List GenericArg),
      (forall l, List.Mem l (argsLts args) -> M.ge (evalLt rho l) c) ->
      (forall t, List.Mem t (argsTys args) -> semTyIdeal P M rho t c) -> semArgsIdeal P M rho args c
  | [], _, _ => trivial
  | .lt l :: r, hl, ht => And.intro (hl l (List.Mem.head _)) (semArgsIdeal_of_split r (fun x hx => hl x (List.Mem.tail l hx)) ht)
  | .ty t :: r, hl, ht => And.intro (ht t (List.Mem.head _)) (semArgsIdeal_of_split r hl (fun x hx => ht x (List.Mem.tail t hx)))
  | .const _ :: r, hl, ht => And.intro trivial (semArgsIdeal_of_split r hl ht)

private theorem semCapArgs_of_select {P : Prog} {M : Poset} {rho : Val M} {uL uT : List Nat} {c : M.Carrier} :
    forall (args : List GenericArg) (li ti : Nat),
      (forall i l, List.Mem (li + i) uL -> listGetOpt (argsLts args) i = some l -> M.ge (evalLt rho l) c) ->
      (forall i t, List.Mem (ti + i) uT -> listGetOpt (argsTys args) i = some t -> semTyIdeal P M rho t c) ->
      semCapArgsAux P M uL uT args li ti rho c
  | [], _, _, _, _ => trivial
  | .lt l :: r, li, ti, hl, ht =>
    And.intro (fun hm => hl 0 l (by rw [Nat.add_zero]; exact mem_of_memNat hm) rfl)
      (semCapArgs_of_select r (li + 1) ti
        (fun i x hx hg => hl (i + 1) x (by rw [Nat.add_assoc, Nat.add_comm 1 i] at hx; exact hx) hg) ht)
  | .ty t :: r, li, ti, hl, ht =>
    And.intro (fun hm => ht 0 t (by rw [Nat.add_zero]; exact mem_of_memNat hm) rfl)
      (semCapArgs_of_select r li (ti + 1) hl
        (fun i x hx hg => ht (i + 1) x (by rw [Nat.add_assoc, Nat.add_comm 1 i] at hx; exact hx) hg))
  | .const _ :: r, li, ti, hl, ht => semCapArgs_of_select r li ti hl ht

/-! 3. Closure monotonicity, `openLtAt` identity, and `openLtAt` preservation -/

private theorem ltCl_mono {n n' k k' : Nat} (hn : n <= n') (hk : k <= k') : forall {l}, ltClosed n k l -> ltClosed n' k' l
  | .static, _ | .fnBody, _ => trivial | .fvar _, h => Nat.lt_of_lt_of_le h hn | .bvar _, h => Nat.lt_of_lt_of_le h hk

private theorem blt_false_ge {a b : Nat} (h : Nat.blt a b = false) : b <= a := by
  cases Nat.lt_or_ge a b with | inl hlt => rw [Nat.blt_eq.mpr hlt] at h; exact Bool.noConfusion h | inr hge => exact hge

private theorem openLtAtLt_id {n k : Nat} {us : List Lt} : forall {l}, ltClosed n k l -> openLtAtLt k us l = l
  | .static, _ | .fnBody, _ | .fvar _, _ => rfl | .bvar idx, h => by simp only [openLtAtLt, Nat.blt_eq.mpr h]

private theorem openLtAtLt_cl {n k : Nat} {us : List Lt}
    (hus : forall j, j < us.length -> ltClosed n 0 (listGet us j .static)) :
    forall {l}, ltClosed n (k + us.length) l -> ltClosed n k (openLtAtLt k us l)
  | .static, _ | .fnBody, _ => trivial | .fvar _, h => h
  | .bvar idx, h => by
    dsimp only [openLtAtLt]
    cases hb : Nat.blt idx k with
    | true => exact Nat.blt_eq.mp hb
    | false =>
      have hge := blt_false_ge hb
      have hj : idx - k < us.length := Nat.sub_lt_left_of_lt_add hge h
      rw [nat_sub_eq, listGet_irrel us (idx - k) (.bvar idx) .static hj]
      exact ltCl_mono (Nat.le_refl n) (Nat.zero_le k) (hus _ hj)

mutual
  private theorem argCl_mono {n n' : Nat} (hn : n <= n') : forall a {k k'}, k <= k' -> argClosed n a k -> argClosed n' a k'
    | .lt _, _, _, hk, h => ltCl_mono hn hk h | .ty t, _, _, hk, h => tyCl_mono hn t hk h | .const _, _, _, _, _ => trivial
  private theorem argsCl_mono {n n' : Nat} (hn : n <= n') : forall xs {k k'}, k <= k' -> argsClosed n xs k -> argsClosed n' xs k'
    | [], _, _, _, _ => trivial | a :: r, _, _, hk, h => And.intro (argCl_mono hn a hk h.1) (argsCl_mono hn r hk h.2)
  private theorem abindsCl_mono {n n' : Nat} (hn : n <= n') : forall xs {k k'}, k <= k' -> abindsClosed n xs k -> abindsClosed n' xs k'
    | [], _, _, _, _ => trivial | .mk _ _ t :: r, _, _, hk, h => And.intro (tyCl_mono hn t hk h.1) (abindsCl_mono hn r hk h.2)
  private theorem tysCl_mono {n n' : Nat} (hn : n <= n') : forall xs {k k'}, k <= k' -> tysClosed n xs k -> tysClosed n' xs k'
    | [], _, _, _, _ => trivial | t :: r, _, _, hk, h => And.intro (tyCl_mono hn t hk h.1) (tysCl_mono hn r hk h.2)
  private theorem predsCl_mono {n n' : Nat} (hn : n <= n') : forall xs {k k'}, k <= k' -> predsClosed n xs k -> predsClosed n' xs k'
    | [], _, _, _, _ => trivial | p :: r, _, _, hk, h => And.intro (predCl_mono hn p hk h.1) (predsCl_mono hn r hk h.2)
  private theorem tyCl_mono {n n' : Nat} (hn : n <= n') : forall t {k k'}, k <= k' -> tyClosed n t k -> tyClosed n' t k'
    | .prim _, _, _, _, _ | .tvar _, _, _, _, _ => trivial
    | .ref _ _ t, _, _, hk, h => And.intro (ltCl_mono hn hk h.1) (tyCl_mono hn t hk h.2)
    | .rawPtr _ t, _, _, hk, h => tyCl_mono hn t hk h
    | .adt _ xs, _, _, hk, h | .opaqueRef _ xs, _, _, hk, h | .closureRef _ xs, _, _, hk, h => argsCl_mono hn xs hk h
    | .proj s _ ta _ ga, _, _, hk, h => And.intro (tyCl_mono hn s hk h.1) (And.intro (argsCl_mono hn ta hk h.2.1) (argsCl_mono hn ga hk h.2.2))
    | .dynTrait (.mk (.mk a gs) _ ta abs) _, _, _, hk, h =>
      let hk' := Nat.add_le_add_right hk a
      And.intro (ltCl_mono hn hk h.1) (And.intro (predsCl_mono hn gs hk' h.2.1) (And.intro (argsCl_mono hn ta hk' h.2.2.1) (abindsCl_mono hn abs hk' h.2.2.2)))
    | .fnPtr (.mk a gs) ps r, _, _, hk, h =>
      let hk' := Nat.add_le_add_right hk a
      And.intro (predsCl_mono hn gs hk' h.1) (And.intro (tysCl_mono hn ps hk' h.2.1) (tyCl_mono hn r hk' h.2.2))
  private theorem predCl_mono {n n' : Nat} (hn : n <= n') : forall p {k k'}, k <= k' -> predClosed n p k -> predClosed n' p k'
    | .outlivesLt _ _, _, _, hk, h => And.intro (ltCl_mono hn hk h.1) (ltCl_mono hn hk h.2)
    | .outlivesTy t _, _, _, hk, h => And.intro (tyCl_mono hn t hk h.1) (ltCl_mono hn hk h.2)
    | .traitBound s (.mk (.mk a gs) _ ta abs), _, _, hk, h =>
      let hk' := Nat.add_le_add_right hk a
      And.intro (tyCl_mono hn s hk h.1) (And.intro (predsCl_mono hn gs hk' h.2.1) (And.intro (argsCl_mono hn ta hk' h.2.2.1) (abindsCl_mono hn abs hk' h.2.2.2)))
    | .projEq s _ ta _ ga r, _, _, hk, h => And.intro (tyCl_mono hn s hk h.1) (And.intro (argsCl_mono hn ta hk h.2.1) (And.intro (argsCl_mono hn ga hk h.2.2.1) (tyCl_mono hn r hk h.2.2.2)))
    | .wf t, _, _, hk, h | .sized t, _, _, hk, h => tyCl_mono hn t hk h
    | .forAll (.mk a gs) body, _, _, hk, h =>
      let hk' := Nat.add_le_add_right hk a
      And.intro (predsCl_mono hn gs hk' h.1) (predCl_mono hn body hk' h.2)
    | .impossible, _, _, _, _ => trivial
end

mutual
  private theorem openArg_id {n : Nat} {us : List Lt} : forall x k, argClosed n x k -> openLtAtArg k us x = x
    | .lt _, _, h => congrArg GenericArg.lt (openLtAtLt_id h) | .ty t, k, h => congrArg GenericArg.ty (openTy_id t k h) | .const _, _, _ => rfl
  private theorem openArgs_id {n : Nat} {us : List Lt} : forall xs k, argsClosed n xs k -> openLtAtArgs k us xs = xs
    | [], _, _ => rfl | a :: r, k, h => c2 (f := List.cons) (openArg_id a k h.1) (openArgs_id r k h.2)
  private theorem openABinds_id {n : Nat} {us : List Lt} : forall xs k, abindsClosed n xs k -> openLtAtABinds k us xs = xs
    | [], _, _ => rfl | .mk d a t :: r, k, h => c2 (f := fun x y => AssocBinding.mk d a x :: y) (openTy_id t k h.1) (openABinds_id r k h.2)
  private theorem openTys_id {n : Nat} {us : List Lt} : forall xs k, tysClosed n xs k -> openLtAtTys k us xs = xs
    | [], _, _ => rfl | t :: r, k, h => c2 (f := List.cons) (openTy_id t k h.1) (openTys_id r k h.2)
  private theorem openPreds_id {n : Nat} {us : List Lt} : forall xs k, predsClosed n xs k -> openLtAtPreds k us xs = xs
    | [], _, _ => rfl | p :: r, k, h => c2 (f := List.cons) (openPred_id p k h.1) (openPreds_id r k h.2)
  private theorem openTy_id {n : Nat} {us : List Lt} : forall t k, tyClosed n t k -> openLtAtTy k us t = t
    | .prim _, _, _ | .tvar _, _, _ => rfl
    | .ref _ m t, k, h => c2 (f := fun x y => Ty.ref x m y) (openLtAtLt_id h.1) (openTy_id t k h.2)
    | .rawPtr m t, k, h => congrArg (Ty.rawPtr m) (openTy_id t k h)
    | .adt id xs, k, h => congrArg (Ty.adt id) (openArgs_id xs k h)
    | .opaqueRef id xs, k, h => congrArg (Ty.opaqueRef id) (openArgs_id xs k h)
    | .closureRef id xs, k, h => congrArg (Ty.closureRef id) (openArgs_id xs k h)
    | .proj s tr ta a ga, k, h => c3 (f := fun x y z => Ty.proj x tr y a z) (openTy_id s k h.1) (openArgs_id ta k h.2.1) (openArgs_id ga k h.2.2)
    | .dynTrait (.mk (.mk a gs) tr ta abs) _, k, h =>
      c4 (f := fun g t ab l => Ty.dynTrait (.mk (.mk a g) tr t ab) l)
        (openPreds_id gs (k + a) h.2.1) (openArgs_id ta (k + a) h.2.2.1) (openABinds_id abs (k + a) h.2.2.2) (openLtAtLt_id h.1)
    | .fnPtr (.mk a gs) ps r, k, h =>
      c3 (f := fun g p q => Ty.fnPtr (.mk a g) p q) (openPreds_id gs (k + a) h.1) (openTys_id ps (k + a) h.2.1) (openTy_id r (k + a) h.2.2)
  private theorem openPred_id {n : Nat} {us : List Lt} : forall p k, predClosed n p k -> openLtAtPred k us p = p
    | .outlivesLt _ _, _, h => c2 (f := Pred.outlivesLt) (openLtAtLt_id h.1) (openLtAtLt_id h.2)
    | .outlivesTy t _, k, h => c2 (f := Pred.outlivesTy) (openTy_id t k h.1) (openLtAtLt_id h.2)
    | .traitBound s (.mk (.mk a gs) tr ta abs), k, h =>
      c4 (f := fun x g t ab => Pred.traitBound x (.mk (.mk a g) tr t ab))
        (openTy_id s k h.1) (openPreds_id gs (k + a) h.2.1) (openArgs_id ta (k + a) h.2.2.1) (openABinds_id abs (k + a) h.2.2.2)
    | .projEq s tr ta a ga r, k, h =>
      c4 (f := fun x y z w => Pred.projEq x tr y a z w) (openTy_id s k h.1) (openArgs_id ta k h.2.1) (openArgs_id ga k h.2.2.1) (openTy_id r k h.2.2.2)
    | .wf t, k, h => congrArg Pred.wf (openTy_id t k h) | .sized t, k, h => congrArg Pred.sized (openTy_id t k h)
    | .forAll (.mk a gs) body, k, h => c2 (f := fun g b => Pred.forAll (.mk a g) b) (openPreds_id gs (k + a) h.1) (openPred_id body (k + a) h.2)
    | .impossible, _, _ => rfl
end

mutual
  private theorem openArg_cl {n : Nat} {us : List Lt} (hus : forall j, j < us.length -> ltClosed n 0 (listGet us j .static)) :
      forall x k, argClosed n x (k + us.length) -> argClosed n (openLtAtArg k us x) k
    | .lt _, _, h => openLtAtLt_cl hus h | .ty t, k, h => openTy_cl hus t k h | .const _, _, _ => trivial
  private theorem openArgs_cl {n : Nat} {us : List Lt} (hus : forall j, j < us.length -> ltClosed n 0 (listGet us j .static)) :
      forall xs k, argsClosed n xs (k + us.length) -> argsClosed n (openLtAtArgs k us xs) k
    | [], _, _ => trivial | a :: r, k, h => And.intro (openArg_cl hus a k h.1) (openArgs_cl hus r k h.2)
  private theorem openABinds_cl {n : Nat} {us : List Lt} (hus : forall j, j < us.length -> ltClosed n 0 (listGet us j .static)) :
      forall xs k, abindsClosed n xs (k + us.length) -> abindsClosed n (openLtAtABinds k us xs) k
    | [], _, _ => trivial | .mk _ _ t :: r, k, h => And.intro (openTy_cl hus t k h.1) (openABinds_cl hus r k h.2)
  private theorem openTys_cl {n : Nat} {us : List Lt} (hus : forall j, j < us.length -> ltClosed n 0 (listGet us j .static)) :
      forall xs k, tysClosed n xs (k + us.length) -> tysClosed n (openLtAtTys k us xs) k
    | [], _, _ => trivial | t :: r, k, h => And.intro (openTy_cl hus t k h.1) (openTys_cl hus r k h.2)
  private theorem openPreds_cl {n : Nat} {us : List Lt} (hus : forall j, j < us.length -> ltClosed n 0 (listGet us j .static)) :
      forall xs k, predsClosed n xs (k + us.length) -> predsClosed n (openLtAtPreds k us xs) k
    | [], _, _ => trivial | p :: r, k, h => And.intro (openPred_cl hus p k h.1) (openPreds_cl hus r k h.2)
  private theorem openTy_cl {n : Nat} {us : List Lt} (hus : forall j, j < us.length -> ltClosed n 0 (listGet us j .static)) :
      forall t k, tyClosed n t (k + us.length) -> tyClosed n (openLtAtTy k us t) k
    | .prim _, _, _ | .tvar _, _, _ => trivial
    | .ref _ _ t, k, h => And.intro (openLtAtLt_cl hus h.1) (openTy_cl hus t k h.2)
    | .rawPtr _ t, k, h => openTy_cl hus t k h
    | .adt _ xs, k, h | .opaqueRef _ xs, k, h | .closureRef _ xs, k, h => openArgs_cl hus xs k h
    | .proj s _ ta _ ga, k, h => And.intro (openTy_cl hus s k h.1) (And.intro (openArgs_cl hus ta k h.2.1) (openArgs_cl hus ga k h.2.2))
    | .dynTrait (.mk (.mk a gs) _ ta abs) _, k, h =>
      let eq := add_rc k a us.length
      And.intro (openLtAtLt_cl hus h.1) (And.intro (openPreds_cl hus gs (k + a) (castP eq h.2.1))
        (And.intro (openArgs_cl hus ta (k + a) (castP eq h.2.2.1)) (openABinds_cl hus abs (k + a) (castP eq h.2.2.2))))
    | .fnPtr (.mk a gs) ps r, k, h =>
      let eq := add_rc k a us.length
      And.intro (openPreds_cl hus gs (k + a) (castP eq h.1)) (And.intro (openTys_cl hus ps (k + a) (castP eq h.2.1)) (openTy_cl hus r (k + a) (castP eq h.2.2)))
  private theorem openPred_cl {n : Nat} {us : List Lt} (hus : forall j, j < us.length -> ltClosed n 0 (listGet us j .static)) :
      forall p k, predClosed n p (k + us.length) -> predClosed n (openLtAtPred k us p) k
    | .outlivesLt _ _, _, h => And.intro (openLtAtLt_cl hus h.1) (openLtAtLt_cl hus h.2)
    | .outlivesTy t _, k, h => And.intro (openTy_cl hus t k h.1) (openLtAtLt_cl hus h.2)
    | .traitBound s (.mk (.mk a gs) _ ta abs), k, h =>
      let eq := add_rc k a us.length
      And.intro (openTy_cl hus s k h.1) (And.intro (openPreds_cl hus gs (k + a) (castP eq h.2.1))
        (And.intro (openArgs_cl hus ta (k + a) (castP eq h.2.2.1)) (openABinds_cl hus abs (k + a) (castP eq h.2.2.2))))
    | .projEq s _ ta _ ga r, k, h => And.intro (openTy_cl hus s k h.1) (And.intro (openArgs_cl hus ta k h.2.1) (And.intro (openArgs_cl hus ga k h.2.2.1) (openTy_cl hus r k h.2.2.2)))
    | .wf t, k, h | .sized t, k, h => openTy_cl hus t k h
    | .forAll (.mk a gs) body, k, h =>
      let eq := add_rc k a us.length
      And.intro (openPreds_cl hus gs (k + a) (castP eq h.1)) (openPred_cl hus body (k + a) (castP eq h.2))
    | .impossible, _, _ => trivial
end

private theorem ctxFresh_open {G : Ctx} (hF : CtxFresh G) (a : Nat) : CtxFresh (G.openBinder a).1 := by
  dsimp only [Ctx.openBinder, CtxFresh]
  refine And.intro (fun l hl => ?_) (And.intro (fun l hl => Nat.lt_of_lt_of_le (hF.2.1 l hl) (Nat.le_add_right _ _)) (fun l hl => Nat.lt_of_lt_of_le (hF.2.2 l hl) (Nat.le_add_right _ _)))
  cases List.mem_append.mp hl with | inl h1 => exact Nat.lt_of_lt_of_le (hF.1 l h1) (Nat.le_add_right _ _) | inr h2 => exact mem_range h2

private theorem ltCl_of_wf {G : Ctx} (hF : CtxFresh G) : forall {l}, LtWf G l -> ltClosed G.nextFresh 0 l
  | .static, _ | .fnBody, _ => trivial | .fvar id, h => hF.1 id h | .bvar _, h => False.elim h
private theorem ltNoBvar_of_cl {n : Nat} : forall {l}, ltClosed n 0 l -> ltNoBvar l
  | .static, _ | .fnBody, _ | .fvar _, _ => trivial | .bvar _, h => False.elim (Nat.not_lt_zero _ h)
private theorem noBvar_nil : forall j, j < ([] : List Lt).length -> ltNoBvar (listGet [] j .static) := fun _ h => False.elim (Nat.not_lt_zero _ h)
private theorem len_fvars_range (n a : Nat) : (fvars (rangeList n a)).length = a := by dsimp only [fvars]; rw [List.length_map, len_range]
private theorem fresh_ltCl (n a : Nat) : forall j, j < (fvars (rangeList n a)).length -> ltClosed (n + a) 0 (listGet (fvars (rangeList n a)) j .static) := by
  intro j hj; rw [len_fvars_range] at hj; dsimp only [fvars]
  rw [listGet_map Lt.fvar (rangeList n a) j 0 .static (by rw [len_range]; exact hj), listGet_range n a j 0 hj]
  exact Nat.add_lt_add_left hj n
private theorem fresh_noBvar (n a : Nat) : forall j, j < (fvars (rangeList n a)).length -> ltNoBvar (listGet (fvars (rangeList n a)) j .static) :=
  fun j hj => ltNoBvar_of_cl (fresh_ltCl n a j hj)

/-! 4. `LtOpenAgree` extensionality for `semTyIdeal`, `satWfTy`, and `satPredAux` -/

private theorem evalLt_nb {M : Poset} (rho : Val M) (lt1 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier) :
    forall {l}, ltNoBvar l -> evalLt { rho with lt := lt1, bvars := bv1 } l = evalLt { rho with lt := lt1, bvars := bv2 } l
  | .static, _ | .fnBody, _ | .fvar _, _ => rfl | .bvar _, h => False.elim h

private theorem agree_withBvars {M : Poset} {rho : Val M} {n k : Nat} {us : List Lt}
    {lt1 lt2 : LtId -> M.Carrier} {bv1 bv2 : List M.Carrier} (ws : List M.Carrier)
    (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
    (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) :
    LtOpenAgree n (k + ws.length) us (evalLt { rho with lt := lt1, bvars := ws ++ bv1 }) (evalLt { rho with lt := lt2, bvars := ws ++ bv2 }) := by
  refine And.intro rfl (And.intro rfl (And.intro hag.2.2.1 (And.intro ?_ ?_)))
  . intro idx hidx; dsimp only [evalLt]
    cases Nat.lt_or_ge idx ws.length with
    | inl hlt => rw [listGet_app_l ws bv1 idx M.top hlt, listGet_app_l ws bv2 idx M.top hlt]
    | inr hge =>
      have hm : idx = ws.length + (idx - ws.length) := (Nat.add_sub_cancel' hge).symm
      rw [hm, listGet_app_r, listGet_app_r]; exact hag.2.2.2.1 (idx - ws.length) (Nat.sub_lt_left_of_lt_add hge (by rw [Nat.add_comm] at hidx; exact hidx))
  . intro j hj; rw [evalLt_nb rho lt1 (ws ++ bv1) bv1 (hnb j hj), hag.2.2.2.2 j hj]; dsimp only [evalLt]
    have hm : (k + ws.length) + j = ws.length + (k + j) := by rw [Nat.add_comm k ws.length, Nat.add_assoc]
    rw [hm, listGet_app_r]

private theorem agree_evalLt {M : Poset} {n k : Nat} {us : List Lt} {e1 e2 : Lt -> M.Carrier}
    (hag : LtOpenAgree n k us e1 e2) : forall {l}, ltClosed n (k + us.length) l -> e1 (openLtAtLt k us l) = e2 l
  | .static, _ => hag.1 | .fnBody, _ => hag.2.1 | .fvar i, hi => hag.2.2.1 i hi
  | .bvar idx, hidx => by
    dsimp only [openLtAtLt]
    cases hb : Nat.blt idx k with
    | true => exact hag.2.2.2.1 idx (Nat.blt_eq.mp hb)
    | false =>
      have hge := blt_false_ge hb
      have hj : idx - k < us.length := Nat.sub_lt_left_of_lt_add hge hidx
      rw [nat_sub_eq, listGet_irrel us (idx - k) (.bvar idx) .static hj, hag.2.2.2.2 _ hj, Nat.add_sub_cancel' hge]

section
variable {P : Prog} {M : Poset} {rho : Val M}
mutual
  private theorem semArg_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) (c : M.Carrier) :
      forall x, argClosed n x (k + us.length) -> (semArgIdealAux P M (openLtAtArg k us x) { rho with lt := lt1, bvars := bv1 } c <-> semArgIdealAux P M x { rho with lt := lt2, bvars := bv2 } c)
    | .lt _, hl => by dsimp only [openLtAtArg, mapAstArg, semArgIdealAux]; rw [agree_evalLt hag hl]
    | .ty t, ht => semTy_open hext hnb lt1 lt2 bv1 bv2 hag c t ht
    | .const _, _ => Iff.rfl
  private theorem semArgs_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) (c : M.Carrier) :
      forall xs, argsClosed n xs (k + us.length) -> (semArgsIdealAux P M (openLtAtArgs k us xs) { rho with lt := lt1, bvars := bv1 } c <-> semArgsIdealAux P M xs { rho with lt := lt2, bvars := bv2 } c)
    | [], _ => Iff.rfl | a :: r, h => and_congr (semArg_open hext hnb lt1 lt2 bv1 bv2 hag c a h.1) (semArgs_open hext hnb lt1 lt2 bv1 bv2 hag c r h.2)
  private theorem semCap_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) (uL uT : List Nat) (c : M.Carrier) :
      forall xs li ti, argsClosed n xs (k + us.length) -> (semCapArgsAux P M uL uT (openLtAtArgs k us xs) li ti { rho with lt := lt1, bvars := bv1 } c <-> semCapArgsAux P M uL uT xs li ti { rho with lt := lt2, bvars := bv2 } c)
    | [], _, _, _ => Iff.rfl
    | .lt _ :: r, li, ti, h => and_congr (by dsimp only [openLtAtArgs, mapAstArgs, mapAstArg]; rw [agree_evalLt hag h.1]) (semCap_open hext hnb lt1 lt2 bv1 bv2 hag uL uT c r (li + 1) ti h.2)
    | .ty t :: r, li, ti, h => and_congr (imp_congr_right fun _ => semTy_open hext hnb lt1 lt2 bv1 bv2 hag c t h.1) (semCap_open hext hnb lt1 lt2 bv1 bv2 hag uL uT c r li (ti + 1) h.2)
    | .const _ :: r, li, ti, h => semCap_open hext hnb lt1 lt2 bv1 bv2 hag uL uT c r li ti h.2
  private theorem semTys_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) (c : M.Carrier) :
      forall xs, tysClosed n xs (k + us.length) -> (semTysIdealAux P M (openLtAtTys k us xs) { rho with lt := lt1, bvars := bv1 } c <-> semTysIdealAux P M xs { rho with lt := lt2, bvars := bv2 } c)
    | [], _ => Iff.rfl | t :: r, h => and_congr (semTy_open hext hnb lt1 lt2 bv1 bv2 hag c t h.1) (semTys_open hext hnb lt1 lt2 bv1 bv2 hag c r h.2)
  private theorem semTy_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) (c : M.Carrier) :
      forall t, tyClosed n t (k + us.length) -> (semTyIdealAux P M (openLtAtTy k us t) { rho with lt := lt1, bvars := bv1 } c <-> semTyIdealAux P M t { rho with lt := lt2, bvars := bv2 } c)
    | .prim _, _ | .tvar _, _ => Iff.rfl
    | .ref _ _ t, h => and_congr (by dsimp only [openLtAtTy, mapAstTy]; rw [agree_evalLt hag h.1]) (semTy_open hext hnb lt1 lt2 bv1 bv2 hag c t h.2)
    | .rawPtr _ t, h => semTy_open hext hnb lt1 lt2 bv1 bv2 hag c t h
    | .adt _ xs, h => semArgs_open hext hnb lt1 lt2 bv1 bv2 hag c xs h
    | .proj s tr ta a ga, h => (hext n k k us us lt1 lt2 bv1 bv2 bv1 bv2 hnb hnb hag hag).1 s tr ta a ga c h.1 h.2.1 h.2.2
    | .dynTrait (.mk (.mk _ _) _ _ _) _, h => by dsimp only [openLtAtTy, mapAstTy, semTyIdealAux]; rw [agree_evalLt hag h.1]
    | .fnPtr (.mk a _) ps r, h => by
      dsimp only [openLtAtTy, mapAstTy, mapAstBinder, Binder.arity, semTyIdealAux, Val.withBvars]
      have hag' := agree_withBvars (repTop M a) hnb hag; rw [len_repTop M a] at hag'
      have eq := add_rc k a us.length
      exact and_congr (semTys_open hext hnb lt1 lt2 _ _ hag' c ps (castP eq h.2.1)) (semTy_open hext hnb lt1 lt2 _ _ hag' c r (castP eq h.2.2))
    | .opaqueRef id xs, h => by
      dsimp only [openLtAtTy, mapAstTy, semTyIdealAux]
      cases Nat.blt id P.opaques.size with
      | true => exact semCap_open hext hnb lt1 lt2 bv1 bv2 hag _ _ c xs 0 0 h
      | false => exact semArgs_open hext hnb lt1 lt2 bv1 bv2 hag c xs h
    | .closureRef id xs, h => (hext n k k us us lt1 lt2 bv1 bv2 bv1 bv2 hnb hnb hag hag).2.2.2.1 id xs c h
end

private theorem satABindsEq_open (hext : ValExt rho) {n kS kA : Nat} {usS usA : List Lt}
    (hnbS : forall j, j < usS.length -> ltNoBvar (listGet usS j .static))
    (hnbA : forall j, j < usA.length -> ltNoBvar (listGet usA j .static))
    (lt1 lt2 : LtId -> M.Carrier) (bv1S bv2S bv1A bv2A : List M.Carrier)
    (hagS : LtOpenAgree n kS usS (evalLt { rho with lt := lt1, bvars := bv1S }) (evalLt { rho with lt := lt2, bvars := bv2S }))
    (hagA : LtOpenAgree n kA usA (evalLt { rho with lt := lt1, bvars := bv1A }) (evalLt { rho with lt := lt2, bvars := bv2A }))
    (s : Ty) (tr : TraitId) (ta : List GenericArg) (hs : tyClosed n s (kS + usS.length)) (hta : argsClosed n ta (kA + usA.length)) :
    forall abs, abindsClosed n abs (kA + usA.length) ->
      (satABindsEq P M (openLtAtTy kS usS s) tr (openLtAtArgs kA usA ta) (openLtAtABinds kA usA abs)
        (evalLt { rho with lt := lt1, bvars := bv1S }) { rho with lt := lt1, bvars := bv1A } <->
       satABindsEq P M s tr ta abs (evalLt { rho with lt := lt2, bvars := bv2S }) { rho with lt := lt2, bvars := bv2A })
  | [], _ => Iff.rfl
  | .mk _ aid rhs :: r, h =>
    and_congr (forall_congr' fun c => iff_congr ((hext n kS kA usS usA lt1 lt2 bv1S bv2S bv1A bv2A hnbS hnbA hagS hagA).1 s tr ta aid [] c hs hta trivial)
                (semTy_open hext hnbA lt1 lt2 bv1A bv2A hagA c rhs h.1))
      (satABindsEq_open hext hnbS hnbA lt1 lt2 bv1S bv2S bv1A bv2A hagS hagA s tr ta hs hta r h.2)

mutual
  private theorem satWfArg_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) :
      forall x, argClosed n x (k + us.length) -> (satWfArg P M (openLtAtArg k us x) { rho with lt := lt1, bvars := bv1 } <-> satWfArg P M x { rho with lt := lt2, bvars := bv2 })
    | .lt _, _ | .const _, _ => Iff.rfl | .ty t, ht => satWfTy_open hext hnb lt1 lt2 bv1 bv2 hag t ht
  private theorem satWfArgs_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) :
      forall xs, argsClosed n xs (k + us.length) -> (satWfArgs P M (openLtAtArgs k us xs) { rho with lt := lt1, bvars := bv1 } <-> satWfArgs P M xs { rho with lt := lt2, bvars := bv2 })
    | [], _ => Iff.rfl | a :: r, h => and_congr (satWfArg_open hext hnb lt1 lt2 bv1 bv2 hag a h.1) (satWfArgs_open hext hnb lt1 lt2 bv1 bv2 hag r h.2)
  private theorem satWfABinds_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) :
      forall xs, abindsClosed n xs (k + us.length) -> (satWfABinds P M (openLtAtABinds k us xs) { rho with lt := lt1, bvars := bv1 } <-> satWfABinds P M xs { rho with lt := lt2, bvars := bv2 })
    | [], _ => Iff.rfl | .mk _ _ t :: r, h => and_congr (satWfTy_open hext hnb lt1 lt2 bv1 bv2 hag t h.1) (satWfABinds_open hext hnb lt1 lt2 bv1 bv2 hag r h.2)
  private theorem satWfTys_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) :
      forall xs, tysClosed n xs (k + us.length) -> (satWfTys P M (openLtAtTys k us xs) { rho with lt := lt1, bvars := bv1 } <-> satWfTys P M xs { rho with lt := lt2, bvars := bv2 })
    | [], _ => Iff.rfl | t :: r, h => and_congr (satWfTy_open hext hnb lt1 lt2 bv1 bv2 hag t h.1) (satWfTys_open hext hnb lt1 lt2 bv1 bv2 hag r h.2)
  private theorem satPreds_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) :
      forall xs, predsClosed n xs (k + us.length) -> (satPreds P M (openLtAtPreds k us xs) { rho with lt := lt1, bvars := bv1 } <-> satPreds P M xs { rho with lt := lt2, bvars := bv2 })
    | [], _ => Iff.rfl | p :: r, h => and_congr (satPred_open hext hnb lt1 lt2 bv1 bv2 hag p h.1) (satPreds_open hext hnb lt1 lt2 bv1 bv2 hag r h.2)
  private theorem satWfTy_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) :
      forall t, tyClosed n t (k + us.length) -> (satWfTy P M (openLtAtTy k us t) { rho with lt := lt1, bvars := bv1 } <-> satWfTy P M t { rho with lt := lt2, bvars := bv2 })
    | .prim _, _ | .tvar _, _ => Iff.rfl
    | .ref _ _ t, h => and_congr (satWfTy_open hext hnb lt1 lt2 bv1 bv2 hag t h.2)
        (by dsimp only [openLtAtTy, mapAstTy, semTyIdeal]; rw [agree_evalLt hag h.1]; exact semTy_open hext hnb lt1 lt2 bv1 bv2 hag _ t h.2)
    | .rawPtr _ t, h => satWfTy_open hext hnb lt1 lt2 bv1 bv2 hag t h
    | .adt id xs, h => and_congr Iff.rfl (and_congr (satWfArgs_open hext hnb lt1 lt2 bv1 bv2 hag xs h) ((hext n k k us us lt1 lt2 bv1 bv2 bv1 bv2 hnb hnb hag hag).2.2.2.2 id xs h))
    | .proj s tr ta _ ga, h =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr (satWfTy_open hext hnb lt1 lt2 bv1 bv2 hag s h.1)
        (and_congr (satWfArgs_open hext hnb lt1 lt2 bv1 bv2 hag ta h.2.1)
          (and_congr (satWfArgs_open hext hnb lt1 lt2 bv1 bv2 hag ga h.2.2) ((hext n k k us us lt1 lt2 bv1 bv2 bv1 bv2 hnb hnb hag hag).2.1 s tr ta h.1 h.2.1)))))
    | .dynTrait (.mk (.mk a gs) _ ta abs) _, h =>
      and_congr Iff.rfl (forall_congr' fun vs => imp_congr_right fun hvs => by
        have hag' := agree_withBvars vs hnb hag; rw [hvs] at hag'; have eq := add_rc k a us.length
        exact imp_congr (satPreds_open hext hnb lt1 lt2 _ _ hag' gs (castP eq h.2.1))
          (and_congr (satWfArgs_open hext hnb lt1 lt2 _ _ hag' ta (castP eq h.2.2.1)) (satWfABinds_open hext hnb lt1 lt2 _ _ hag' abs (castP eq h.2.2.2))))
    | .fnPtr (.mk a gs) ps r, h =>
      forall_congr' fun vs => imp_congr_right fun hvs => by
        have hag' := agree_withBvars vs hnb hag; rw [hvs] at hag'; have eq := add_rc k a us.length
        exact imp_congr (satPreds_open hext hnb lt1 lt2 _ _ hag' gs (castP eq h.1))
          (and_congr (satWfTys_open hext hnb lt1 lt2 _ _ hag' ps (castP eq h.2.1)) (satWfTy_open hext hnb lt1 lt2 _ _ hag' r (castP eq h.2.2)))
    | .opaqueRef _ xs, h | .closureRef _ xs, h => and_congr Iff.rfl (satWfArgs_open hext hnb lt1 lt2 bv1 bv2 hag xs h)
  private theorem satPred_open (hext : ValExt rho) {n k : Nat} {us : List Lt} (hnb : forall j, j < us.length -> ltNoBvar (listGet us j .static))
      (lt1 lt2 : LtId -> M.Carrier) (bv1 bv2 : List M.Carrier)
      (hag : LtOpenAgree n k us (evalLt { rho with lt := lt1, bvars := bv1 }) (evalLt { rho with lt := lt2, bvars := bv2 })) :
      forall p, predClosed n p (k + us.length) -> (satPredAux P M (openLtAtPred k us p) { rho with lt := lt1, bvars := bv1 } <-> satPredAux P M p { rho with lt := lt2, bvars := bv2 })
    | .outlivesLt _ _, h => by dsimp only [openLtAtPred, mapAstPred, satPredAux]; rw [agree_evalLt hag h.1, agree_evalLt hag h.2]
    | .outlivesTy t _, h => by dsimp only [openLtAtPred, mapAstPred, satPredAux, semTyIdeal]; rw [agree_evalLt hag h.2]; exact semTy_open hext hnb lt1 lt2 bv1 bv2 hag _ t h.1
    | .impossible, _ => Iff.rfl
    | .projEq s tr ta a ga rhs, h =>
      forall_congr' fun c => iff_congr ((hext n k k us us lt1 lt2 bv1 bv2 bv1 bv2 hnb hnb hag hag).1 s tr ta a ga c h.1 h.2.1 h.2.2.1) (semTy_open hext hnb lt1 lt2 bv1 bv2 hag c rhs h.2.2.2)
    | .sized t, h => (hext n k k us us lt1 lt2 bv1 bv2 bv1 bv2 hnb hnb hag hag).2.2.1 t h
    | .traitBound s (.mk (.mk a gs) tr ta abs), h =>
      forall_congr' fun vs => imp_congr_right fun hvs => by
        have hag' := agree_withBvars vs hnb hag; rw [hvs] at hag'; have eq := add_rc k a us.length
        exact imp_congr (satPreds_open hext hnb lt1 lt2 _ _ hag' gs (castP eq h.2.1))
          (and_congr ((hext n k (k + a) us us lt1 lt2 bv1 bv2 _ _ hnb hnb hag hag').2.1 s tr ta h.1 (castP eq h.2.2.1))
            (satABindsEq_open hext hnb hnb lt1 lt2 bv1 bv2 _ _ hag hag' s tr ta h.1 (castP eq h.2.2.1) abs (castP eq h.2.2.2)))
    | .wf t, h => satWfTy_open hext hnb lt1 lt2 bv1 bv2 hag t h
    | .forAll (.mk a gs) body, h =>
      forall_congr' fun vs => imp_congr_right fun hvs => by
        have hag' := agree_withBvars vs hnb hag; rw [hvs] at hag'; have eq := add_rc k a us.length
        exact imp_congr (satPreds_open hext hnb lt1 lt2 _ _ hag' gs (castP eq h.1)) (satPred_open hext hnb lt1 lt2 _ _ hag' body (castP eq h.2))
end
end

private theorem agree_inst {M : Poset} (rho : Val M) (n : Nat) (theta : List Lt) :
    LtOpenAgree n 0 theta (evalLt { rho with lt := rho.lt, bvars := rho.bvars })
      (evalLt { rho with lt := rho.lt, bvars := theta.map (evalLt rho) ++ rho.bvars }) := by
  refine And.intro rfl (And.intro rfl (And.intro (fun _ _ => rfl) (And.intro (fun _ h => False.elim (Nat.not_lt_zero _ h)) ?_)))
  intro j hj; dsimp only [evalLt]; rw [Nat.zero_add, listGet_app_l _ _ j M.top (by rw [List.length_map]; exact hj), listGet_map (evalLt rho) theta j .static M.top hj]; cases listGet theta j .static <;> rfl

private theorem agree_fresh {M : Poset} (rho : Val M) (n : Nat) (vs : List M.Carrier) :
    LtOpenAgree n 0 (fvars (rangeList n vs.length))
      (evalLt { rho with lt := overrideLt rho.lt (zipList (rangeList n vs.length) vs), bvars := rho.bvars })
      (evalLt { rho with lt := rho.lt, bvars := vs ++ rho.bvars }) := by
  refine And.intro rfl (And.intro rfl (And.intro (fun i hi => overrideLt_lt rho.lt n vs i hi) (And.intro (fun _ h => False.elim (Nat.not_lt_zero _ h)) ?_)))
  intro j hj; rw [len_fvars_range] at hj; dsimp only [fvars]
  rw [Nat.zero_add, listGet_map Lt.fvar (rangeList n vs.length) j 0 .static (by rw [len_range]; exact hj), listGet_range n vs.length j 0 hj]
  dsimp only [evalLt]; rw [overrideLt_hit rho.lt n vs j hj, listGet_app_l vs rho.bvars j M.top hj]

private theorem agree_weaken {M : Poset} (rho : Val M) (n : Nat) (vs : List M.Carrier) :
    LtOpenAgree n 0 [] (evalLt { rho with lt := overrideLt rho.lt (zipList (rangeList n vs.length) vs), bvars := rho.bvars })
      (evalLt { rho with lt := rho.lt, bvars := rho.bvars }) :=
  And.intro rfl (And.intro rfl (And.intro (fun i hi => overrideLt_lt rho.lt n vs i hi)
    (And.intro (fun _ h => False.elim (Nat.not_lt_zero _ h)) (fun _ h => False.elim (Nat.not_lt_zero _ h)))))

private theorem dropChainSat_weaken {M : Poset} (rho : Val M) (n : Nat) (vs : List M.Carrier) :
    forall ds, (forall d, List.Mem d ds -> d < n) -> dropChainSat M rho ds ->
      dropChainSat M (rho.withFvars (zipList (rangeList n vs.length) vs)) ds
  | [], _, _ | [_], _, _ => trivial
  | a :: b :: r, hds, hdc => by
    dsimp only [dropChainSat, Val.withFvars]
    rw [overrideLt_lt rho.lt n vs a (hds a (List.Mem.head _)), overrideLt_lt rho.lt n vs b (hds b (List.Mem.tail _ (List.Mem.head _)))]
    exact And.intro hdc.1 (dropChainSat_weaken rho n vs (b :: r) (fun d hd => hds d (List.Mem.tail _ hd)) hdc.2)

private theorem satCtx_weaken {M : Poset} {G : Ctx} {rho : Val M} (hF : CtxFresh G) (hCtx : SatCtx M G rho) (vs : List M.Carrier) :
    SatCtx M (G.openBinder vs.length).1 (rho.withFvars (zipList (rangeList G.nextFresh vs.length) vs)) :=
  { frame := hCtx.frame
    loc := fun l hl => by dsimp only [Ctx.openBinder, Val.withFvars] at *; rw [overrideLt_lt rho.lt G.nextFresh vs l (hF.2.1 l hl)]; exact hCtx.loc l hl
    drop := fun d hd => by dsimp only [Ctx.openBinder, Val.withFvars] at *; rw [overrideLt_lt rho.lt G.nextFresh vs d (hF.2.2 d hd)]; exact hCtx.drop d hd
    dropChain := dropChainSat_weaken rho G.nextFresh vs G.dropLts hF.2.2 hCtx.dropChain }

private theorem satProg_withLt {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M}
    (hProg : SatProg P ts M rho) (lt' : LtId -> M.Carrier) : SatProg P ts M { rho with lt := lt' } :=
  { ext := hProg.ext, impl_sound := hProg.impl_sound, assoc_sound := hProg.assoc_sound
    proj_components := hProg.proj_components, proj_norm_congr := hProg.proj_norm_congr
    super_sound := hProg.super_sound, assoc_item_bounds_sound := hProg.assoc_item_bounds_sound
    impl_assoc_sound := hProg.impl_assoc_sound, dyn_self_sound := hProg.dyn_self_sound
    dyn_assoc_sound := hProg.dyn_assoc_sound, dyn_super_assoc_sound := hProg.dyn_super_assoc_sound
    opaque_outlives := hProg.opaque_outlives
    opaque_bounds := hProg.opaque_bounds, closure_ideal := hProg.closure_ideal
    adt_clauses_sound := hProg.adt_clauses_sound, sized_closed := hProg.sized_closed }

private theorem openEnv_sat {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M}
    {G : Ctx} {D : Delta} {a : Nat} {gs : List Pred} {vs : List M.Carrier}
    (hF : CtxFresh G) (hDcl : listAll (fun p => predClosed G.nextFresh p 0) D) (hGcl : predsClosed G.nextFresh gs a)
    (hCtx : SatCtx M G rho) (hProg : SatProg P ts M rho) (hD : SatDelta P ts M rho D)
    (hvs : vs.length = a) (hgs : satPreds P M gs (rho.withBvars vs)) :
    let oe := openEnv G D (.mk a gs)
    let rho1 := rho.withFvars (zipList (rangeList G.nextFresh a) vs)
    CtxFresh oe.1 /\ listAll (fun p => predClosed oe.1.nextFresh p 0) oe.2.1 /\
    SatCtx M oe.1 rho1 /\ SatProg P ts M rho1 /\ SatDelta P ts M rho1 oe.2.1 := by
  subst hvs; dsimp only [openEnv, Binder.arity, Binder.guards, Ctx.openBinder]
  have hlen := len_fvars_range G.nextFresh vs.length
  have hGop := listAll_of_predsCl (openPreds_cl (fresh_ltCl G.nextFresh vs.length) gs 0 (predsCl_mono (Nat.le_add_right _ _) gs (by rw [Nat.zero_add, hlen]; exact Nat.le_refl _) hGcl))
  have hGsat := (satPreds_open (rho := rho) hProg.ext (fresh_noBvar G.nextFresh vs.length) _ _ _ _ (agree_fresh rho G.nextFresh vs) gs (castP (by rw [Nat.zero_add, hlen]) hGcl)).mpr hgs
  refine And.intro (ctxFresh_open hF vs.length) (And.intro ?_ (And.intro (satCtx_weaken hF hCtx vs) (And.intro (satProg_withLt hProg _) ?_)))
  . intro p hp; cases List.mem_append.mp hp with | inl hd => exact predCl_mono (Nat.le_add_right _ _) p (Nat.le_refl 0) (hDcl p hd) | inr hg => exact hGop p hg
  . intro p hp hne; cases List.mem_append.mp hp with
    | inr hg => exact satPreds_iff.mp hGsat p hg
    | inl hd =>
      have hpc := hDcl p hd
      have heq := satPred_open (P := P) (rho := rho) (us := []) hProg.ext noBvar_nil _ _ _ _ (agree_weaken rho G.nextFresh vs) p hpc
      rw [openPred_id p 0 hpc] at heq; exact heq.mpr (hD p hd hne)

private theorem open_abinds_wf {P : Prog} {M : Poset} {rho1 : Val M} {n : Nat} {us : List Lt}
    (wf : Ty -> Prop) (hw : forall t, wf t -> tyClosed n t 0 -> satWfTy P M t rho1)
    (hus : forall j, j < us.length -> ltClosed n 0 (listGet us j .static)) :
    forall ys, listAll (fun ab => wf (openLtTy us ab.ty)) ys -> abindsClosed n ys us.length ->
      satWfABinds P M (openLtABinds us ys) rho1
  | [], _, _ => trivial
  | .mk _ _ w :: r, hall, hcl =>
    And.intro (hw _ (hall _ (List.Mem.head r)) (openTy_cl hus w 0 (castP (by rw [Nat.zero_add]) hcl.1)))
      (open_abinds_wf wf hw hus r (fun x hx => hall x (List.Mem.tail _ hx)) hcl.2)

private theorem instGuards_sat {P : Prog} {M : Poset} {rho : Val M} {n : Nat} {theta : List Lt}
    (ent : Pred -> Prop) (he : forall p, ent p -> predClosed n p 0 -> satPredAux P M p rho)
    (hth : forall j, j < theta.length -> ltClosed n 0 (listGet theta j .static)) :
    forall gs, listAll (fun g => ent (openLtPred theta g)) gs -> predsClosed n gs theta.length ->
      satPreds P M (openLtPreds theta gs) rho
  | [], _, _ => trivial
  | g :: r, hall, hcl =>
    And.intro (he _ (hall g (List.Mem.head r)) (openPred_cl hth g 0 (castP (by rw [Nat.zero_add]) hcl.1)))
      (instGuards_sat ent he hth r (fun x hx => hall x (List.Mem.tail _ hx)) hcl.2)

/-! 5. Outlives chase (`LtGe`) soundness -/

def evalLtNat {M : Poset} (rho : Val M) : Nat -> M.Carrier | 0 => M.top | 1 => rho.fnBody | k + 2 => rho.lt k

private theorem ltToNat_eval {M : Poset} (rho : Val M) : forall {l : Lt} {u : Nat}, ltToNat l = some u -> evalLtNat rho u = evalLt rho l
  | .static, _, h | .fnBody, _, h | .fvar _, _, h => by cases Option.some.inj h; rfl

private theorem dropChain_sound {M : Poset} {rho : Val M} :
    forall {ds : List LtId}, dropChainSat M rho ds -> forall {u v : Nat}, List.Mem (u, v) (dropChainEdges ds) -> M.ge (evalLtNat rho u) (evalLtNat rho v)
  | [], _, _, _, h | [_], _, _, _, h => nomatch h
  | _ :: _ :: _, hs, _, _, List.Mem.head _ => hs.1
  | _ :: _ :: _, hs, _, _, List.Mem.tail _ ht => dropChain_sound hs.2 ht

private theorem mem_substItemABinds {lts : List Lt} {tys : List Ty} :
    forall {xs : List AssocBinding} {qtr : TraitId} {aid : AssocId} {u : Ty},
      List.Mem (.mk qtr aid u) (substItemABinds lts tys xs) ->
      exists rhs, List.Mem (.mk qtr aid rhs) xs /\ u = substItemTy lts tys rhs
  | [], _, _, _, h => nomatch h
  | .mk _ _ rhs :: r, _, _, _, List.Mem.head _ => Exists.intro rhs (And.intro (List.Mem.head r) rfl)
  | x :: _, _, _, _, List.Mem.tail _ ht =>
    match mem_substItemABinds ht with
    | Exists.intro rhs hr => Exists.intro rhs (And.intro (List.Mem.tail x hr.1) hr.2)

private theorem mem_clauseProjEqs {P : Prog} {tr : TraitId} {ta : List GenericArg} {qtr : TraitId} {aid : AssocId} {u : Ty}
    (htr : tr < P.traits.size) :
    forall {cs : List Pred},
      (forall q, List.Mem q cs -> List.Mem q (P.traits.getD tr default).clauses) ->
      List.Mem (.mk qtr aid u) (clauseProjEqs (P.traits.getD tr default).arityTy ta cs) ->
      SuperAssocOf P tr ta qtr aid u
  | [], _, h => nomatch h
  | q :: rest, hsub, h => by
    have hrest := fun x hx => hsub x (List.Mem.tail q hx)
    dsimp only [clauseProjEqs, List.foldr] at h
    cases q with
    | projEq s0 q0 ta0 a0 ga0 rhs0 => cases s0 with
      | tvar k => cases ga0 with
        | nil =>
          dsimp only at h
          cases hb : Nat.beq k (P.traits.getD tr default).arityTy with
          | true =>
            rw [hb] at h; cases h with
            | head =>
              have hk := Nat.eq_of_beq_eq_true hb
              exact SuperAssocOf.clauseProj htr (by rw [<- hk]; exact hsub _ (List.Mem.head rest))
            | tail _ ht => exact mem_clauseProjEqs htr hrest ht
          | false => rw [hb] at h; exact mem_clauseProjEqs htr hrest h
        | cons _ _ => exact mem_clauseProjEqs htr hrest h
      | prim _ | ref _ _ _ | rawPtr _ _ | adt _ _ | proj _ _ _ _ _ | dynTrait _ _ | fnPtr _ _ _ | opaqueRef _ _ | closureRef _ _ =>
        exact mem_clauseProjEqs htr hrest h
    | traitBound s0 ptr0 => cases s0 with
      | tvar k => cases ptr0 with
        | mk bd0 tr0 ta0 sab0 => cases bd0 with
          | mk ar0 gs0 => cases ar0 with
            | zero => cases gs0 with
              | nil =>
                change List.Mem (.mk qtr aid u) (if Nat.beq k (P.traits.getD tr default).arityTy then substItemABinds (argsLts ta) (argsTys ta) sab0 ++ clauseProjEqs (P.traits.getD tr default).arityTy ta rest else clauseProjEqs (P.traits.getD tr default).arityTy ta rest) at h
                cases hb : Nat.beq k (P.traits.getD tr default).arityTy with
                | true =>
                  rw [hb] at h
                  cases List.mem_append.mp h with
                  | inl hm =>
                    match mem_substItemABinds hm with
                    | Exists.intro rhs hr =>
                      rw [hr.2]; have hk := Nat.eq_of_beq_eq_true hb
                      exact SuperAssocOf.clauseBind htr (by rw [<- hk]; exact hsub _ (List.Mem.head rest)) hr.1
                  | inr hr => exact mem_clauseProjEqs htr hrest hr
                | false => rw [hb] at h; exact mem_clauseProjEqs htr hrest h
              | cons _ _ => exact mem_clauseProjEqs htr hrest h
            | succ _ => exact mem_clauseProjEqs htr hrest h
      | prim _ | ref _ _ _ | rawPtr _ _ | adt _ _ | proj _ _ _ _ _ | dynTrait _ _ | fnPtr _ _ _ | opaqueRef _ _ | closureRef _ _ =>
        exact mem_clauseProjEqs htr hrest h
    | outlivesLt _ _ | outlivesTy _ _ | wf _ | sized _ | forAll _ _ | impossible =>
      exact mem_clauseProjEqs htr hrest h

private theorem mem_superAssocFold {P : Prog} {fuel : Nat} {tr : TraitId} {ta : List GenericArg} {qtr : TraitId} {aid : AssocId} {u : Ty}
    (htr : tr < P.traits.size)
    (ih : forall sid sargs, List.Mem (.mk qtr aid u) (superAssocEqs P fuel sid sargs) -> SuperAssocOf P sid sargs qtr aid u) :
    forall {sups : List PolyTraitRef},
      (forall sup, List.Mem sup sups -> List.Mem sup (P.traits.getD tr default).supers) ->
      List.Mem (.mk qtr aid u) (sups.foldr (fun sup acc => match sup with
        | .mk (.mk 0 []) sid sargs sab =>
          substItemABinds (argsLts ta) (argsTys ta) sab ++ superAssocEqs P fuel sid (instArgs ta sargs) ++ acc
        | _ => acc) []) ->
      SuperAssocOf P tr ta qtr aid u
  | [], _, h => nomatch h
  | sup :: rest, hsub, h => by
    have hrest := fun x hx => hsub x (List.Mem.tail sup hx)
    dsimp only [List.foldr] at h
    cases sup with
    | mk bd sid sargs sab => cases bd with
      | mk ar gs => cases ar with
        | zero => cases gs with
          | nil =>
            cases List.mem_append.mp h with
            | inr hr => exact mem_superAssocFold htr ih hrest hr
            | inl hl => cases List.mem_append.mp hl with
              | inl hb =>
                match mem_substItemABinds hb with
                | Exists.intro rhs hr => rw [hr.2]; exact SuperAssocOf.superBind htr (hsub _ (List.Mem.head rest)) hr.1
              | inr hs => exact SuperAssocOf.superStep htr (hsub _ (List.Mem.head rest)) (ih sid (instArgs ta sargs) hs)
          | cons _ _ => exact mem_superAssocFold htr ih hrest h
        | succ _ => exact mem_superAssocFold htr ih hrest h

private theorem mem_superAssocEqs {P : Prog} {qtr : TraitId} {aid : AssocId} {u : Ty} :
    forall (fuel : Nat) (tr : TraitId) (ta : List GenericArg),
      List.Mem (.mk qtr aid u) (superAssocEqs P fuel tr ta) -> SuperAssocOf P tr ta qtr aid u
  | 0, _, _, h => nomatch h
  | fuel + 1, tr, ta, h => by
    dsimp only [superAssocEqs] at h
    cases hg : arrGet? P.traits tr with
    | none => rw [hg] at h; exact nomatch h
    | some td =>
      rw [hg] at h; have hsp := arrGet_spec hg
      cases List.mem_append.mp h with
      | inl hc => exact mem_clauseProjEqs hsp.1 (fun _ x => x) (by rw [hsp.2]; exact hc)
      | inr hs => exact mem_superAssocFold hsp.1 (mem_superAssocEqs fuel) (fun _ x => x) (by rw [hsp.2]; exact hs)

private theorem findImplAssoc_spec : forall {aid : AssocId} {xs : List ImplAssocBind} {iab : ImplAssocBind},
    findImplAssoc aid xs = some iab -> iab.assoc = aid /\ List.Mem iab xs
  | _, [], _, h => nomatch h
  | aid, ab :: rest, iab, h => by
    dsimp only [findImplAssoc] at h
    cases hb : Nat.beq ab.assoc aid with
    | true => rw [hb] at h; cases Option.some.inj h; exact And.intro (Nat.eq_of_beq_eq_true hb) (List.Mem.head rest)
    | false => rw [hb] at h; have hr := findImplAssoc_spec h; exact And.intro hr.1 (List.Mem.tail ab hr.2)

private theorem mem_substItemPreds {lts : List Lt} {tys : List Ty} :
    forall {ps : List Pred} {q : Pred}, List.Mem q (substItemPreds lts tys ps) ->
      exists p, List.Mem p ps /\ q = substItemPred lts tys p
  | [], _, h => nomatch h
  | p :: r, _, List.Mem.head _ => Exists.intro p (And.intro (List.Mem.head r) rfl)
  | p :: r, _, List.Mem.tail _ ht =>
    match mem_substItemPreds ht with
    | Exists.intro x hx => Exists.intro x (And.intro (List.Mem.tail p hx.1) hx.2)

private theorem mem_assocItemBoundsFold {lts : List Lt} {tys : List Ty} :
    forall {ads : List AssocDef} {ib : Pred},
      List.Mem ib (ads.foldr (fun ad acc =>
        if Nat.beq ad.arityLt 0 && Nat.beq ad.arityTy 0 then substItemPreds lts tys ad.itemBounds ++ acc else acc) []) ->
      exists ad ib0, List.Mem ad ads /\ ad.arityLt = 0 /\ ad.arityTy = 0 /\
        List.Mem ib0 ad.itemBounds /\ ib = substItemPred lts tys ib0
  | [], _, h => nomatch h
  | ad :: rest, ib, h => by
    dsimp only [List.foldr] at h
    cases hl : Nat.beq ad.arityLt 0 with
    | false =>
      rw [hl] at h
      match mem_assocItemBoundsFold h with
      | Exists.intro a ha => match ha with | Exists.intro i0 hi => exact Exists.intro a (Exists.intro i0 (And.intro (List.Mem.tail ad hi.1) hi.2))
    | true =>
      cases ht : Nat.beq ad.arityTy 0 with
      | false =>
        rw [hl, ht] at h
        match mem_assocItemBoundsFold h with
        | Exists.intro a ha => match ha with | Exists.intro i0 hi => exact Exists.intro a (Exists.intro i0 (And.intro (List.Mem.tail ad hi.1) hi.2))
      | true =>
        rw [hl, ht] at h
        cases List.mem_append.mp h with
        | inl hm =>
          match mem_substItemPreds hm with
          | Exists.intro i0 hi =>
            exact Exists.intro ad (Exists.intro i0 (And.intro (List.Mem.head rest)
              (And.intro (Nat.eq_of_beq_eq_true hl) (And.intro (Nat.eq_of_beq_eq_true ht) hi))))
        | inr hr =>
          match mem_assocItemBoundsFold hr with
          | Exists.intro a ha => match ha with | Exists.intro i0 hi => exact Exists.intro a (Exists.intro i0 (And.intro (List.Mem.tail ad hi.1) hi.2))

private theorem mem_assocItemBoundPreds {P : Prog} {s : Ty} {tr : TraitId} {sargs : List GenericArg} {ib : Pred}
    (h : List.Mem ib (assocItemBoundPreds P s tr sargs)) :
    exists ad ib0, tr < P.traits.size /\ List.Mem ad (P.traits.getD tr default).assocs /\
      ad.arityLt = 0 /\ ad.arityTy = 0 /\ List.Mem ib0 ad.itemBounds /\
      ib = substItemPred (splitArgs sargs).1 ((splitArgs sargs).2.1 ++ [s]) ib0 := by
  dsimp only [assocItemBoundPreds] at h
  cases hg : arrGet? P.traits tr with
  | none => rw [hg] at h; exact nomatch h
  | some td =>
    rw [hg] at h; have hsp := arrGet_spec hg
    match mem_assocItemBoundsFold h with
    | Exists.intro ad ha => match ha with
      | Exists.intro ib0 hi =>
        exact Exists.intro ad (Exists.intro ib0 (And.intro hsp.1 (And.intro (by rw [hsp.2]; exact hi.1) hi.2)))

mutual
  private theorem decomposeOutlivesTy_sound {P : Prog} {M : Poset} {rho : Val M} {l : Lt} :
      forall (t : Ty), semTyIdeal P M rho t (evalLt rho l) ->
        forall {p : Pred}, List.Mem p (decomposeOutlivesTy l t) -> satPredAux P M p rho
    | .ref _ _ inner, h, _, hp => by
      dsimp only [decomposeOutlivesTy] at hp
      cases hp with
      | head => exact h.1
      | tail _ ht => exact decomposeOutlivesTy_sound inner h.2 ht
    | .rawPtr _ inner, h, _, hp => decomposeOutlivesTy_sound inner h hp
    | .adt _ args, h, _, hp => decomposeOutlivesArgs_sound args h hp
    | .dynTrait _ _, h, _, hp => by
      dsimp only [decomposeOutlivesTy] at hp
      cases hp with | head => exact h | tail _ ht => exact nomatch ht
    | .prim _, h, _, hp | .tvar _, h, _, hp | .proj _ _ _ _ _, h, _, hp
    | .fnPtr _ _ _, h, _, hp | .opaqueRef _ _, h, _, hp | .closureRef _ _, h, _, hp => by
      dsimp only [decomposeOutlivesTy] at hp
      cases hp with | head => exact h | tail _ ht => exact nomatch ht
  private theorem decomposeOutlivesArgs_sound {P : Prog} {M : Poset} {rho : Val M} {l : Lt} :
      forall (args : List GenericArg), semArgsIdeal P M rho args (evalLt rho l) ->
        forall {p : Pred}, List.Mem p (decomposeOutlivesArgs l args) -> satPredAux P M p rho
    | [], _, _, hp => nomatch hp
    | .lt _ :: rest, h, _, hp => by
      dsimp only [decomposeOutlivesArgs] at hp
      cases hp with | head => exact h.1 | tail _ ht => exact decomposeOutlivesArgs_sound rest h.2 ht
    | .ty t :: rest, h, _, hp => by
      dsimp only [decomposeOutlivesArgs] at hp
      cases List.mem_append.mp hp with
      | inl ht => exact decomposeOutlivesTy_sound t h.1 ht
      | inr hr => exact decomposeOutlivesArgs_sound rest h.2 hr
    | .const _ :: rest, h, _, hp => decomposeOutlivesArgs_sound rest h.2 hp
end

private theorem outlivesPredEdges_sound {P : Prog} {M : Poset} {rho : Val M} :
    forall {ps : List Pred}, (forall p, List.Mem p ps -> satPredAux P M p rho) ->
      forall {u v : Nat}, List.Mem (u, v) (outlivesPredEdges ps) -> M.ge (evalLtNat rho u) (evalLtNat rho v)
  | [], _, _, _, h => nomatch h
  | .outlivesLt a b :: rest, hs, _, _, h => by
    have hr := fun q hq => hs q (List.Mem.tail _ hq)
    dsimp only [outlivesPredEdges] at h
    cases ha : ltToNat a with
    | none => rw [ha] at h; exact outlivesPredEdges_sound hr h
    | some ua => rw [ha] at h; cases hb : ltToNat b with
      | none => rw [hb] at h; exact outlivesPredEdges_sound hr h
      | some vb => rw [hb] at h; cases h with
        | head => rw [ltToNat_eval rho ha, ltToNat_eval rho hb]; exact hs _ (List.Mem.head rest)
        | tail _ ht => exact outlivesPredEdges_sound hr ht
  | .outlivesTy _ _ :: _, hs, _, _, h | .traitBound _ _ :: _, hs, _, _, h | .projEq _ _ _ _ _ _ :: _, hs, _, _, h
  | .wf _ :: _, hs, _, _, h | .sized _ :: _, hs, _, _, h | .forAll _ _ :: _, hs, _, _, h | .impossible :: _, hs, _, _, h =>
    outlivesPredEdges_sound (fun q hq => hs q (List.Mem.tail _ hq)) h

private theorem deltaLt_sound {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} :
    forall {D : Delta}, SatDelta P ts M rho D -> forall {u v : Nat}, List.Mem (u, v) (deltaLtEdges D) -> M.ge (evalLtNat rho u) (evalLtNat rho v)
  | [], _, _, _, h => nomatch h
  | .outlivesLt a b :: rest, hD, _, _, h => by
    have hr : SatDelta P ts M rho rest := fun q hq hne => hD q (List.Mem.tail _ hq) hne
    dsimp only [deltaLtEdges] at h
    cases ha : ltToNat a with
    | none => rw [ha] at h; exact deltaLt_sound hr h
    | some ua => rw [ha] at h; cases hb : ltToNat b with
      | none => rw [hb] at h; exact deltaLt_sound hr h
      | some vb => rw [hb] at h; cases h with
        | head => rw [ltToNat_eval rho ha, ltToNat_eval rho hb]; exact hD _ (List.Mem.head rest) (fun hc => Pred.noConfusion hc)
        | tail _ ht => exact deltaLt_sound hr ht
  | .outlivesTy t l :: rest, hD, _, _, h => by
    dsimp only [deltaLtEdges] at h
    cases List.mem_append.mp h with
    | inl hd => exact outlivesPredEdges_sound (fun _ hp => decomposeOutlivesTy_sound t (hD _ (List.Mem.head rest) (fun hc => Pred.noConfusion hc)) hp) hd
    | inr hr => exact deltaLt_sound (fun q hq hne => hD q (List.Mem.tail _ hq) hne) hr
  | .traitBound _ _ :: _, hD, _, _, h | .projEq _ _ _ _ _ _ :: _, hD, _, _, h
  | .wf _ :: _, hD, _, _, h | .sized _ :: _, hD, _, _, h | .forAll _ _ :: _, hD, _, _, h | .impossible :: _, hD, _, _, h =>
    deltaLt_sound (fun q hq hne => hD q (List.Mem.tail _ hq) hne) h

theorem ltGe_sound {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {G : Ctx} {D : Delta} {a b : Lt}
    (hGe : LtGe G D a b) (hCtx : SatCtx M G rho) (hD : SatDelta P ts M rho D) : M.ge (evalLt rho a) (evalLt rho b) := by
  dsimp only [LtGe] at hGe
  cases ha : ltToNat a with
  | none => rw [ha] at hGe; exact False.elim hGe
  | some ua => rw [ha] at hGe; cases hb : ltToNat b with
    | none => rw [hb] at hGe; exact False.elim hGe
    | some vb =>
      rw [hb] at hGe; rw [<- ltToNat_eval rho ha, <- ltToNat_eval rho hb]
      refine hGe.toPoset M (evalLtNat rho) rfl fun x y hxy => ?_
      cases List.mem_append.mp hxy with
      | inr hd => exact deltaLt_sound hD hd
      | inl h1 => cases List.mem_append.mp h1 with
        | inr hc => exact dropChain_sound hCtx.dropChain hc
        | inl h2 => cases List.mem_append.mp h2 with
          | inr hdl => cases List.mem_map.mp hdl with | intro d hd => have hp := Prod.mk.inj hd.2; rw [<- hp.1, <- hp.2]; exact hCtx.drop d hd.1
          | inl hll => cases List.mem_map.mp hll with | intro l hl => have hp := Prod.mk.inj hl.2; rw [<- hp.1, <- hp.2]; exact hCtx.loc l hl.1

/-! 6. Non-vacuity / No Ex Falso (Theorem 2, `TwoChain`) & No `'static` forgery (Theorem 3) -/

/-- Explicit `TwoChain` valuation separating `T_{t+1}` (`top`) from `T_t` (`false`). -/
def nonVacuityVal (t : TyVarId) : Val TwoChain where
  lt := fun _ => false; fnBody := false; bvars := []
  tyGens := fun k => match Nat.beq k (t + 1) with | true => [true] | false => [false]
  projAt_down := fun _ _ _ _ _ _ _ _ _ _ _ => trivial; closureAt_down := fun _ _ _ _ _ _ _ => trivial

private def SafeNonVacDelta (t : TyVarId) (D : Delta) : Prop :=
  forall p, List.Mem p D -> p = .impossible \/ p = Pred.forAll (.mk 1 []) (Pred.outlivesTy (.tvar (t + 1)) (.bvar 0)) \/ exists l, p = Pred.outlivesTy (.tvar (t + 1)) l

private theorem nonVac_dropChain (t : TyVarId) : forall ds, dropChainSat TwoChain (nonVacuityVal t) ds
  | [] | [_] => trivial | _ :: b :: r => And.intro trivial (nonVac_dropChain t (b :: r))

private theorem nonVac_satCtx (t : TyVarId) (G : Ctx) : SatCtx TwoChain G (nonVacuityVal t) :=
  { frame := fun k _ _ hr => (by
      dsimp only [nonVacuityVal] at hr
      cases hb : Nat.beq k (t + 1) <;> (rw [hb] at hr; cases hr with | head => trivial | tail _ ht => cases ht))
    loc := fun _ _ => trivial
    drop := fun _ _ => trivial
    dropChain := nonVac_dropChain t G.dropLts }

private theorem nonVac_satDelta (P : Prog) (ts : TraitSystem P) (t : TyVarId) (D : Delta) (hs : SafeNonVacDelta t D) :
    SatDelta P ts TwoChain (nonVacuityVal t) D := by
  intro p hp hne
  cases hs p hp with
  | inl himp => exact False.elim (hne himp)
  | inr hrest => cases hrest with
    | inl hfa => subst hfa; intro _ _ _ _ hr; dsimp only [nonVacuityVal, Val.withBvars] at hr; rw [Nat.beq_refl] at hr; cases hr with | head => trivial | tail _ ht => cases ht
    | inr hot => cases hot with | intro _ hl => subst hl; intro _ hr; dsimp only [nonVacuityVal] at hr; rw [Nat.beq_refl] at hr; cases hr with | head => trivial | tail _ ht => cases ht

theorem no_entails_impossible {P : Prog} {ts : TraitSystem P} {r : Nat} {G : Ctx} {D : Delta} {b : Bias} :
    Not (Entails P ts r G D b .impossible) := fun h => by cases r with | zero => exact h | succ _ => exact h

private theorem no_ex_falso_aux {P : Prog} {ts : TraitSystem P} {G : Ctx} {b : Bias} (t : TyVarId) :
    forall (r : Nat) (D : Delta), SafeNonVacDelta t D -> Not (Entails P ts r G D b (.outlivesTy (.tvar t) .static))
  | 0, _, _, h => h
  | r + 1, D, hsafe, h => by
    cases h with
    | inl hcore => cases hcore with
      | inl hass => cases hass with | intro _ hl0 => cases hsafe _ hl0.1 with
        | inl h1 => exact Pred.noConfusion h1
        | inr h2 => cases h2 with | inl h3 => exact Pred.noConfusion h3 | inr h4 => cases h4 with | intro _ hl => exact Nat.ne_of_lt (Nat.lt_succ_self t) (Ty.tvar.inj (Pred.outlivesTy.inj hl).1)
      | inr hcore2 => cases hcore2 with
        | inl hdec => cases hdec with | intro t0 h1 => cases h1 with | intro l0 h2 => cases hsafe _ h2.1 with
          | inl hc => exact Pred.noConfusion hc
          | inr h3 => cases h3 with
            | inl hc => exact Pred.noConfusion hc
            | inr h4 => cases h4 with | intro _ hl =>
              have ht0 := (Pred.outlivesTy.inj hl).1; subst ht0
              have hm := h2.2.1; dsimp only [decomposeOutlivesTy] at hm
              cases hm with | tail _ ht => exact nomatch ht
        | inr hframe => exact ltGe_sound (P := P) (ts := ts) hframe.2 (nonVac_satCtx t G) (nonVac_satDelta P ts t D hsafe)
    | inr hstep => cases hstep with
      | inl hfa => cases hfa with | intro _ h1 => cases h1 with | intro body h2 => cases h2 with | intro theta h3 => cases hsafe _ h3.1 with
        | inl hc => exact Pred.noConfusion hc
        | inr h4 => cases h4 with
          | inr hc => cases hc with | intro _ heq => exact Pred.noConfusion heq
          | inl heq =>
            have hb := (Pred.forAll.inj heq).2; subst hb
            exact no_ex_falso_aux t r _ (fun _ hp => by cases hp with | head => exact Or.inr (Or.inr (Exists.intro _ rfl)) | tail _ ht => exact hsafe _ ht) h3.2.2.2
      | inr hst2 => cases hst2 with
        | inl htb => cases htb with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3 with | intro _ h4 => cases h4 with | intro _ h5 => cases h5 with | intro _ h6 =>
          cases hsafe _ h6.1 with | inl hc => exact Pred.noConfusion hc | inr h7 => cases h7 with | inl hc => exact Pred.noConfusion hc | inr hc => cases hc with | intro _ heq => exact Pred.noConfusion heq
        | inr hst3 => cases hst3 with
          | inl hsup => cases hsup with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3 with | intro _ h4 => cases h4 with | intro _ h5 => cases h5 with | intro _ h6 =>
            cases hsafe _ h6.1 with | inl hc => exact Pred.noConfusion hc | inr h7 => cases h7 with | inl hc => exact Pred.noConfusion hc | inr hc => cases hc with | intro _ heq => exact Pred.noConfusion heq
          | inr hib => cases hib with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3 with | intro _ h4 => cases h4 with | intro _ h5 =>
            cases hsafe _ h5.1 with | inl hc => exact Pred.noConfusion hc | inr h7 => cases h7 with | inl hc => exact Pred.noConfusion hc | inr hc => cases hc with | intro _ heq => exact Pred.noConfusion heq

/-- Headline Theorem 2 (#165176): a universal lifetime bound on `T_{t+1}` never
    forges `T_t : 'static` (no vacuous instantiation at `'empty`). -/
theorem no_ex_falso {P : Prog} {ts : TraitSystem P} {r : Nat} {G : Ctx} {b : Bias} (t : TyVarId) :
    Not (Entails P ts r G [Pred.forAll (.mk 1 []) (Pred.outlivesTy (.tvar (t + 1)) (.bvar 0))] b (Pred.outlivesTy (.tvar t) .static)) :=
  no_ex_falso_aux t r _ fun _ hp => by cases hp with | head => exact Or.inr (Or.inl rfl) | tail _ ht => cases ht

/-- Companion: `[.impossible]` in `Delta` never grants ex falso for `T_t : 'static`. -/
theorem no_ex_falso_impossible {P : Prog} {ts : TraitSystem P} {r : Nat} {G : Ctx} {b : Bias} (t : TyVarId) :
    Not (Entails P ts r G [.impossible] b (Pred.outlivesTy (.tvar t) .static)) :=
  no_ex_falso_aux t r _ fun _ hp => by cases hp with | head => exact Or.inl rfl | tail _ ht => cases ht

/-- Headline Theorem 3: no `'static` forgery in any bottom-free poset. -/
theorem no_static_forgery {P : Prog} {ts : TraitSystem P} {r : Nat} {G : Ctx} {D : Delta} {a : LtId} {t : Ty}
    (hSub : SubTy P ts r G D .pos (.ref (.fvar a) .imm t) (.ref .static .imm t)) :
    forall (M : Poset) (rho : Val M), SatCtx M G rho -> SatDelta P ts M rho D -> rho.lt a = M.top := by
  intro M rho hCtx hD; cases r with | zero => exact False.elim hSub | succ _ => exact M.ge_top_eq (ltGe_sound hSub.2.1 hCtx hD)

/-! 7. Scope-closure of `Norm`/`projEq` and Headline Theorem 1 (`entails_sound`) -/

private theorem rules_closed {P : Prog} {ts : TraitSystem P} (hPC : ProgClosed P ts) :
    forall (r : Nat) (G : Ctx) (D : Delta), CtxFresh G -> listAll (fun p => predClosed G.nextFresh p 0) D ->
      (forall t1 t2, Norm P ts r G D t1 t2 -> tyClosed G.nextFresh t1 0 -> tyClosed G.nextFresh t2 0) /\
      (forall b s tr ta a ga rhs, Entails P ts r G D b (.projEq s tr ta a ga rhs) ->
        tyClosed G.nextFresh s 0 -> argsClosed G.nextFresh ta 0 -> argsClosed G.nextFresh ga 0 -> tyClosed G.nextFresh rhs 0)
  | 0, _, _, _, _ => And.intro (fun _ _ h => False.elim h) (fun _ _ _ _ _ _ _ h => False.elim h)
  | r + 1, G, D, hF, hD => by
    have ih := rules_closed hPC r G D hF hD
    refine And.intro ?_ ?_
    . intro t1 t2 hn ht1; cases hn with
      | inl htr => cases htr with | intro u hu => exact ih.1 u t2 hu.2 (ih.1 t1 u hu.1 ht1)
      | inr hm => cases t1 with
        | proj s tr ta a ga => cases hm with
          | inl hh => cases hh with | intro s' hs' => exact ih.1 _ t2 hs'.2.2 (And.intro (ih.1 s s' hs'.1 ht1.1) ht1.2)
          | inr hm2 => cases hm2 with
            | inl hi =>
              cases hi.2 with | intro _ h1 => cases h1 with | intro imIdx h2 => cases h2 with | intro _ h3 => cases h3 with | intro imLts h4 => cases h4 with | intro imTys h5 => cases h5 with | intro iab h6 => cases h6 with | intro _ hid =>
              have hsp := arrGet_spec hid.2.2.1; have him := hid.2.2.2.1; have hfi := findImplAssoc_spec hid.2.2.2.2.1
              rw [<- hid.2.2.2.2.2]
              exact hPC.impl_assoc_rhs G.nextFresh s ta ga imIdx imLts imTys iab hsp.1 ht1.1 ht1.2.1 ht1.2.2
                (by rw [hsp.2]; exact him.2.2.1) (by rw [hsp.2]; exact him.2.2.2.1)
                (fun l hl => ltCl_of_wf hF (him.2.2.2.2.1 l hl))
                (by rw [hsp.2]; exact him.2.2.2.2.2.1) (by rw [hsp.2]; exact him.2.2.2.2.2.2.1)
                (by rw [hsp.2]; exact hfi.2)
            | inr hm3 => cases hm3 with
              | inl hdyn =>
                cases s with
                | dynTrait ptr _ =>
                  cases ptr with | mk bd tr1 ta1 ab1 => cases bd with | mk ar gs => cases ar with
                  | zero => cases gs with
                    | nil =>
                      cases hdyn.2.2.1; cases hdyn.2.2.2.1
                      cases List.mem_append.mp hdyn.2.2.2.2 with
                      | inl hab => exact mem_abinds_cl ht1.1.2.2.2 hab
                      | inr hsa => exact hPC.super_assoc_closed G.nextFresh tr ta tr a t2 ht1.1.2.2.1 (mem_superAssocEqs P.traits.size tr ta hsa)
                    | cons _ _ => exact False.elim hdyn.2.2
                  | succ _ => exact False.elim hdyn.2.2
                | prim _ | ref _ _ _ | rawPtr _ _ | adt _ _ | tvar _ | proj _ _ _ _ _ | fnPtr _ _ _ | opaqueRef _ _ | closureRef _ _ => exact False.elim hdyn.2.2
              | inr hp => exact ih.2 .soundness s tr ta a ga t2 hp.2 ht1.1 ht1.2.1 ht1.2.2
        | prim _ | ref _ _ _ | rawPtr _ _ | adt _ _ | tvar _ | dynTrait _ _ | fnPtr _ _ _ | opaqueRef _ _ | closureRef _ _ => exact False.elim hm
    . intro b s tr ta a ga rhs he hs hta hga; cases he with
      | inl hcore => cases hcore with
        | inl hd => exact (hD _ hd).2.2.2
        | inr h2 => cases h2 with
          | inl hab => cases hab.2 with | intro _ h => exact mem_abinds_cl (hD _ h.1).2.2.2 h.2
          | inr hn => exact ih.1 _ rhs hn (And.intro hs (And.intro hta hga))
      | inr hstep => cases hstep with
        | inl hfa =>
          cases hfa with | intro bd h1 => cases h1 with | intro body h2 => cases h2 with | intro theta h3 => cases bd with | mk ar gs =>
          have hth : forall j, j < theta.length -> ltClosed G.nextFresh 0 (listGet theta j .static) := fun j hj => ltCl_of_wf hF (h3.2.1.2.1 _ (listGet_mem theta j .static hj))
          have hbc := openPred_cl hth body 0 (castP (by rw [h3.2.1.1]; rfl) (hD _ h3.1).2)
          exact (rules_closed hPC r G _ hF (fun p hp => by cases hp with | head => exact hbc | tail _ ht => exact hD p ht)).2 b s tr ta a ga rhs h3.2.2.2 hs hta hga
        | inr hst2 => cases hst2 with
          | inl htb =>
            cases htb with | intro s' h1 => cases h1 with | intro bd h2 => cases h2 with | intro tr' h3 => cases h3 with | intro ta' h4 => cases h4 with | intro ab' h5 => cases h5 with | intro theta h6 => cases bd with | mk ar gs =>
            have hcl := hD _ h6.1
            have hth : forall j, j < theta.length -> ltClosed G.nextFresh 0 (listGet theta j .static) := fun j hj => ltCl_of_wf hF (h6.2.2.1.2.1 _ (listGet_mem theta j .static hj))
            have htc : predClosed G.nextFresh (.traitBound s' (.mk .empty tr' (openLtArgs theta ta') (openLtABinds theta ab'))) 0 :=
              And.intro hcl.1 (And.intro trivial (And.intro (openArgs_cl hth ta' 0 (castP (by rw [h6.2.2.1.1]; rfl) hcl.2.2.1)) (openABinds_cl hth ab' 0 (castP (by rw [h6.2.2.1.1]; rfl) hcl.2.2.2))))
            exact (rules_closed hPC r G _ hF (fun p hp => by cases hp with | head => exact htc | tail _ ht => exact hD p ht)).2 b s tr ta a ga rhs h6.2.2.2.2 hs hta hga
          | inr hst3 => cases hst3 with
            | inl hsup =>
              cases hsup with | intro s' h1 => cases h1 with | intro str h2 => cases h2 with | intro sargs h3 => cases h3 with | intro _ h4 => cases h4 with | intro _ h5 => cases h5 with | intro sup h6 =>
              have hcl := hD _ h6.1; have hsp := arrGet_spec h6.2.1
              have hsc := hPC.trait_supers G.nextFresh s' str sargs sup hsp.1 hcl.1 hcl.2.2.1 (by rw [hsp.2]; exact h6.2.2.1)
              exact (rules_closed hPC r G _ hF (fun p hp => by cases hp with | head => exact hsc | tail _ ht => exact hD p ht)).2 b s tr ta a ga rhs h6.2.2.2 hs hta hga
            | inr hib =>
              cases hib with | intro s' h1 => cases h1 with | intro str h2 => cases h2 with | intro sargs h3 => cases h3 with | intro _ h4 => cases h4 with | intro ib h5 =>
              have hcl := hD _ h5.1
              have hm := mem_assocItemBoundPreds h5.2.1
              cases hm with | intro ad ha => cases ha with | intro ib0 hi =>
              have hibc : predClosed G.nextFresh ib 0 := by
                rw [hi.2.2.2.2.2]
                exact hPC.assoc_item_bounds G.nextFresh s' str sargs ad ib0 hi.1 hcl.1 hcl.2.2.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1
              exact (rules_closed hPC r G _ hF (fun p hp => by cases hp with | head => exact hibc | tail _ ht => exact hD p ht)).2 b s tr ta a ga rhs h5.2.2 hs hta hga

private abbrev SoundAt (P : Prog) (ts : TraitSystem P) (M : Poset) (r : Nat) : Prop :=
  forall (G : Ctx) (D : Delta) (rho : Val M),
    CtxFresh G -> listAll (fun p => predClosed G.nextFresh p 0) D -> SatCtx M G rho -> SatProg P ts M rho -> SatDelta P ts M rho D ->
    (forall t, HasWf P ts r G D t -> tyClosed G.nextFresh t 0 -> SatWf P ts M rho t) /\
    (forall b q, Entails P ts r G D b q -> predClosed G.nextFresh q 0 -> SatPred P ts M rho q) /\
    (forall t1 t2, Norm P ts r G D t1 t2 -> tyClosed G.nextFresh t1 0 -> forall c, semTyIdeal P M rho t1 c <-> semTyIdeal P M rho t2 c)

private theorem hasWf_step_sound {P : Prog} {ts : TraitSystem P} {M : Poset} {r : Nat}
    (hPC : ProgClosed P ts) (ihAll : SoundAt P ts M r) {G : Ctx} {D : Delta} {rho : Val M}
    (hF : CtxFresh G) (hDcl : listAll (fun p => predClosed G.nextFresh p 0) D) (hCtx : SatCtx M G rho) (hProg : SatProg P ts M rho) (hD : SatDelta P ts M rho D)
    {t : Ty} (hw : HasWf P ts (r + 1) G D t) (ht : tyClosed G.nextFresh t 0) : SatWf P ts M rho t := by
  have ih := ihAll G D rho hF hDcl hCtx hProg hD
  cases t with
  | prim _ | tvar _ => trivial
  | ref l _ u => exact And.intro (ih.1 u hw.2.1 ht.2) (ih.2.1 .soundness (.outlivesTy u l) hw.2.2 (And.intro ht.2 ht.1))
  | rawPtr _ u => exact ih.1 u hw ht
  | adt id args =>
    cases hw with | intro _ ha =>
    have hsp := arrGet_spec ha.1
    refine And.intro hsp.1 (And.intro (satWfArgs_of_all ih.1 ht ha.2.1.2) (hProg.adt_clauses_sound rho.lt rho.bvars id args hsp.1 fun q hq => ?_))
    rw [hsp.2] at hq
    exact ih.2.1 .soundness _ (ha.2.2.1 q hq) (hPC.adt_clauses G.nextFresh id args q hsp.1 ht (by rw [hsp.2]; exact hq))
  | proj s tr ta aid ga =>
    cases hw with | intro _ h1 => cases h1 with | intro _ h2 =>
    have hsp := arrGet_spec h2.1
    have htb := ih.2.1 .soundness (.traitBound s (.mk .empty tr ta [])) h2.2.2.2.2.2.1 (And.intro ht.1 (And.intro trivial (And.intro ht.2.1 trivial)))
    exact And.intro hsp.1 (And.intro (by rw [hsp.2]; exact listGetOpt_lt h2.2.1)
      (And.intro (ih.1 s h2.2.2.2.2.1 ht.1) (And.intro (satWfArgs_of_all ih.1 ht.2.1 h2.2.2.1.2) (And.intro (satWfArgs_of_all ih.1 ht.2.2 h2.2.2.2.1.2) (htb [] rfl trivial).1))))
  | dynTrait ptr _ =>
    cases ptr with | mk bd tr ta abs => cases bd with | mk ar gs =>
    cases hw.2 with | intro _ h1 =>
    refine And.intro (arrGet_spec h1.1).1 fun vs hvs hgs => ?_
    have hop := openEnv_sat hF hDcl (castP (Nat.zero_add ar) ht.2.1) hCtx hProg hD hvs hgs; subst hvs
    have hlen := len_fvars_range G.nextFresh vs.length; have hfrCl := fresh_ltCl G.nextFresh vs.length; have hfrNb := fresh_noBvar G.nextFresh vs.length
    have ih' := ihAll _ _ _ hop.1 hop.2.1 hop.2.2.1 hop.2.2.2.1 hop.2.2.2.2
    have htaSat := satWfArgs_of_all ih'.1 (openArgs_cl hfrCl ta 0 (argsCl_mono (Nat.le_add_right _ _) ta (by rw [hlen]; exact Nat.le_refl _) ht.2.2.1)) h1.2.2.1
    have habSat := open_abinds_wf (fun t => HasWf P ts r (openEnv G D (.mk vs.length gs)).1 (openEnv G D (.mk vs.length gs)).2.1 t) ih'.1 hfrCl abs (fun ab hab => match ab with | .mk _ _ _ => (h1.2.2.2 _ hab).2.1) (abindsCl_mono (Nat.le_add_right _ _) abs (by rw [Nat.zero_add, hlen]; exact Nat.le_refl _) ht.2.2.2)
    exact And.intro ((satWfArgs_open (rho := rho) hProg.ext hfrNb _ _ _ _ (agree_fresh rho G.nextFresh vs) ta (castP (by rw [hlen]) ht.2.2.1)).mp htaSat)
                    ((satWfABinds_open (rho := rho) hProg.ext hfrNb _ _ _ _ (agree_fresh rho G.nextFresh vs) abs (castP (by rw [hlen]) ht.2.2.2)).mp habSat)
  | fnPtr bd ps ret =>
    cases bd; next ar gs =>
    intro vs hvs hgs
    have hop := openEnv_sat hF hDcl (castP (Nat.zero_add ar) ht.1) hCtx hProg hD hvs hgs; subst hvs
    have hlen := len_fvars_range G.nextFresh vs.length; have hfrCl := fresh_ltCl G.nextFresh vs.length; have hfrNb := fresh_noBvar G.nextFresh vs.length
    have ih' := ihAll _ _ _ hop.1 hop.2.1 hop.2.2.1 hop.2.2.2.1 hop.2.2.2.2
    have hpsCl := openTys_cl hfrCl ps 0 (tysCl_mono (Nat.le_add_right _ _) ps (by rw [hlen]; exact Nat.le_refl _) ht.2.1)
    have hpsSat := satWfTys_of_all fun u hu => ih'.1 u (hw.1 u hu) (mem_tys_cl hpsCl hu)
    have hrSat := ih'.1 _ hw.2 (openTy_cl hfrCl ret 0 (tyCl_mono (Nat.le_add_right _ _) ret (by rw [hlen]; exact Nat.le_refl _) ht.2.2))
    exact And.intro ((satWfTys_open (rho := rho) hProg.ext hfrNb _ _ _ _ (agree_fresh rho G.nextFresh vs) ps (castP (by rw [hlen]) ht.2.1)).mp hpsSat)
                    ((satWfTy_open (rho := rho) hProg.ext hfrNb _ _ _ _ (agree_fresh rho G.nextFresh vs) ret (castP (by rw [hlen]) ht.2.2)).mp hrSat)
  | opaqueRef _ args | closureRef _ args =>
    cases hw with | intro _ ho => exact And.intro (arrGet_spec ho.1).1 (satWfArgs_of_all ih.1 ht ho.2.1.2)

private theorem entails_step_elim {P : Prog} {ts : TraitSystem P} {M : Poset} {r : Nat}
    (hPC : ProgClosed P ts) (ihAll : SoundAt P ts M r) {G : Ctx} {D : Delta} {rho : Val M} {b : Bias} {q : Pred}
    (hF : CtxFresh G) (hDcl : listAll (fun p => predClosed G.nextFresh p 0) D) (hCtx : SatCtx M G rho) (hProg : SatProg P ts M rho) (hD : SatDelta P ts M rho D)
    (hq : predClosed G.nextFresh q 0)
    (hstep : (exists bd body theta, List.Mem (.forAll bd body) D /\ instGuardOk (rulesAt P ts true r) G D b bd theta /\ listAll (fun g => Entails P ts r G D b g) (extractRefWfPred (openLtPred theta body)) /\ Entails P ts r G (openLtPred theta body :: D) b q) \/
             (exists s bd tr targs abinds theta, List.Mem (.traitBound s (.mk bd tr targs abinds)) D /\ (0 < bd.arity \/ Not (bd.guards = [])) /\ instGuardOk (rulesAt P ts true r) G D b bd theta /\ let inst := Pred.traitBound s (.mk .empty tr (openLtArgs theta targs) (openLtABinds theta abinds)); listAll (fun g => Entails P ts r G D b g) (extractRefWfPred inst) /\ Entails P ts r G (inst :: D) b q) \/
             (exists s str sargs sab td sup, List.Mem (.traitBound s (.mk .empty str sargs sab)) D /\ arrGet? P.traits str = some td /\ List.Mem sup td.supers /\ Entails P ts r G (.traitBound s (substItemPTR (argsLts sargs) (traitSubstTys s sargs) sup) :: D) b q) \/
             (exists s str sargs sab ib, List.Mem (.traitBound s (.mk .empty str sargs sab)) D /\ List.Mem ib (assocItemBoundPreds P s str sargs) /\ Entails P ts r G (ib :: D) b q)) :
    SatPred P ts M rho q := by
  have ih := ihAll G D rho hF hDcl hCtx hProg hD
  cases hstep with
  | inl hfa =>
    cases hfa with | intro bd h1 => cases h1 with | intro body h2 => cases h2 with | intro theta h3 => cases bd with | mk ar gs =>
    have hcl := hDcl _ h3.1
    have hth : forall j, j < theta.length -> ltClosed G.nextFresh 0 (listGet theta j .static) := fun j hj => ltCl_of_wf hF (h3.2.1.2.1 _ (listGet_mem theta j .static hj))
    have hnb : forall j, j < theta.length -> ltNoBvar (listGet theta j .static) := fun j hj => ltNoBvar_of_cl (hth j hj)
    have hlen : theta.length = ar := h3.2.1.1
    have hgsSat := instGuards_sat (fun p => Entails P ts r G D b p) (ih.2.1 b) hth gs h3.2.1.2.2 (castP (by rw [Nat.zero_add, hlen]) hcl.1)
    have hgsB := (satPreds_open (rho := rho) hProg.ext hnb _ _ _ _ (agree_inst rho G.nextFresh theta) gs (castP (by rw [hlen]) hcl.1)).mp hgsSat
    have hbodySat := (satPred_open (rho := rho) hProg.ext hnb _ _ _ _ (agree_inst rho G.nextFresh theta) body (castP (by rw [hlen]) hcl.2)).mpr
      ((hD _ h3.1 (fun hc => Pred.noConfusion hc)) (theta.map (evalLt rho)) (by rw [List.length_map]; exact hlen) hgsB)
    exact (ihAll G _ rho hF (fun p hp => by cases hp with | head => exact openPred_cl hth body 0 (castP (by rw [hlen]) hcl.2) | tail _ ht => exact hDcl p ht) hCtx hProg
      (fun p hp hne => by cases hp with | head => exact hbodySat | tail _ ht => exact hD p ht hne)).2.1 b q h3.2.2.2 hq
  | inr hst2 => cases hst2 with
    | inl htb =>
      cases htb with | intro s' h1 => cases h1 with | intro bd h2 => cases h2 with | intro tr' h3 => cases h3 with | intro ta' h4 => cases h4 with | intro ab' h5 => cases h5 with | intro theta h6 => cases bd with | mk ar gs =>
      have hcl := hDcl _ h6.1
      have hth : forall j, j < theta.length -> ltClosed G.nextFresh 0 (listGet theta j .static) := fun j hj => ltCl_of_wf hF (h6.2.2.1.2.1 _ (listGet_mem theta j .static hj))
      have hnb : forall j, j < theta.length -> ltNoBvar (listGet theta j .static) := fun j hj => ltNoBvar_of_cl (hth j hj)
      have hlen : theta.length = ar := h6.2.2.1.1
      have hgsSat := instGuards_sat (fun p => Entails P ts r G D b p) (ih.2.1 b) hth gs h6.2.2.1.2.2 (castP (by rw [Nat.zero_add, hlen]) hcl.2.1)
      have hgsB := (satPreds_open (rho := rho) hProg.ext hnb _ _ _ _ (agree_inst rho G.nextFresh theta) gs (castP (by rw [hlen]) hcl.2.1)).mp hgsSat
      have htbB := (hD _ h6.1 (fun hc => Pred.noConfusion hc)) (theta.map (evalLt rho)) (by rw [List.length_map]; exact hlen) hgsB
      have hsId : openLtAtTy 0 ([] : List Lt) s' = s' := openTy_id s' 0 hcl.1
      have htsSat : rho.traitSat s' tr' (openLtArgs theta ta') := by
        have h := (hProg.ext G.nextFresh 0 0 [] theta rho.lt rho.lt rho.bvars rho.bvars rho.bvars _ noBvar_nil hnb (agree_inst rho G.nextFresh []) (agree_inst rho G.nextFresh theta)).2.1 s' tr' ta' hcl.1 (castP (by rw [hlen]) hcl.2.2.1)
        rw [hsId] at h; exact h.mpr htbB.1
      have habSat : satABindsEq P M s' tr' (openLtArgs theta ta') (openLtABinds theta ab') (evalLt rho) rho := by
        have h := satABindsEq_open (P := P) (rho := rho) (kS := 0) (kA := 0) (usS := []) (usA := theta) hProg.ext noBvar_nil hnb rho.lt rho.lt rho.bvars rho.bvars rho.bvars _ (agree_inst rho G.nextFresh []) (agree_inst rho G.nextFresh theta) s' tr' ta' hcl.1 (castP (by rw [hlen]) hcl.2.2.1) ab' (castP (by rw [hlen]) hcl.2.2.2)
        rw [hsId] at h; exact h.mpr htbB.2
      have htc : predClosed G.nextFresh (.traitBound s' (.mk .empty tr' (openLtArgs theta ta') (openLtABinds theta ab'))) 0 :=
        And.intro hcl.1 (And.intro trivial (And.intro (openArgs_cl hth ta' 0 (castP (by rw [hlen]) hcl.2.2.1)) (openABinds_cl hth ab' 0 (castP (by rw [hlen]) hcl.2.2.2))))
      exact (ihAll G _ rho hF (fun p hp => by cases hp with | head => exact htc | tail _ ht => exact hDcl p ht) hCtx hProg
        (fun p hp hne => by
          cases hp with
          | head => intro vs hvs _; cases vs with | nil => exact And.intro htsSat habSat | cons _ _ => cases hvs
          | tail _ ht => exact hD p ht hne)).2.1 b q h6.2.2.2.2 hq
    | inr hst3 => cases hst3 with
      | inl hsup =>
        cases hsup with | intro s' h1 => cases h1 with | intro str h2 => cases h2 with | intro sargs h3 => cases h3 with | intro _ h4 => cases h4 with | intro _ h5 => cases h5 with | intro sup h6 =>
        have hsp := arrGet_spec h6.2.1; have hsCl := hDcl _ h6.1
        have hsupCl := hPC.trait_supers G.nextFresh s' str sargs sup hsp.1 hsCl.1 hsCl.2.2.1 (by rw [hsp.2]; exact h6.2.2.1)
        have hsupSat := hProg.super_sound rho.lt rho.bvars s' str sargs sup hsp.1 (by rw [hsp.2]; exact h6.2.2.1) ((hD _ h6.1 (fun x => Pred.noConfusion x)) [] rfl trivial).1
        exact (ihAll G _ rho hF (fun p hp => by cases hp with | head => exact hsupCl | tail _ ht => exact hDcl p ht) hCtx hProg
          (fun p hp hne => by cases hp with | head => exact hsupSat | tail _ ht => exact hD p ht hne)).2.1 b q h6.2.2.2 hq
      | inr hib =>
        cases hib with | intro s' h1 => cases h1 with | intro str h2 => cases h2 with | intro sargs h3 => cases h3 with | intro _ h4 => cases h4 with | intro ib h5 =>
        have hsCl := hDcl _ h5.1
        cases mem_assocItemBoundPreds h5.2.1 with | intro ad ha => cases ha with | intro ib0 hi =>
        have hibCl : predClosed G.nextFresh ib 0 := by
          rw [hi.2.2.2.2.2]
          exact hPC.assoc_item_bounds G.nextFresh s' str sargs ad ib0 hi.1 hsCl.1 hsCl.2.2.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1
        have hibSat : SatPred P ts M rho ib := by
          rw [hi.2.2.2.2.2]
          exact hProg.assoc_item_bounds_sound rho.lt rho.bvars s' str sargs ad ib0 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 ((hD _ h5.1 (fun x => Pred.noConfusion x)) [] rfl trivial).1
        exact (ihAll G _ rho hF (fun p hp => by cases hp with | head => exact hibCl | tail _ ht => exact hDcl p ht) hCtx hProg
          (fun p hp hne => by cases hp with | head => exact hibSat | tail _ ht => exact hD p ht hne)).2.1 b q h5.2.2 hq

private theorem outlivesTy_step_sound {P : Prog} {ts : TraitSystem P} {M : Poset} {r : Nat}
    (hPC : ProgClosed P ts) (ihAll : SoundAt P ts M r) {G : Ctx} {D : Delta} {rho : Val M} {b : Bias}
    (hF : CtxFresh G) (hDcl : listAll (fun p => predClosed G.nextFresh p 0) D) (hCtx : SatCtx M G rho) (hProg : SatProg P ts M rho) (hD : SatDelta P ts M rho D)
    {t : Ty} {l : Lt} (hc : outlivesTyStep P (rulesAt P ts true r) G D b t l) (ht : tyClosed G.nextFresh t 0) (hl : ltClosed G.nextFresh 0 l) :
    semTyIdeal P M rho t (evalLt rho l) := by
  have ih := ihAll G D rho hF hDcl hCtx hProg hD
  have hclAll := rules_closed hPC r G D hF hDcl
  cases hc with
    | inl hass => cases hass with | intro _ hl0 => exact semTyIdeal_down (hD _ hl0.1 (fun x => Pred.noConfusion x)) (ltGe_sound hl0.2 hCtx hD)
    | inr hc2 => cases hc2 with
      | inl hdec => cases hdec with | intro t0 h1 => cases h1 with | intro l0 h2 =>
        exact semTyIdeal_down (decomposeOutlivesTy_sound t0 (hD _ h2.1 (fun x => Pred.noConfusion x)) h2.2.1) (ltGe_sound h2.2.2 hCtx hD)
      | inr hty => cases t with
      | prim _ => trivial
      | ref _ _ u => exact And.intro (ltGe_sound hty.1 hCtx hD) (ih.2.1 b _ hty.2 (And.intro ht.2 hl))
      | rawPtr _ u => exact ih.2.1 b _ hty (And.intro ht hl)
      | adt _ args => exact semArgsIdeal_of_split args (fun r0 hr0 => ltGe_sound (hty.1 r0 hr0) hCtx hD) (fun u hu => ih.2.1 b _ (hty.2 u hu) (And.intro (mem_argsTys_cl ht hu) hl))
      | tvar k => exact M.inIdeal_downward (hCtx.frame k hty.1) (ltGe_sound hty.2 hCtx hD)
      | proj s tr ta a ga => cases hty with
        | inl hc =>
          exact hProg.proj_components rho.lt rho.bvars s tr ta a ga _ (ih.2.1 b _ hc.1 (And.intro ht.1 hl))
            (semArgsIdeal_of_split ta (fun r0 hr0 => ltGe_sound (hc.2.1 r0 (List.mem_append_left _ hr0)) hCtx hD) (fun u hu => ih.2.1 b _ (hc.2.2 u (List.mem_append_left _ hu)) (And.intro (mem_argsTys_cl ht.2.1 hu) hl)))
            (semArgsIdeal_of_split ga (fun r0 hr0 => ltGe_sound (hc.2.1 r0 (List.mem_append_right _ hr0)) hCtx hD) (fun u hu => ih.2.1 b _ (hc.2.2 u (List.mem_append_right _ hu)) (And.intro (mem_argsTys_cl ht.2.2 hu) hl)))
        | inr hn => cases hn with | intro u hu => exact (ih.2.2 _ u hu.1 ht _).mpr (ih.2.1 b _ hu.2 (And.intro (hclAll.1 _ u hu.1 ht) hl))
      | dynTrait _ _ => exact ltGe_sound hty hCtx hD
      | fnPtr bd ps ret => cases bd with | mk ar _ =>
        have hlen := len_ltRep ar Lt.static
        have hcl : forall j, j < (ltReplicate ar Lt.static).length -> ltClosed G.nextFresh 0 (listGet (ltReplicate ar Lt.static) j .static) :=
          fun j hj => by rw [listGet_ltRep ar Lt.static j .static (castP hlen hj)]; trivial
        have hnb : forall j, j < (ltReplicate ar Lt.static).length -> ltNoBvar (listGet (ltReplicate ar Lt.static) j .static) := fun j hj => ltNoBvar_of_cl (hcl j hj)
        have hag : LtOpenAgree G.nextFresh 0 (ltReplicate ar Lt.static) (evalLt { rho with lt := rho.lt, bvars := rho.bvars }) (evalLt { rho with lt := rho.lt, bvars := repTop M ar ++ rho.bvars }) := by
          refine And.intro rfl (And.intro rfl (And.intro (fun _ _ => rfl) (And.intro (fun _ x => False.elim (Nat.not_lt_zero _ x)) ?_)))
          intro j hj; dsimp only [evalLt]; have hja : j < ar := castP hlen hj
          rw [Nat.zero_add, listGet_ltRep ar Lt.static j .static hja, listGet_app_l _ _ j M.top (by rw [len_repTop]; exact hja), listGet_repTop M ar j M.top hja]
        refine And.intro (semTysIdeal_of_all fun u hu => ?_) ((semTy_open (rho := rho) hProg.ext hnb _ _ _ _ hag _ ret (castP (by rw [hlen]) ht.2.2)).mp (ih.2.1 b _ (hty ret (List.Mem.head ps)) (And.intro (openTy_cl hcl ret 0 (castP (by rw [hlen]) ht.2.2)) hl)))
        have huCl := mem_tys_cl ht.2.1 hu
        exact (semTy_open (rho := rho) hProg.ext hnb _ _ _ _ hag _ u (castP (by rw [hlen]) huCl)).mp (ih.2.1 b _ (hty u (List.Mem.tail ret hu)) (And.intro (openTy_cl hcl u 0 (castP (by rw [hlen]) huCl)) hl))
      | opaqueRef oid args =>
        cases hty with | intro _ ho =>
        have hsp := arrGet_spec ho.1
        cases ho.2 with
        | inl hcap =>
          dsimp only [semTyIdeal, semTyIdealAux]; rw [Nat.blt_eq.mpr hsp.1, hsp.2]
          refine semCapArgs_of_select args 0 0 (fun _ _ hi hg => ?_) (fun _ _ hi hg => ?_)
          . rw [Nat.zero_add] at hi; exact ltGe_sound (hcap.1 _ (mem_selectByIdx hg hi)) hCtx hD
          . rw [Nat.zero_add] at hi; exact ih.2.1 b _ (hcap.2 _ (mem_selectByIdx hg hi)) (And.intro (mem_argsTys_cl ht (listGetOpt_mem hg)) hl)
        | inr hol => cases hol with | intro lo hlo => exact semTyIdeal_down (hProg.opaque_outlives rho.lt rho.bvars oid args lo hsp.1 (by rw [hsp.2]; exact hlo.1)) (ltGe_sound hlo.2 hCtx hD)
      | closureRef cid args =>
        cases hty with | intro _ hk =>
        have hsp := arrGet_spec hk.1
        refine hProg.closure_ideal rho.lt rho.bvars cid args _ hsp.1 fun u hu => ?_
        rw [hsp.2] at hu; exact ih.2.1 b _ (hk.2 u hu) (And.intro (hPC.closure_parts G.nextFresh cid args u hsp.1 ht (by rw [hsp.2]; exact hu)) hl)

private theorem traitBound_open_sound {P : Prog} {ts : TraitSystem P} {M : Poset} {r : Nat}
    (ihAll : SoundAt P ts M r) {G : Ctx} {D : Delta} {rho : Val M} {b : Bias}
    {s : Ty} {ar : Nat} {gs : List Pred} {tr : TraitId} {ta : List GenericArg} {abs : List AssocBinding}
    (hF : CtxFresh G) (hDcl : listAll (fun p => predClosed G.nextFresh p 0) D) (hCtx : SatCtx M G rho) (hProg : SatProg P ts M rho) (hD : SatDelta P ts M rho D)
    (hs : tyClosed G.nextFresh s 0) (hgsCl : predsClosed G.nextFresh gs ar) (htaCl : argsClosed G.nextFresh ta ar) (habCl : abindsClosed G.nextFresh abs ar)
    (hsub : let oe := openEnv G D (.mk ar gs); Entails P ts r oe.1 oe.2.1 b (.traitBound s (.mk .empty tr (openLtArgs oe.2.2 ta) (openLtABinds oe.2.2 abs)))) :
    SatPred P ts M rho (.traitBound s (.mk (.mk ar gs) tr ta abs)) := by
  intro vs hvs hgs
  have hop := openEnv_sat hF hDcl hgsCl hCtx hProg hD hvs hgs; subst hvs
  have hlen := len_fvars_range G.nextFresh vs.length; have hfrCl := fresh_ltCl G.nextFresh vs.length; have hfrNb := fresh_noBvar G.nextFresh vs.length
  have htc : predClosed (G.nextFresh + vs.length) (.traitBound s (.mk .empty tr (openLtArgs (fvars (rangeList G.nextFresh vs.length)) ta) (openLtABinds (fvars (rangeList G.nextFresh vs.length)) abs))) 0 :=
    And.intro (tyCl_mono (Nat.le_add_right _ _) s (Nat.le_refl 0) hs) (And.intro trivial
      (And.intro (openArgs_cl hfrCl ta 0 (argsCl_mono (Nat.le_add_right _ _) ta (by rw [Nat.zero_add, hlen]; exact Nat.le_refl _) htaCl))
                 (openABinds_cl hfrCl abs 0 (abindsCl_mono (Nat.le_add_right _ _) abs (by rw [Nat.zero_add, hlen]; exact Nat.le_refl _) habCl))))
  have hres := (ihAll _ _ _ hop.1 hop.2.1 hop.2.2.1 hop.2.2.2.1 hop.2.2.2.2).2.1 b _ hsub htc [] rfl trivial
  have hsId : openLtAtTy 0 ([] : List Lt) s = s := openTy_id s 0 hs
  have h1 := (hProg.ext G.nextFresh 0 0 [] (fvars (rangeList G.nextFresh vs.length)) _ _ _ _ _ _ noBvar_nil hfrNb (agree_weaken rho G.nextFresh vs) (agree_fresh rho G.nextFresh vs)).2.1 s tr ta hs (castP (by rw [Nat.zero_add, hlen]) htaCl)
  have h2 := satABindsEq_open (P := P) (rho := rho) (kS := 0) (kA := 0) (usS := []) (usA := fvars (rangeList G.nextFresh vs.length)) hProg.ext noBvar_nil hfrNb _ _ _ _ _ _ (agree_weaken rho G.nextFresh vs) (agree_fresh rho G.nextFresh vs) s tr ta hs (castP (by rw [Nat.zero_add, hlen]) htaCl) abs (castP (by rw [Nat.zero_add, hlen]) habCl)
  rw [hsId] at h1 h2; exact And.intro (h1.mp hres.1) (h2.mp hres.2)

private theorem norm_step_sound {P : Prog} {ts : TraitSystem P} {M : Poset} {r : Nat}
    (hPC : ProgClosed P ts) (ihAll : SoundAt P ts M r) {G : Ctx} {D : Delta} {rho : Val M}
    (hF : CtxFresh G) (hDcl : listAll (fun p => predClosed G.nextFresh p 0) D) (hCtx : SatCtx M G rho) (hProg : SatProg P ts M rho) (hD : SatDelta P ts M rho D)
    {t1 t2 : Ty} (hn : Norm P ts (r + 1) G D t1 t2) (ht1 : tyClosed G.nextFresh t1 0) :
    forall c, semTyIdeal P M rho t1 c <-> semTyIdeal P M rho t2 c := by
  have ih := ihAll G D rho hF hDcl hCtx hProg hD; have hcl := rules_closed hPC r G D hF hDcl
  intro c; cases hn with
  | inl htr => cases htr with | intro u hu => exact Iff.trans (ih.2.2 t1 u hu.1 ht1 c) (ih.2.2 u t2 hu.2 (hcl.1 t1 u hu.1 ht1) c)
  | inr hm => cases t1 with
    | proj s tr ta a ga => cases hm with
      | inl hh => cases hh with | intro s' hs' => exact Iff.trans (hProg.proj_norm_congr rho.lt rho.bvars s s' tr ta a ga (ih.2.2 s s' hs'.1 ht1.1) c) (ih.2.2 _ t2 hs'.2.2 (And.intro (hcl.1 s s' hs'.1 ht1.1) ht1.2) c)
      | inr hm2 => cases hm2 with
        | inl hi =>
          cases hi.2 with | intro id h1 => cases h1 with | intro imIdx h2 => cases h2 with | intro _ h3 => cases h3 with | intro imLts h4 => cases h4 with | intro imTys h5 => cases h5 with | intro iab h6 => cases h6 with | intro u0 hid =>
          have hsp := arrGet_spec hid.2.2.1; have him := hid.2.2.2.1; have hfi := findImplAssoc_spec hid.2.2.2.2.1
          rw [<- hid.2.2.2.2.2]; cases hfi.1
          exact hProg.impl_assoc_sound rho.lt rho.bvars G D .soundness s tr ta id imIdx imLts imTys iab ga u0
            hid.1 hid.2.1 hsp.1 (by rw [hsp.2]; exact him.1) (by rw [hsp.2]; exact him.2.1)
            (by rw [hsp.2]; exact him.2.2.1) (by rw [hsp.2]; exact him.2.2.2.1)
            (by rw [hsp.2]; exact him.2.2.2.2.2.1) (by rw [hsp.2]; exact him.2.2.2.2.2.2.1)
            (by rw [hsp.2]; exact hfi.2)
            (fun cl hcl => ih.2.1 .soundness _ (him.2.2.2.2.2.2.2 cl (by rw [<- hsp.2]; exact hcl))
              (hPC.impl_clauses G.nextFresh s ta imIdx imLts imTys cl hsp.1 ht1.1 ht1.2.1
                (by rw [hsp.2]; exact him.2.2.1) (by rw [hsp.2]; exact him.2.2.2.1)
                (fun l hl => ltCl_of_wf hF (him.2.2.2.2.1 l hl))
                (by rw [hsp.2]; exact him.2.2.2.2.2.1) (by rw [hsp.2]; exact him.2.2.2.2.2.2.1) hcl)) c
        | inr hm3 => cases hm3 with
          | inl hdyn =>
            cases hdyn.2.1
            cases s with
            | dynTrait ptr lObj =>
              cases ptr with | mk bd tr1 ta1 ab1 => cases bd with | mk ar gs => cases ar with
              | zero => cases gs with
                | nil =>
                  cases hdyn.2.2.1; cases hdyn.2.2.2.1
                  cases List.mem_append.mp hdyn.2.2.2.2 with
                  | inl hab => exact hProg.dyn_assoc_sound rho.lt rho.bvars tr ta ab1 lObj tr a t2 hab c
                  | inr hsa => exact hProg.dyn_super_assoc_sound rho.lt rho.bvars tr ta ab1 lObj tr a t2 (mem_superAssocEqs P.traits.size tr ta hsa) c
                | cons _ _ => exact False.elim hdyn.2.2
              | succ _ => exact False.elim hdyn.2.2
            | prim _ | ref _ _ _ | rawPtr _ _ | adt _ _ | tvar _ | proj _ _ _ _ _ | fnPtr _ _ _ | opaqueRef _ _ | closureRef _ _ => exact False.elim hdyn.2.2
          | inr hp => exact ih.2.1 .soundness _ hp.2 (And.intro ht1.1 (And.intro ht1.2.1 (And.intro ht1.2.2 (hcl.2 .soundness s tr ta a ga t2 hp.2 ht1.1 ht1.2.1 ht1.2.2)))) c
    | prim _ | ref _ _ _ | rawPtr _ _ | adt _ _ | tvar _ | dynTrait _ _ | fnPtr _ _ _ | opaqueRef _ _ | closureRef _ _ => exact False.elim hm

private theorem rules_sound {P : Prog} {ts : TraitSystem P} {M : Poset} (hPC : ProgClosed P ts) :
    forall r, SoundAt P ts M r
  | 0 => fun _ _ _ _ _ _ _ _ => And.intro (fun _ h => False.elim h) (And.intro (fun _ _ h => False.elim h) (fun _ _ h => False.elim h))
  | r + 1 => fun G D rho hF hDcl hCtx hProg hD => by
    have ihAll := rules_sound (M := M) hPC r
    have ih := ihAll G D rho hF hDcl hCtx hProg hD
    refine And.intro (fun _ hw ht => hasWf_step_sound hPC ihAll hF hDcl hCtx hProg hD hw ht) (And.intro ?_ (fun _ _ hn ht => norm_step_sound hPC ihAll hF hDcl hCtx hProg hD hn ht))
    intro b q he hq
    cases q with
    | impossible => exact False.elim he
    | outlivesLt _ _ => cases he with | inl hc => exact ltGe_sound hc hCtx hD | inr hs => exact entails_step_elim hPC ihAll hF hDcl hCtx hProg hD hq hs
    | outlivesTy t l => cases he with | inl hc => exact outlivesTy_step_sound hPC ihAll hF hDcl hCtx hProg hD hc hq.1 hq.2 | inr hs => exact entails_step_elim hPC ihAll hF hDcl hCtx hProg hD hq hs
    | wf _ => cases he with | inl hc => exact ih.1 _ hc hq | inr hs => exact entails_step_elim hPC ihAll hF hDcl hCtx hProg hD hq hs
    | projEq _ _ _ _ _ _ => cases he with
      | inr hs => exact entails_step_elim hPC ihAll hF hDcl hCtx hProg hD hq hs
      | inl hc => cases hc with
        | inl hd => exact hD _ hd (fun x => Pred.noConfusion x)
        | inr h2 => cases h2 with
          | inl hab => cases hab.1; cases hab.2 with | intro _ h => exact satABindsEq_mem ((hD _ h.1 (fun x => Pred.noConfusion x)) [] rfl trivial).2 h.2
          | inr hn => exact ih.2.2 _ _ hn (And.intro hq.1 (And.intro hq.2.1 hq.2.2.1))
    | sized t => cases he with
      | inr hs => exact entails_step_elim hPC ihAll hF hDcl hCtx hProg hD hq hs
      | inl hc => cases hc with
        | inl hd => exact hD _ hd (fun x => Pred.noConfusion x)
        | inr hs =>
          have hsc := hProg.sized_closed rho.lt rho.bvars
          cases t with
          | prim p => cases p with | i32 => exact hsc.1 | bool => exact hsc.2.1 | unit => exact hsc.2.2.1 | str => exact False.elim hs
          | ref _ _ _ => exact hsc.2.2.2.1 _ _ _ | rawPtr _ _ => exact hsc.2.2.2.2.1 _ _ | fnPtr _ _ _ => exact hsc.2.2.2.2.2.1 _ _ _
          | adt id args => cases hs with | intro _ ha => have hsp := arrGet_spec ha.1; exact hsc.2.2.2.2.2.2.1 id args hsp.1 fun f hf => ih.2.1 b _ (ha.2 f (by rwa [<- hsp.2])) (hPC.adt_fields G.nextFresh id args f hsp.1 hq hf)
          | closureRef cid args => cases hs with | intro _ hk => have hsp := arrGet_spec hk.1; exact hsc.2.2.2.2.2.2.2 cid args hsp.1 fun u hu => ih.2.1 b _ (hk.2 u (by rwa [<- hsp.2])) (hPC.closure_parts G.nextFresh cid args u hsp.1 hq (List.mem_append_left _ (List.mem_append_left _ hu)))
          | tvar _ | proj _ _ _ _ _ | dynTrait _ _ | opaqueRef _ _ => exact False.elim hs
    | forAll bd body => cases he with
      | inr hs => exact entails_step_elim hPC ihAll hF hDcl hCtx hProg hD hq hs
      | inl hc => cases bd with | mk ar gs =>
        intro vs hvs hgs; have hop := openEnv_sat hF hDcl (castP (Nat.zero_add ar) hq.1) hCtx hProg hD hvs hgs; subst hvs
        have hlen := len_fvars_range G.nextFresh vs.length
        have hbc := openPred_cl (fresh_ltCl G.nextFresh vs.length) body 0 (predCl_mono (Nat.le_add_right _ _) body (by rw [hlen]; exact Nat.le_refl _) hq.2)
        exact (satPred_open (rho := rho) hProg.ext (fresh_noBvar G.nextFresh vs.length) _ _ _ _ (agree_fresh rho G.nextFresh vs) body (castP (by rw [hlen]) hq.2)).mp
          ((ihAll _ _ _ hop.1 hop.2.1 hop.2.2.1 hop.2.2.2.1 hop.2.2.2.2).2.1 b _ hc hbc)
    | traitBound s ptr => cases he with
      | inr hs => exact entails_step_elim hPC ihAll hF hDcl hCtx hProg hD hq hs
      | inl hc => cases ptr with | mk bd tr ta abs => cases bd with | mk ar gs => cases ar with
        | succ a => exact traitBound_open_sound ihAll hF hDcl hCtx hProg hD hq.1 (castP (Nat.zero_add _) hq.2.1) (castP (Nat.zero_add _) hq.2.2.1) (castP (Nat.zero_add _) hq.2.2.2) hc
        | zero => cases gs with
          | cons g rest => exact traitBound_open_sound ihAll hF hDcl hCtx hProg hD hq.1 (castP (Nat.zero_add _) hq.2.1) (castP (Nat.zero_add _) hq.2.2.1) (castP (Nat.zero_add _) hq.2.2.2) hc
          | nil =>
            intro vs hvs _; cases vs with | cons _ _ => cases hvs | nil =>
            cases hc with
            | inl hass => cases hass with | intro _ h =>
              have htb := (hD _ h.1 (fun x => Pred.noConfusion x)) [] rfl trivial
              exact And.intro htb.1 (satABindsEq_of_all fun _ _ _ hm => by cases h.2 _ hm with | intro u1 hu1 => cases hu1.2; exact satABindsEq_mem htb.2 hu1.1)
            | inr h2 => cases h2 with
              | inl himp =>
                cases himp with | intro id h1 => cases h1 with | intro imIdx h2 => cases h2 with | intro _ h3 => cases h3 with | intro imLts h4 => cases h4 with | intro imTys hid =>
                have hsp := arrGet_spec hid.2.1; have him := hid.2.2.1
                exact And.intro (hProg.impl_sound rho.lt rho.bvars G D b s tr ta id hid.1)
                  (satABindsEq_of_all fun _ aid u2 hm => by
                    cases hid.2.2.2 _ hm with | intro iab ha => cases ha with | intro u0 hu0 =>
                    have hfi := findImplAssoc_spec hu0.1; cases hfi.1; cases hu0.2.1
                    have hres := hProg.impl_assoc_sound rho.lt rho.bvars G D b s tr ta id imIdx imLts imTys iab [] u0
                      hid.1 hu0.2.2 hsp.1 (by rw [hsp.2]; exact him.1) (by rw [hsp.2]; exact him.2.1)
                      (by rw [hsp.2]; exact him.2.2.1) (by rw [hsp.2]; exact him.2.2.2.1)
                      (by rw [hsp.2]; exact him.2.2.2.2.2.1) (by rw [hsp.2]; exact him.2.2.2.2.2.2.1)
                      (by rw [hsp.2]; exact hfi.2)
                      (fun cl hcl => ih.2.1 b _ (him.2.2.2.2.2.2.2 cl (by rw [<- hsp.2]; exact hcl))
                        (hPC.impl_clauses G.nextFresh s ta imIdx imLts imTys cl hsp.1 hq.1 hq.2.2.1
                          (by rw [hsp.2]; exact him.2.2.1) (by rw [hsp.2]; exact him.2.2.2.1)
                          (fun l hl => ltCl_of_wf hF (him.2.2.2.2.1 l hl))
                          (by rw [hsp.2]; exact him.2.2.2.2.2.1) (by rw [hsp.2]; exact him.2.2.2.2.2.2.1) hcl))
                    dsimp only [splitArgs] at hres; rw [List.append_nil, List.append_nil] at hres
                    exact hres)
              | inr h3 => cases h3 with
                | inl hop => cases s with
                  | opaqueRef oid oargs => cases hop with | intro _ h4 => cases h4 with | intro pt h5 =>
                    have hsp := arrGet_spec h5.1
                    have hptCl := hPC.opaque_bounds G.nextFresh oid oargs pt hsp.1 hq.1 (by rw [hsp.2]; exact h5.2.1)
                    have hptSat := hProg.opaque_bounds rho.lt rho.bvars oid oargs pt hsp.1 (by rw [hsp.2]; exact h5.2.1)
                    exact (ihAll G _ rho hF (fun p hp => by cases hp with | head => exact hptCl | tail _ ht => exact hDcl p ht) hCtx hProg (fun p hp hne => by cases hp with | head => exact hptSat | tail _ ht => exact hD p ht hne)).2.1 b _ h5.2.2 hq [] rfl trivial
                  | prim _ | ref _ _ _ | rawPtr _ _ | adt _ _ | tvar _ | proj _ _ _ _ _ | dynTrait _ _ | fnPtr _ _ _ | closureRef _ _ => exact False.elim hop
                | inr h4 => cases h4 with
                  | inl hdyn =>
                    cases s with
                    | dynTrait ptr lObj =>
                      cases ptr with | mk bd tr1 ta1 ab1 => cases bd with | mk ar gs => cases ar with
                      | zero => cases gs with
                        | nil =>
                          cases hdyn.1; cases hdyn.2.1
                          refine And.intro (hProg.dyn_self_sound rho.lt rho.bvars tr ta ab1 lObj) (satABindsEq_of_all fun qtr aid u2 hm => ?_)
                          cases hdyn.2.2 _ hm with
                          | intro _ hu1 =>
                            cases hu1.2
                            cases List.mem_append.mp hu1.1 with
                            | inl hab => exact hProg.dyn_assoc_sound rho.lt rho.bvars tr ta ab1 lObj qtr aid u2 hab
                            | inr hsa => exact hProg.dyn_super_assoc_sound rho.lt rho.bvars tr ta ab1 lObj qtr aid u2 (mem_superAssocEqs P.traits.size tr ta hsa)
                        | cons _ _ => exact False.elim hdyn
                      | succ _ => exact False.elim hdyn
                    | prim _ | ref _ _ _ | rawPtr _ _ | adt _ _ | tvar _ | proj _ _ _ _ _ | fnPtr _ _ _ | opaqueRef _ _ | closureRef _ _ => exact False.elim hdyn
                  | inr hsup => cases hsup with | intro str h4 => cases h4 with | intro sargs h5 => cases h5 with | intro _ h6 => cases h6 with | intro _ h7 => cases h7 with | intro sup h8 =>
                    have hsp := arrGet_spec h8.2.1; have hsCl := hDcl _ h8.1
                    have hsupCl := hPC.trait_supers G.nextFresh s str sargs sup hsp.1 hsCl.1 hsCl.2.2.1 (by rw [hsp.2]; exact h8.2.2.1)
                    have hsupSat := hProg.super_sound rho.lt rho.bvars s str sargs sup hsp.1 (by rw [hsp.2]; exact h8.2.2.1) ((hD _ h8.1 (fun x => Pred.noConfusion x)) [] rfl trivial).1
                    exact (ihAll G _ rho hF (fun p hp => by cases hp with | head => exact hsupCl | tail _ ht => exact hDcl p ht) hCtx hProg (fun p hp hne => by cases hp with | head => exact hsupSat | tail _ ht => exact hD p ht hne)).2.1 b _ h8.2.2.2 hq [] rfl trivial

/-- Headline Theorem 1: semantic validity of `Entails` in any bottom-free `Poset`. -/
theorem entails_sound {P : Prog} {ts : TraitSystem P} {r : Nat} {M : Poset}
    {G : Ctx} {D : Delta} {b : Bias} {q : Pred}
    (hPC : ProgClosed P ts) (hF : CtxFresh G)
    (hDcl : listAll (fun p => predClosed G.nextFresh p 0) D) (hqcl : predClosed G.nextFresh q 0)
    (hE : Entails P ts r G D b q) (rho : Val M)
    (hCtx : SatCtx M G rho) (hProg : SatProg P ts M rho) (hD : SatDelta P ts M rho D) :
    SatPred P ts M rho q :=
  (rules_sound hPC r G D rho hF hDcl hCtx hProg hD).2.1 b q hE hqcl

/-- Soundness of `HasWf` with respect to `SatWf`. -/
theorem hasWf_sound {P : Prog} {ts : TraitSystem P} {r : Nat} {M : Poset}
    {G : Ctx} {D : Delta} {t : Ty}
    (hPC : ProgClosed P ts) (hF : CtxFresh G)
    (hDcl : listAll (fun p => predClosed G.nextFresh p 0) D) (htcl : tyClosed G.nextFresh t 0)
    (hW : HasWf P ts r G D t) (rho : Val M)
    (hCtx : SatCtx M G rho) (hProg : SatProg P ts M rho) (hD : SatDelta P ts M rho D) :
    SatWf P ts M rho t :=
  (rules_sound hPC r G D rho hF hDcl hCtx hProg hD).1 t hW htcl

abbrev wf_sound := @hasWf_sound

/-- Soundness of `Norm`: preserves `semTyIdeal` across normalization steps. -/
theorem norm_sound {P : Prog} {ts : TraitSystem P} {r : Nat} {M : Poset}
    {G : Ctx} {D : Delta} {t1 t2 : Ty}
    (hPC : ProgClosed P ts) (hF : CtxFresh G)
    (hDcl : listAll (fun p => predClosed G.nextFresh p 0) D) (htcl : tyClosed G.nextFresh t1 0)
    (hN : Norm P ts r G D t1 t2) (rho : Val M)
    (hCtx : SatCtx M G rho) (hProg : SatProg P ts M rho) (hD : SatDelta P ts M rho D) :
    forall c, semTyIdeal P M rho t1 c <-> semTyIdeal P M rho t2 c :=
  (rules_sound hPC r G D rho hF hDcl hCtx hProg hD).2.2 t1 t2 hN htcl

end MiniRustTy
