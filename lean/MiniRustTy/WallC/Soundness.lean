/-
  MiniRustTy.WallC.Soundness
  Meta-theorems for Wall C productive coinduction and stratified circularity
  elimination (C1-C4):
  - Zero-axiom graph reachability soundness & completeness (`wcDecReach_iff`)
  - Structural subterm size decrease (`strictSubterm_size_lt`, `strictSubterm_subst_lt`)
  - Step-indexed semantic GFP monotonicity & soundness (`autoValidN_mono`,
    `wall_c_productive_coind_sound`)
  - Non-circularity theorems (`wall_c_no_item_bound_self_cycle`,
    `wall_c_no_opaque_alias_cycle`, `wall_c_no_cyclic_assoc_norm`,
    `wall_c_no_neg_auto_cycle`, `wall_c_inductive_coind_separation`)
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallC.Productivity

namespace MiniRustTy

/- 1. Generic graph reachability soundness & completeness -/
theorem GraphReach.trans {a : Type} {E : List (Prod a a)} {x y z : a}
    (h1 : GraphReach E x y) (h2 : GraphReach E y z) : GraphReach E x z := by
  induction h1 with
  | refl => exact h2
  | edge hm _ ih => exact GraphReach.edge hm (ih h2)

theorem beqAssocKey_iff (k1 k2 : AssocKey) : beqAssocKey k1 k2 = true <-> k1 = k2 := by
  cases k1 with | mk t1 a1 =>
  cases k2 with | mk t2 a2 =>
  dsimp only [beqAssocKey]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . let .intro h1 h2 := wbAnd_true h
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
  . cases h; rw [Nat.beq_refl, Nat.beq_refl]; rfl

theorem beqOpaqAssocNode_iff (n1 n2 : OpaqAssocNode) :
    beqOpaqAssocNode n1 n2 = true <-> n1 = n2 := by
  cases n1 with
  | opaq a =>
    cases n2 with
    | opaq b =>
      dsimp only [beqOpaqAssocNode]
      exact Iff.intro (fun h => congrArg OpaqAssocNode.opaq (Nat.eq_of_beq_eq_true h))
        (fun h => by cases h; exact Nat.beq_refl a)
    | assoc _ _ =>
      dsimp only [beqOpaqAssocNode]
      exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | assoc t1 a1 =>
    cases n2 with
    | opaq _ =>
      dsimp only [beqOpaqAssocNode]
      exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
    | assoc t2 a2 =>
      dsimp only [beqOpaqAssocNode]
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      . let .intro h1 h2 := wbAnd_true h
        rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
      . cases h; rw [Nat.beq_refl, Nat.beq_refl]; rfl

theorem wcMemBy_iff {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y) (x : a) :
    forall xs, wcMemBy beq x xs = true <-> List.Mem x xs
  | [] => Iff.intro (fun h => nomatch h) (fun m => nomatch m)
  | y :: r => by
    dsimp only [wcMemBy]
    cases hb : beq x y with
    | true =>
      have hxy := (hBeq x y).mp hb
      subst hxy
      exact Iff.intro (fun _ => List.Mem.head r) (fun _ => rfl)
    | false =>
      have hne : Not (x = y) := fun heq => by
        have ht := (hBeq x y).mpr heq; rw [ht] at hb; exact nomatch hb
      refine Iff.intro (fun h => List.Mem.tail y ((wcMemBy_iff hBeq x r).mp h)) (fun m => ?_)
      cases m with
      | head => exact False.elim (hne rfl)
      | tail _ mt => exact (wcMemBy_iff hBeq x r).mpr mt

private inductive WcNoDup {a : Type} : List a -> Prop where
  | nil : WcNoDup []
  | cons {x : a} {xs : List a} : Not (List.Mem x xs) -> WcNoDup xs -> WcNoDup (x :: xs)

private def wcEraseFirst {a : Type} (beq : a -> a -> Bool) (x : a) : List a -> List a
  | [] => []
  | y :: r => match beq x y with | true => r | false => y :: wcEraseFirst beq x r

private theorem wcEraseFirst_len {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y) (x : a) :
    forall ys, List.Mem x ys -> (wcEraseFirst beq x ys).length + 1 = ys.length
  | [], m => nomatch m
  | y :: r, m => by
    dsimp only [wcEraseFirst]
    cases hb : beq x y with
    | true => rfl
    | false =>
      cases m with
      | head => have ht := (hBeq x x).mpr rfl; rw [ht] at hb; exact nomatch hb
      | tail _ mt => dsimp only [List.length]; rw [wcEraseFirst_len hBeq x r mt]

private theorem wcEraseFirst_mem_of_ne {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y) {x z : a} (hne : Not (x = z)) :
    forall ys, List.Mem z ys -> List.Mem z (wcEraseFirst beq x ys)
  | [], m => nomatch m
  | y :: r, m => by
    dsimp only [wcEraseFirst]
    cases hb : beq x y with
    | true =>
      have hxy := (hBeq x y).mp hb; subst hxy
      cases m with
      | head => exact False.elim (hne rfl)
      | tail _ mt => exact mt
    | false =>
      cases m with
      | head => exact List.Mem.head _
      | tail _ mt => exact List.Mem.tail y (wcEraseFirst_mem_of_ne hBeq hne r mt)

private theorem wcNoDup_subset_len {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y) :
    forall (xs ys : List a), WcNoDup xs -> (forall z, List.Mem z xs -> List.Mem z ys) ->
      xs.length <= ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: r, ys, .cons hnx hnd, hsub => by
    have hmx : List.Mem x ys := hsub x (List.Mem.head r)
    have hsub' : forall z, List.Mem z r -> List.Mem z (wcEraseFirst beq x ys) := fun z mz =>
      wcEraseFirst_mem_of_ne hBeq (fun heq => by subst heq; exact hnx mz) ys (hsub z (List.Mem.tail x mz))
    have ih := wcNoDup_subset_len hBeq r (wcEraseFirst beq x ys) hnd hsub'
    have hlen := wcEraseFirst_len hBeq x ys hmx
    dsimp only [List.length]; omega

private theorem wcRelaxBy_sound {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y)
    {allE : List (Prod a a)} {src : a} :
    forall (subE : List (Prod a a)) (acc : List a) (ch : Bool),
      (forall e, List.Mem e subE -> List.Mem e allE) ->
      (forall x, List.Mem x acc -> GraphReach allE src x) ->
      forall x, List.Mem x (wcRelaxBy beq acc ch subE).1 -> GraphReach allE src x
  | [], _, _, _, hacc, x, hx => hacc x hx
  | (u, v) :: rest, acc, ch, hsub, hacc, x, hx => by
    have hsr : forall e, List.Mem e rest -> List.Mem e allE := fun e he => hsub e (List.Mem.tail (u, v) he)
    dsimp only [wcRelaxBy] at hx
    cases hu : wcMemBy beq u acc with
    | false => simp only [hu] at hx; exact wcRelaxBy_sound hBeq rest acc ch hsr hacc x hx
    | true =>
      simp only [hu] at hx
      cases hv : wcMemBy beq v acc with
      | true => simp only [hv] at hx; exact wcRelaxBy_sound hBeq rest acc ch hsr hacc x hx
      | false =>
        simp only [hv] at hx
        refine wcRelaxBy_sound hBeq rest (v :: acc) true hsr ?_ x hx
        intro z mz
        cases mz with
        | head =>
          exact (hacc u ((wcMemBy_iff hBeq u acc).mp hu)).trans
            (GraphReach.edge (hsub (u, v) (List.Mem.head rest)) (GraphReach.refl v))
        | tail _ mt => exact hacc z mt

private theorem wcCloseBy_sound {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y)
    {E : List (Prod a a)} {src : a} :
    forall (fuel : Nat) (acc : List a),
      (forall x, List.Mem x acc -> GraphReach E src x) ->
      forall x, List.Mem x (wcCloseBy beq E fuel acc) -> GraphReach E src x
  | 0, _, hacc, x, hx => hacc x hx
  | fuel + 1, acc, hacc, x, hx => by
    dsimp only [wcCloseBy] at hx
    have hst := wcRelaxBy_sound hBeq E acc false (fun _ he => he) hacc
    cases hr : wcRelaxBy beq acc false E with
    | mk acc' ch =>
      rw [hr] at hx hst
      cases ch with
      | false => exact hst x hx
      | true => exact wcCloseBy_sound hBeq fuel acc' hst x hx

theorem wcDecReach_sound {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y)
    {E : List (Prod a a)} {src dst : a}
    (h : wcDecReach beq E src dst = true) : GraphReach E src dst := by
  dsimp only [wcDecReach] at h
  cases hsd : beq src dst with
  | true => rw [(hBeq src dst).mp hsd]; exact GraphReach.refl dst
  | false =>
    simp only [hsd] at h
    have hinit : forall x, List.Mem x [src] -> GraphReach E src x := fun x mx => by
      cases mx with | head => exact GraphReach.refl src | tail _ mt => exact nomatch mt
    exact wcCloseBy_sound hBeq (E.length + 2) [src] hinit dst ((wcMemBy_iff hBeq dst _).mp h)

private theorem wcRelaxBy_props {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y)
    (U : List a) :
    forall (subE : List (Prod a a)) (acc : List a) (ch : Bool),
      (forall u v, List.Mem (u, v) subE -> List.Mem v U) ->
      WcNoDup acc ->
      (forall x, List.Mem x acc -> List.Mem x U) ->
      let res := wcRelaxBy beq acc ch subE
      WcNoDup res.1 /\
      (forall x, List.Mem x res.1 -> List.Mem x U) /\
      (forall x, List.Mem x acc -> List.Mem x res.1) /\
      acc.length <= res.1.length /\
      (ch = false -> res.2 = true -> acc.length + 1 <= res.1.length) /\
      (ch = false -> res.2 = false ->
        forall u v, List.Mem (u, v) subE -> List.Mem u acc -> List.Mem v acc)
  | [], acc, ch, _, hnd, hsub =>
    And.intro hnd (And.intro hsub (And.intro (fun _ m => m)
      (And.intro (Nat.le_refl _) (And.intro (fun hc hr => by rw [hc] at hr; exact nomatch hr)
        (fun _ _ _ _ m => nomatch m)))))
  | (u, v) :: rest, acc, ch, hU, hnd, hsub => by
    have hUr : forall u' v', List.Mem (u', v') rest -> List.Mem v' U :=
      fun u' v' m => hU u' v' (List.Mem.tail (u, v) m)
    dsimp only [wcRelaxBy]
    cases hu : wcMemBy beq u acc with
    | false =>
      have ih := wcRelaxBy_props hBeq U rest acc ch hUr hnd hsub
      refine And.intro ih.1 (And.intro ih.2.1 (And.intro ih.2.2.1 (And.intro ih.2.2.2.1
        (And.intro ih.2.2.2.2.1 fun hc hr u' v' m mu' => ?_))))
      cases m with
      | head =>
        have ht := (wcMemBy_iff hBeq u acc).mpr mu'
        rw [ht] at hu; exact nomatch hu
      | tail _ mt => exact ih.2.2.2.2.2 hc hr u' v' mt mu'
    | true =>
      cases hv : wcMemBy beq v acc with
      | true =>
        have ih := wcRelaxBy_props hBeq U rest acc ch hUr hnd hsub
        refine And.intro ih.1 (And.intro ih.2.1 (And.intro ih.2.2.1 (And.intro ih.2.2.2.1
          (And.intro ih.2.2.2.2.1 fun hc hr u' v' m mu' => ?_))))
        cases m with
        | head => exact (wcMemBy_iff hBeq v acc).mp hv
        | tail _ mt => exact ih.2.2.2.2.2 hc hr u' v' mt mu'
      | false =>
        have hnv : Not (List.Mem v acc) := fun mv => by
          have ht := (wcMemBy_iff hBeq v acc).mpr mv; rw [ht] at hv; exact nomatch hv
        have hnd' : WcNoDup (v :: acc) := WcNoDup.cons hnv hnd
        have hsub' : forall x, List.Mem x (v :: acc) -> List.Mem x U := fun x mx => by
          cases mx with | head => exact hU u v (List.Mem.head rest) | tail _ mt => exact hsub x mt
        have ih := wcRelaxBy_props hBeq U rest (v :: acc) true hUr hnd' hsub'
        have hch : (wcRelaxBy beq (v :: acc) true rest).2 = true := by
          clear ih hnd' hsub' hnv hu hv hU hUr hnd hsub
          have go : forall xs a, (wcRelaxBy beq a true xs).2 = true := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons e rs ih2 =>
              intro a; cases e with | mk x y =>
              dsimp only [wcRelaxBy]
              cases wcMemBy beq x a with
              | false => exact ih2 a
              | true => cases wcMemBy beq y a with | true => exact ih2 a | false => exact ih2 (y :: a)
          exact go rest (v :: acc)
        refine And.intro ih.1 (And.intro ih.2.1
          (And.intro (fun x mx => ih.2.2.1 x (List.Mem.tail v mx))
          (And.intro (by dsimp only; have := ih.2.2.2.1; dsimp only [List.length] at this; omega)
          (And.intro (fun _ _ => by dsimp only; have := ih.2.2.2.1; dsimp only [List.length] at this; omega)
            (fun _ hr => by dsimp only at hr; rw [hch] at hr; exact nomatch hr)))))

private theorem graphReach_in_closed {a : Type} {E : List (Prod a a)} {acc : List a}
    (hcl : forall u v, List.Mem (u, v) E -> List.Mem u acc -> List.Mem v acc) :
    forall {x y}, GraphReach E x y -> List.Mem x acc -> List.Mem y acc
  | _, _, .refl _, hx => hx
  | _, _, .edge hm hr, hx => graphReach_in_closed hcl hr (hcl _ _ hm hx)

private theorem wcCloseBy_complete {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y)
    (E : List (Prod a a)) (U : List a)
    (hU : forall u v, List.Mem (u, v) E -> List.Mem v U) :
    forall (fuel : Nat) (acc : List a),
      WcNoDup acc ->
      (forall x, List.Mem x acc -> List.Mem x U) ->
      U.length - acc.length < fuel ->
      forall x y, List.Mem x acc -> GraphReach E x y -> List.Mem y (wcCloseBy beq E fuel acc)
  | 0, _, _, _, hlt, _, _, _, _ => False.elim (Nat.not_lt_zero _ hlt)
  | fuel + 1, acc, hnd, hsub, hlt, x, y, hx, hr => by
    dsimp only [wcCloseBy]
    have hp := wcRelaxBy_props hBeq U E acc false hU hnd hsub
    cases hrel : wcRelaxBy beq acc false E with
    | mk acc' ch =>
      rw [hrel] at hp
      cases ch with
      | false =>
        have hcl := hp.2.2.2.2.2 rfl rfl
        have hmy := graphReach_in_closed hcl hr hx
        exact hp.2.2.1 y hmy
      | true =>
        have hgrow := hp.2.2.2.2.1 rfl rfl
        dsimp only at hgrow
        have hle := wcNoDup_subset_len hBeq acc' U hp.1 hp.2.1
        have hlt' : U.length - acc'.length < fuel := by omega
        exact wcCloseBy_complete hBeq E U hU fuel acc' hp.1 hp.2.1 hlt' x y (hp.2.2.1 x hx) hr

theorem wcDecReach_complete {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y)
    {E : List (Prod a a)} {src dst : a}
    (h : GraphReach E src dst) : wcDecReach beq E src dst = true := by
  dsimp only [wcDecReach]
  cases hsd : beq src dst with
  | true => rfl
  | false =>
    let U : List a := src :: E.map Prod.snd
    have hU : forall u v, List.Mem (u, v) E -> List.Mem v U := fun u v m =>
      List.Mem.tail src (List.mem_map.mpr (Exists.intro (u, v) (And.intro m rfl)))
    have hnd : WcNoDup [src] := WcNoDup.cons (fun m => nomatch m) WcNoDup.nil
    have hsub : forall x, List.Mem x [src] -> List.Mem x U := fun x mx => by
      cases mx with | head => exact List.Mem.head _ | tail _ mt => exact nomatch mt
    have hlt : U.length - ([src] : List a).length < E.length + 2 := by
      dsimp only [U, List.length]; rw [List.length_map]; omega
    exact (wcMemBy_iff hBeq dst _).mpr
      (wcCloseBy_complete hBeq E U hU (E.length + 2) [src] hnd hsub hlt src dst (List.Mem.head []) h)

theorem wcDecReach_iff {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y)
    (E : List (Prod a a)) (src dst : a) :
    wcDecReach beq E src dst = true <-> GraphReach E src dst :=
  Iff.intro (wcDecReach_sound hBeq) (wcDecReach_complete hBeq)

theorem wcDecReach_false_iff {a : Type} {beq : a -> a -> Bool}
    (hBeq : forall x y, beq x y = true <-> x = y)
    (E : List (Prod a a)) (src dst : a) :
    wcDecReach beq E src dst = false <-> Not (GraphReach E src dst) := by
  refine Iff.intro (fun hf hr => ?_) (fun hnr => ?_)
  . rw [wcDecReach_complete hBeq hr] at hf; exact nomatch hf
  . cases hb : wcDecReach beq E src dst with
    | false => rfl
    | true => exact False.elim (hnr (wcDecReach_sound hBeq hb))

/- 2. Structural subterm size lemmas (`strictSubterm_size_lt`, `strictSubterm_subst_lt`) -/
theorem tySize_pos : forall t : Ty, 1 <= tySize t
  | .prim _ | .tvar _ => Nat.le_refl 1
  | .ref _ _ u => by dsimp only [tySize]; omega
  | .rawPtr _ u => by dsimp only [tySize]; omega
  | .adt _ args => by dsimp only [tySize]; omega
  | .proj s _ ta _ ga => by dsimp only [tySize]; omega
  | .dynTrait (.mk _ _ ta ab) _ => by dsimp only [tySize]; omega
  | .fnPtr _ ps ret => by dsimp only [tySize]; omega
  | .opaqueRef _ args => by dsimp only [tySize]; omega
  | .closureRef _ args => by dsimp only [tySize]; omega

section SubtermSize
variable (lts : List Lt) (tys : List Ty)

private abbrev subS (t : Ty) : Ty := substItemTy lts tys t
private abbrev subArgsS (xs : List GenericArg) : List GenericArg := substItemArgs lts tys xs
private abbrev subAbS (xs : List AssocBinding) : List AssocBinding := substItemABinds lts tys xs
private abbrev subTysS (xs : List Ty) : List Ty := substItemTys lts tys xs

mutual
  private theorem subtermTyRaw_subst_le (sub : Ty) :
      forall sup, subtermTyRaw sub sup = true -> tySize (subS lts tys sub) <= tySize (subS lts tys sup)
    | .prim p, h => by
      unfold subtermTyRaw at h; rw [beqTy_eq sub (.prim p) h]; exact Nat.le_refl _
    | .tvar i, h => by
      unfold subtermTyRaw at h; rw [beqTy_eq sub (.tvar i) h]; exact Nat.le_refl _
    | .proj s tr ta a ga, h => by
      unfold subtermTyRaw at h; rw [beqTy_eq sub (.proj s tr ta a ga) h]; exact Nat.le_refl _
    | .opaqueRef i xs, h => by
      unfold subtermTyRaw at h; rw [beqTy_eq sub (.opaqueRef i xs) h]; exact Nat.le_refl _
    | .closureRef i xs, h => by
      unfold subtermTyRaw at h; rw [beqTy_eq sub (.closureRef i xs) h]; exact Nat.le_refl _
    | .ref l m u, h => by
      unfold subtermTyRaw at h
      cases hb : beqTy sub (.ref l m u) with
      | true => rw [beqTy_eq sub (.ref l m u) hb]; exact Nat.le_refl _
      | false =>
        simp only [hb, wbOr] at h
        have hle := subtermTyRaw_subst_le sub u h
        dsimp only [subS, substItemTy, mapAstTy, tySize]
        change tySize (subS lts tys sub) <= 1 + tySize (subS lts tys u); omega
    | .rawPtr m u, h => by
      unfold subtermTyRaw at h
      cases hb : beqTy sub (.rawPtr m u) with
      | true => rw [beqTy_eq sub (.rawPtr m u) hb]; exact Nat.le_refl _
      | false =>
        simp only [hb, wbOr] at h
        have hle := subtermTyRaw_subst_le sub u h
        dsimp only [subS, substItemTy, mapAstTy, tySize]
        change tySize (subS lts tys sub) <= 1 + tySize (subS lts tys u); omega
    | .adt id args, h => by
      unfold subtermTyRaw at h
      cases hb : beqTy sub (.adt id args) with
      | true => rw [beqTy_eq sub (.adt id args) hb]; exact Nat.le_refl _
      | false =>
        simp only [hb, wbOr] at h
        have hlt := subtermArgsRaw_subst_lt sub args h
        dsimp only [subS, substItemTy, mapAstTy, tySize]
        change tySize (subS lts tys sub) <= 1 + argsSize (subArgsS lts tys args); omega
    | .fnPtr bd ps ret, h => by
      unfold subtermTyRaw at h
      cases hb : beqTy sub (.fnPtr bd ps ret) with
      | true => rw [beqTy_eq sub (.fnPtr bd ps ret) hb]; exact Nat.le_refl _
      | false =>
        simp only [hb, wbOr] at h
        dsimp only [subS, substItemTy, mapAstTy, tySize]
        cases h1 : subtermTyRaw sub ret with
        | true =>
          have hle := subtermTyRaw_subst_le sub ret h1
          change tySize (subS lts tys sub) <= 1 + tysSize (subTysS lts tys ps) + tySize (subS lts tys ret); omega
        | false =>
          simp only [h1] at h
          have hlt := subtermTysRaw_subst_lt sub ps h
          change tySize (subS lts tys sub) <= 1 + tysSize (subTysS lts tys ps) + tySize (subS lts tys ret); omega
    | .dynTrait (.mk bd tr ta ab) l, h => by
      unfold subtermTyRaw at h
      cases hb : beqTy sub (.dynTrait (.mk bd tr ta ab) l) with
      | true => rw [beqTy_eq sub (.dynTrait (.mk bd tr ta ab) l) hb]; exact Nat.le_refl _
      | false =>
        simp only [hb, wbOr] at h
        dsimp only [subS, substItemTy, mapAstTy, mapAstPTR, tySize]
        cases h1 : subtermArgsRaw sub ta with
        | true =>
          have hlt := subtermArgsRaw_subst_lt sub ta h1
          change tySize (subS lts tys sub) <= 1 + argsSize (subArgsS lts tys ta) + abindsSize (subAbS lts tys ab); omega
        | false =>
          simp only [h1] at h
          have hlt := subtermAbindsRaw_subst_lt sub ab h
          change tySize (subS lts tys sub) <= 1 + argsSize (subArgsS lts tys ta) + abindsSize (subAbS lts tys ab); omega

  private theorem subtermArgsRaw_subst_lt (sub : Ty) :
      forall xs, subtermArgsRaw sub xs = true -> tySize (subS lts tys sub) < argsSize (subArgsS lts tys xs)
    | [], h => by unfold subtermArgsRaw at h; exact nomatch h
    | .lt _ :: r, h => by
      unfold subtermArgsRaw at h
      have ih := subtermArgsRaw_subst_lt sub r h
      dsimp only [subArgsS, substItemArgs, mapAstArgs, argsSize, argSize]
      change tySize (subS lts tys sub) < 1 + argsSize (subArgsS lts tys r)
      omega
    | .const _ :: r, h => by
      unfold subtermArgsRaw at h
      have ih := subtermArgsRaw_subst_lt sub r h
      dsimp only [subArgsS, substItemArgs, mapAstArgs, argsSize, argSize]
      change tySize (subS lts tys sub) < 1 + argsSize (subArgsS lts tys r)
      omega
    | .ty u :: r, h => by
      unfold subtermArgsRaw at h
      dsimp only [subArgsS, substItemArgs, mapAstArgs, mapAstArg, argsSize, argSize]
      cases h1 : subtermTyRaw sub u with
      | true =>
        have hle := subtermTyRaw_subst_le sub u h1
        change tySize (subS lts tys sub) < (1 + tySize (subS lts tys u)) + argsSize (subArgsS lts tys r)
        omega
      | false =>
        simp only [h1, wbOr] at h
        have ih := subtermArgsRaw_subst_lt sub r h
        change tySize (subS lts tys sub) < (1 + tySize (subS lts tys u)) + argsSize (subArgsS lts tys r)
        omega

  private theorem subtermAbindsRaw_subst_lt (sub : Ty) :
      forall xs, subtermAbindsRaw sub xs = true -> tySize (subS lts tys sub) < abindsSize (subAbS lts tys xs)
    | [], h => by unfold subtermAbindsRaw at h; exact nomatch h
    | .mk _ _ u :: r, h => by
      unfold subtermAbindsRaw at h
      dsimp only [subAbS, substItemABinds, mapAstABinds, mapAstABind, abindsSize]
      cases h1 : subtermTyRaw sub u with
      | true =>
        have hle := subtermTyRaw_subst_le sub u h1
        change tySize (subS lts tys sub) < 1 + tySize (subS lts tys u) + abindsSize (subAbS lts tys r)
        omega
      | false =>
        simp only [h1, wbOr] at h
        have ih := subtermAbindsRaw_subst_lt sub r h
        change tySize (subS lts tys sub) < 1 + tySize (subS lts tys u) + abindsSize (subAbS lts tys r)
        omega

  private theorem subtermTysRaw_subst_lt (sub : Ty) :
      forall xs, subtermTysRaw sub xs = true -> tySize (subS lts tys sub) < tysSize (subTysS lts tys xs)
    | [], h => by unfold subtermTysRaw at h; exact nomatch h
    | u :: r, h => by
      unfold subtermTysRaw at h
      dsimp only [subTysS, substItemTys, mapAstTys, tysSize]
      cases h1 : subtermTyRaw sub u with
      | true =>
        have hle := subtermTyRaw_subst_le sub u h1
        change tySize (subS lts tys sub) < 1 + tySize (subS lts tys u) + tysSize (subTysS lts tys r)
        omega
      | false =>
        simp only [h1, wbOr] at h
        have ih := subtermTysRaw_subst_lt sub r h
        change tySize (subS lts tys sub) < 1 + tySize (subS lts tys u) + tysSize (subTysS lts tys r)
        omega
end

private theorem strictSubtermTyRaw_subst_lt (sub : Ty) :
    forall sup, strictSubtermTyRaw sub sup = true -> tySize (subS lts tys sub) < tySize (subS lts tys sup)
  | .prim _, h | .tvar _, h | .proj .., h | .opaqueRef .., h | .closureRef .., h => nomatch h
  | .ref _ _ u, h | .rawPtr _ u, h => by
    dsimp only [strictSubtermTyRaw] at h
    have hle := subtermTyRaw_subst_le lts tys sub u h
    dsimp only [subS, substItemTy, mapAstTy, tySize]
    change tySize (subS lts tys sub) < 1 + tySize (subS lts tys u); omega
  | .adt _ args, h => by
    dsimp only [strictSubtermTyRaw] at h
    have hlt := subtermArgsRaw_subst_lt lts tys sub args h
    dsimp only [subS, substItemTy, mapAstTy, tySize]
    change tySize (subS lts tys sub) < 1 + argsSize (subArgsS lts tys args); omega
  | .fnPtr _ ps ret, h => by
    dsimp only [strictSubtermTyRaw] at h
    dsimp only [subS, substItemTy, mapAstTy, tySize]
    cases h1 : subtermTyRaw sub ret with
    | true =>
      have hle := subtermTyRaw_subst_le lts tys sub ret h1
      change tySize (subS lts tys sub) < 1 + tysSize (subTysS lts tys ps) + tySize (subS lts tys ret); omega
    | false =>
      simp only [h1, wbOr] at h
      have hlt := subtermTysRaw_subst_lt lts tys sub ps h
      change tySize (subS lts tys sub) < 1 + tysSize (subTysS lts tys ps) + tySize (subS lts tys ret); omega
  | .dynTrait (.mk _ _ ta ab) _, h => by
    dsimp only [strictSubtermTyRaw] at h
    dsimp only [subS, substItemTy, mapAstTy, mapAstPTR, tySize]
    cases h1 : subtermArgsRaw sub ta with
    | true =>
      have hlt := subtermArgsRaw_subst_lt lts tys sub ta h1
      change tySize (subS lts tys sub) < 1 + argsSize (subArgsS lts tys ta) + abindsSize (subAbS lts tys ab); omega
    | false =>
      simp only [h1, wbOr] at h
      have hlt := subtermAbindsRaw_subst_lt lts tys sub ab h
      change tySize (subS lts tys sub) < 1 + argsSize (subArgsS lts tys ta) + abindsSize (subAbS lts tys ab); omega
end SubtermSize

theorem strictSubterm_subst_lt {sub sup : Ty} {lts : List Lt} {tys : List Ty}
    (h : StrictSubterm sub sup) :
    tySize (substItemTy lts tys sub) < tySize (substItemTy lts tys sup) :=
  strictSubtermTyRaw_subst_lt lts tys sub sup (wbAnd_true h).2

mutual
  private theorem tySize_substNil : forall t, tySize (substItemTy [] [] t) = tySize t
    | .prim _ => rfl
    | .tvar _ => rfl
    | .ref _ _ u => congrArg (fun n => 1 + n) (tySize_substNil u)
    | .rawPtr _ u => congrArg (fun n => 1 + n) (tySize_substNil u)
    | .adt _ args => congrArg (fun n => 1 + n) (argsSize_substNil args)
    | .proj s _ ta _ ga => by
      dsimp only [substItemTy, mapAstTy, tySize]
      change 1 + tySize (substItemTy [] [] s) + argsSize (substItemArgs [] [] ta) + argsSize (substItemArgs [] [] ga) = _
      rw [tySize_substNil s, argsSize_substNil ta, argsSize_substNil ga]
    | .dynTrait (.mk _ _ ta ab) _ => by
      dsimp only [substItemTy, mapAstTy, mapAstPTR, tySize]
      change 1 + argsSize (substItemArgs [] [] ta) + abindsSize (substItemABinds [] [] ab) = _
      rw [argsSize_substNil ta, abindsSize_substNil ab]
    | .fnPtr _ ps ret => by
      dsimp only [substItemTy, mapAstTy, tySize]
      change 1 + tysSize (substItemTys [] [] ps) + tySize (substItemTy [] [] ret) = _
      rw [tysSize_substNil ps, tySize_substNil ret]
    | .opaqueRef _ args => congrArg (fun n => 1 + n) (argsSize_substNil args)
    | .closureRef _ args => congrArg (fun n => 1 + n) (argsSize_substNil args)

  private theorem argsSize_substNil : forall xs, argsSize (substItemArgs [] [] xs) = argsSize xs
    | [] => rfl
    | .lt _ :: r => congrArg (fun n => 1 + n) (argsSize_substNil r)
    | .const _ :: r => congrArg (fun n => 1 + n) (argsSize_substNil r)
    | .ty t :: r => by
      dsimp only [substItemArgs, mapAstArgs, mapAstArg, argsSize, argSize]
      change (1 + tySize (substItemTy [] [] t)) + argsSize (substItemArgs [] [] r) = _
      rw [tySize_substNil t, argsSize_substNil r]

  private theorem abindsSize_substNil : forall xs, abindsSize (substItemABinds [] [] xs) = abindsSize xs
    | [] => rfl
    | .mk _ _ t :: r => by
      dsimp only [substItemABinds, mapAstABinds, mapAstABind, abindsSize]
      change 1 + tySize (substItemTy [] [] t) + abindsSize (substItemABinds [] [] r) = _
      rw [tySize_substNil t, abindsSize_substNil r]

  private theorem tysSize_substNil : forall xs, tysSize (substItemTys [] [] xs) = tysSize xs
    | [] => rfl
    | t :: r => by
      dsimp only [substItemTys, mapAstTys, tysSize]
      change 1 + tySize (substItemTy [] [] t) + tysSize (substItemTys [] [] r) = _
      rw [tySize_substNil t, tysSize_substNil r]
end

theorem strictSubterm_size_lt {sub sup : Ty} (h : StrictSubterm sub sup) :
    tySize sub < tySize sup := by
  have h0 := strictSubterm_subst_lt (lts := []) (tys := []) h
  rw [tySize_substNil sub, tySize_substNil sup] at h0
  exact h0

/- 3. Step-indexed semantic GFP monotonicity & productive coinduction soundness (`C4`) -/
theorem autoValidAt_mono {P : Prog} {tr : TraitId} {p1 p2 : ErasedTy -> Prop}
    (hImp : forall x, p1 x -> p2 x) :
    forall {et}, AutoValidAt P tr p1 et -> AutoValidAt P tr p2 et
  | _, .prim pr hn hp => .prim pr hn hp
  | _, .fnPtr ps ret hn hp => .fnPtr ps ret hn hp
  | _, .ref m u hn hp hu => .ref m u hn hp (autoValidAt_mono hImp hu)
  | _, .rawPtr m u hn hp hu => .rawPtr m u hn hp (autoValidAt_mono hImp hu)
  | _, .closureRef cid args k hk hn hp hcaps =>
    .closureRef cid args k hk hn hp fun u mu => autoValidAt_mono hImp (hcaps u mu)
  | _, .adt id args a ha hn hp hfs =>
    .adt id args a ha hn hp fun f mf => hImp _ (hfs f mf)
  | _, .manualPos et imIdx im sig hi hneg htr hnoNeg hhdr hcls hnon =>
    .manualPos et imIdx im sig hi hneg htr hnoNeg hhdr
      (fun c s mc hs => autoValidAt_mono hImp (hcls c s mc hs)) hnon
  | _, .dynTrait tr1 ta ab hn hp hsup => .dynTrait tr1 ta ab hn hp hsup

theorem autoValidN_mono {P : Prog} {tr : TraitId} :
    forall {n : Nat} {et : ErasedTy}, AutoValidN P tr (n + 1) et -> AutoValidN P tr n et
  | 0, _, _ => trivial
  | _ + 1, _, (.intro hAuto hv) =>
    And.intro hAuto (autoValidAt_mono (fun _ hx => autoValidN_mono hx) hv)

private theorem derivesStep_sound_at {P : Prog} {tr : TraitId}
    (hAuto : AutoTraitEligible (traitAt P tr)) :
    forall (n : Nat) (H : List ErasedTy),
      (forall h, List.Mem h H -> AutoValidN P tr (n + 1) h) ->
      forall et, DerivesStep P tr H et -> AutoValidAt P tr (AutoValidN P tr n) et
  | _, _, hH, _, .coindHit _ m => (hH _ m).2
  | _, _, _, _, .prim pr hn hp => .prim pr hn hp
  | _, _, _, _, .fnPtr ps ret hn hp => .fnPtr ps ret hn hp
  | n, H, hH, _, .ref m u hn hp hu => .ref m u hn hp (derivesStep_sound_at hAuto n H hH u hu)
  | n, H, hH, _, .rawPtr m u hn hp hu => .rawPtr m u hn hp (derivesStep_sound_at hAuto n H hH u hu)
  | n, H, hH, _, .closureRef cid args k hk hn hp hcaps =>
    .closureRef cid args k hk hn hp fun u mu => derivesStep_sound_at hAuto n H hH _ (hcaps u mu)
  | n, H, hH, _, .adt id args a ha hn hp hfs =>
    .adt id args a ha hn hp fun f mf =>
      autoValidN_mono (And.intro hAuto (derivesStep_sound_at hAuto n H hH _ (hfs f mf)))
  | n, _, _, _, .manualPos et imIdx im sig hi hneg htr hnoNeg hhdr hcls hnon =>
    .manualPos et imIdx im sig hi hneg htr hnoNeg hhdr
      (fun c s mc hs => derivesStep_sound_at hAuto n [] (fun _ m => nomatch m) _ (hcls c s mc hs))
      hnon
  | _, _, _, _, .dynTrait tr1 ta ab hn hp hsup => .dynTrait tr1 ta ab hn hp hsup

private theorem derivesStep_sound_n {P : Prog} {tr : TraitId}
    (hAuto : AutoTraitEligible (traitAt P tr))
    (H : List ErasedTy) :
    forall (n : Nat),
      (forall h, List.Mem h H -> AutoValidN P tr n h) ->
      forall et, DerivesStep P tr H et -> AutoValidN P tr n et
  | 0, _, _, _ => trivial
  | n + 1, hH, et, hd => And.intro hAuto (derivesStep_sound_at hAuto n H hH et hd)

/-- Headline C4 theorem: every productive coinductive derivation for an eligible
    auto trait holds at ALL finite step indices `n : Nat` (`AutoValidGfp`). -/
theorem wall_c_productive_coind_sound {P : Prog} {tr : TraitId} {root : ErasedTy}
    (hAuto : AutoTraitEligible (traitAt P tr))
    (hDer : DerivesAutoClosed P tr root) :
    AutoValidGfp P tr root := by
  let .intro H (.intro hHclosed hRoot) := hDer
  have hAllH : forall n, forall h, List.Mem h H -> AutoValidN P tr n h := by
    intro n
    induction n with
    | zero => intro _ _; exact trivial
    | succ k ih =>
      intro h mh
      let .intro id (.intro args (.intro a (.intro heq (.intro ha (.intro hn (.intro hp hfs)))))) := hHclosed h mh
      subst heq
      exact And.intro hAuto
        (.adt id args a ha hn hp fun f mf => derivesStep_sound_n hAuto H k ih _ (hfs f mf))
  intro n
  exact derivesStep_sound_n hAuto H n (hAllH n) root hRoot

theorem productive_coind_sound_autoValidN {P : Prog} {tr : TraitId} {root : ErasedTy}
    (hAuto : AutoTraitEligible (traitAt P tr))
    (hDer : DerivesAutoClosed P tr root) :
    AutoValidGfp P tr root :=
  wall_c_productive_coind_sound hAuto hDer

/- 4. Non-circularity & separation theorems (`C3` and `C4` refutations) -/
private theorem wcArrGet?_spec {a : Type} [Inhabited a] {arr : Array a} {i : Nat} {x : a}
    (h : arrGet? arr i = some x) : i < arr.size /\ arr.getD i default = x := by
  dsimp only [arrGet?] at h
  split at h
  . rename_i hlt
    refine And.intro hlt ?_
    simp only [Array.getD, hlt, dite_true]
    exact Option.some.inj h
  . exact nomatch h

private theorem hasMatchingPosImpl_of_manual {P : Prog} {tr : TraitId} {et : ErasedTy}
    {imIdx : Nat} {im : ImplDef} {sigma : Nat -> ErasedTy}
    (hArr : arrGet? P.impls imIdx = some im)
    (hNeg : im.isNeg = false) (hTr : im.traitId = tr)
    (hHdr : MatchErasedImplHeader im et sigma) :
    HasMatchingPosImpl P et tr := by
  let .intro hlt hget := wcArrGet?_spec hArr
  have him : implAt P imIdx = im := by
    dsimp only [implAt]
    simp only [Array.getD, hlt, dite_true] at hget |-
    exact hget
  have hea : wbApplyEArgs sigma (eraseArgs im.targs) = [] := by
    rw [hHdr.2.2]; rfl
  have hm : matchImplHeader im et tr [] = true :=
    wbMatchImplHeader_of_inst hNeg hTr sigma hHdr.1 hHdr.2.1 hea
  exact Exists.intro imIdx (And.intro hlt (by rw [him]; exact And.intro hNeg hm))

/-- Negative impl refutation: no type matching a negative impl satisfies `AutoValidGfp`. -/
theorem not_autoValidGfp_of_neg_impl {P : Prog} {tr : TraitId} {et : ErasedTy}
    (hNeg : HasMatchingNegImpl P et tr) :
    Not (AutoValidGfp P tr et) := by
  intro hGfp
  have h1 := (hGfp 1).2
  cases h1 with
  | prim _ hn _ | fnPtr _ _ hn _ | ref _ _ hn _ _ | rawPtr _ _ hn _ _
  | closureRef _ _ _ _ hn _ _ | adt _ _ _ _ hn _ _ | manualPos _ _ _ _ _ _ _ hn _ _ _
  | dynTrait _ _ _ hn _ _ => exact hn hNeg

/-- Finite-depth `!Send` payload refutation: any unoverridden ADT field chain
    reaching a negative-impl payload refutes `AutoValidGfp`. -/
theorem not_autoValidGfp_finite_depth_bad_payload {P : Prog} {tr : TraitId}
    {d : Nat} {et0 etBad : ErasedTy}
    (hChain : AdtFieldChain P tr d et0 etBad)
    (hNeg : HasMatchingNegImpl P etBad tr) :
    Not (AutoValidGfp P tr et0) := by
  induction hChain with
  | refl _ => exact not_autoValidGfp_of_neg_impl hNeg
  | @step _ id args a f _ ha hNoPos mf _ ih =>
    intro hGfp
    apply ih hNeg
    intro n
    have h1 := (hGfp (n + 1)).2
    cases h1 with
    | adt _ _ a' ha' _ _ hfs =>
      rw [ha] at ha'; cases ha'
      exact hfs f mf
    | manualPos _ imIdx im sig hi hneg htr _ hhdr _ _ =>
      exact False.elim (hNoPos (hasMatchingPosImpl_of_manual hi hneg htr hhdr))

/-- Combined negative auto-trait exclusion theorem. -/
theorem wall_c_no_neg_auto_cycle {P : Prog} {tr : TraitId} :
    (forall et, HasMatchingNegImpl P et tr -> Not (AutoValidGfp P tr et)) /\
    (forall d et0 etBad, AdtFieldChain P tr d et0 etBad ->
      HasMatchingNegImpl P etBad tr -> Not (AutoValidGfp P tr et0)) :=
  And.intro (fun _ hNeg => not_autoValidGfp_of_neg_impl hNeg)
    (fun _ _ _ hCh hNeg => not_autoValidGfp_finite_depth_bad_payload hCh hNeg)

private theorem not_autoValidAt_manual_cyclic {P : Prog} {tr : TraitId} {prev : ErasedTy -> Prop}
    {et : ErasedTy} (hOnlySelf : OnlySelfCyclicManualImpl P tr et) :
    forall x, AutoValidAt P tr prev x -> Not (x = et) := by
  intro x hv
  induction hv with
  | prim _ _ hp | fnPtr _ _ _ hp | ref _ _ _ hp _ | rawPtr _ _ _ hp _
  | closureRef _ _ _ _ _ hp _ | adt _ _ _ _ _ hp _ | dynTrait _ _ _ _ hp _ =>
    intro heq; subst heq; exact hp hOnlySelf.1
  | manualPos x0 imIdx im sig hi hneg htr _ hhdr _ _ ih =>
    intro heq; subst heq
    let .intro s (.intro ms heqs) := hOnlySelf.2 imIdx im sig hi hneg htr hhdr
    exact ih _ s ms rfl heqs

/-- Refutation of self-cyclic manual auto-trait impls (#149743 `MyCell`/`MyPin`). -/
theorem not_autoValidGfp_manual_cyclic {P : Prog} {tr : TraitId} {et : ErasedTy}
    (hOnlySelf : OnlySelfCyclicManualImpl P tr et) :
    Not (AutoValidGfp P tr et) :=
  fun hGfp => not_autoValidAt_manual_cyclic hOnlySelf et (hGfp 1).2 rfl

/-- Refutation of projection-masked recursive ADTs (#149743 `Weird<Identity>`). -/
theorem not_autoValidGfp_weird_proj {P : Prog} {tr : TraitId} {et : ErasedTy}
    (hWeird : WeirdProjAdt P tr et) :
    Not (AutoValidGfp P tr et) := by
  let .intro id (.intro args (.intro a (.intro f (.intro s (.intro tr' (.intro ta'
    (.intro aid' (.intro ga' (.intro heq (.intro ha (.intro hNoPos (.intro mf
      (.intro hproj hNoPosProj))))))))))))) := hWeird
  intro hGfp
  subst heq
  have h2 := (hGfp 2).2
  cases h2 with
  | adt _ _ a' ha' _ _ hfs =>
    rw [ha] at ha'; cases ha'
    have h1 := (hfs f mf).2
    rw [hproj] at h1
    cases h1 with
    | manualPos _ imIdx im sig hi hneg htr _ hhdr _ _ =>
      exact hNoPosProj (hasMatchingPosImpl_of_manual hi hneg htr hhdr)
  | manualPos _ imIdx im sig hi hneg htr _ hhdr _ _ =>
    exact hNoPos (hasMatchingPosImpl_of_manual hi hneg htr hhdr)

/-- Non-auto traits cannot satisfy `AutoValidGfp` (no productive coinductive steps). -/
theorem not_autoValidGfp_non_auto {P : Prog} {tr : TraitId} {et : ErasedTy}
    (hNotAuto : Not (AutoTraitEligible (traitAt P tr))) :
    Not (AutoValidGfp P tr et) :=
  fun hGfp => hNotAuto (hGfp 1).1

/-- Combined inductive/coinductive separation theorem. -/
theorem wall_c_inductive_coind_separation {P : Prog} {tr : TraitId} :
    (forall et, OnlySelfCyclicManualImpl P tr et -> Not (AutoValidGfp P tr et)) /\
    (forall et, WeirdProjAdt P tr et -> Not (AutoValidGfp P tr et)) /\
    (Not (AutoTraitEligible (traitAt P tr)) -> forall et, Not (AutoValidGfp P tr et)) :=
  And.intro (fun _ h => not_autoValidGfp_manual_cyclic h)
    (And.intro (fun _ h => not_autoValidGfp_weird_proj h)
      (fun h _ => not_autoValidGfp_non_auto h))

/-- Associated-type non-circularity (`C3a`): every non-shrinking edge has no return
    path, and every cycle edge strictly shrinks `Self` (`shrink = true`). -/
theorem assocDepAcyclic_no_nonshrink_cycle {P : Prog} (hAc : AssocDepAcyclic P) :
    forall src dst, AssocDepEdge P src dst false -> Not (AssocDepReach P dst src) :=
  hAc

theorem wall_c_no_cyclic_assoc_norm {P : Prog} (hAc : AssocDepAcyclic P) :
    (forall src dst, AssocDepEdge P src dst false -> Not (AssocDepReach P dst src)) /\
    (forall src dst sh, AssocDepEdge P src dst sh -> AssocDepReach P dst src -> sh = true) :=
  And.intro hAc fun src dst sh he hr => by
    cases sh with
    | true => rfl
    | false => exact False.elim (hAc src dst he hr)

/-- Item-bound self-exclusion (`C3b`): excludes every self and mutual-SCC item bound
    on non-`StrictSubterm` receivers while permitting `StrictSubterm` receivers. -/
theorem wall_c_no_item_bound_self_cycle (P : Prog) (im : ImplDef) (aid : AssocId) :
    NoSelfItemBoundElab P im aid
      (fun tr' aid' subj => itemBoundAllowedBool P im aid tr' aid' subj = true) /\
    (forall tr' aid' subj, StrictSubterm subj im.selfTy ->
      itemBoundAllowedBool P im aid tr' aid' subj = true) := by
  refine And.intro ?_ ?_
  . intro tr' aid' subj (.intro hNotSub hKey) hAllow
    dsimp only [itemBoundAllowedBool] at hAllow
    cases hst : strictSubtermBool subj im.selfTy with
    | true => exact hNotSub hst
    | false =>
      simp only [hst] at hAllow
      cases hKey with
      | inl heq =>
        have hbeq : beqAssocKey (tr', aid') (im.traitId, aid) = true :=
          (beqAssocKey_iff (tr', aid') (im.traitId, aid)).mpr (by rw [heq.1, heq.2])
        simp only [hbeq, wbOr, wbNot] at hAllow; exact nomatch hAllow
      | inr hreach =>
        have hdec : wcDecReach beqAssocKey (ibFullEdges P) (tr', aid') (im.traitId, aid) = true :=
          wcDecReach_complete beqAssocKey_iff hreach
        cases hbeq : beqAssocKey (tr', aid') (im.traitId, aid) <;>
          simp only [hbeq, hdec, wbOr, wbNot] at hAllow <;> exact nomatch hAllow
  . intro tr' aid' subj hSub
    dsimp only [itemBoundAllowedBool]
    have hst : strictSubtermBool subj im.selfTy = true := hSub
    simp only [hst]

/-- Opaque alias-bound non-circularity (`C3c`): excludes every opaque self-cycle,
    mutual opaque cycle, and mutual opaque/assoc cycle `O(oid) ->+ O(oid)`. -/
theorem wall_c_no_opaque_alias_cycle {P : Prog} (hAc : OpaqueDepAcyclic P) :
    OpaqueNoSelfCycle P /\
    (forall oid oid', oid < P.opaques.size -> (opaqAt P oid).isInline = false ->
      List.Mem (OpaqAssocNode.opaq oid, OpaqAssocNode.opaq oid') (opaqAssocGraph P) ->
      Not (GraphReach (opaqAssocGraph P) (OpaqAssocNode.opaq oid') (OpaqAssocNode.opaq oid))) /\
    (forall oid tr aid, oid < P.opaques.size -> (opaqAt P oid).isInline = false ->
      List.Mem (OpaqAssocNode.opaq oid, OpaqAssocNode.assoc tr aid) (opaqAssocGraph P) ->
      Not (GraphReach (opaqAssocGraph P) (OpaqAssocNode.assoc tr aid) (OpaqAssocNode.opaq oid))) :=
  And.intro (fun oid hlt hni (.intro v (.intro hm hr)) => hAc oid hlt hni v hm hr)
    (And.intro (fun oid oid' hlt hni hm => hAc oid hlt hni (.opaq oid') hm)
      (fun oid tr aid hlt hni hm => hAc oid hlt hni (.assoc tr aid) hm))

end MiniRustTy
