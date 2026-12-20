/-
  MiniRustTy.WallC.Sound
  End-to-end soundness of the zero-axiom computable Wall C checker
  (`checkProgWallC_zero_err`, `checkAutoTraitHygiene_sound`,
  `checkAssocDepAcyclic_sound`, `checkOpaqueDepAcyclic_sound`,
  `wall_c_checker_sound`) and lifting of Wall A's untouched `Soundness/*`
  theorems (`wallC_entails_sound`, `wallC_impl_anchor_invariance`,
  `wallC_preservation_and_progress`, `wallC_no_ex_falso`,
  `wallC_no_static_forgery`) to `wallCTraitSystem p`.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallC.Soundness
import MiniRustTy.WallC.Checker
import MiniRustTy.WallB.Sound

namespace MiniRustTy

/- 1. Fail-closed zero-fuel & erasure-invariance witnesses (`[]` axioms) -/
theorem checkProgWallC_zero_err (p : Prog) :
    checkProgWallC 0 p = .error .fuelExhausted := rfl

theorem wallCResolve_erasure (p : Prog) (G : Ctx) (D : Delta) (b : Bias)
    {t1 t2 : Ty} {tr : TraitId} {a1 a2 : List GenericArg}
    (ht : eraseTy t1 = eraseTy t2) (ha : eraseArgs a1 = eraseArgs a2) :
    wallCResolve p G D b t1 tr a1 = wallCResolve p G D b t2 tr a2 := by
  dsimp only [wallCResolve]
  rw [ht, ha]

/- 2. Soundness of static Wall C checks (`AutoTraitHygiene`, `AssocDepAcyclic`, `OpaqueDepAcyclic`) -/
private theorem wcMem_rangeList {start n x : Nat} (h1 : start <= x) (h2 : x < start + n) :
    List.Mem x (rangeList start n) := by
  induction n generalizing start with
  | zero => omega
  | succ k ih =>
    dsimp only [rangeList]
    cases Nat.eq_or_lt_of_le h1 with
    | inl heq => subst heq; exact List.Mem.head _
    | inr hlt => exact List.Mem.tail _ (ih hlt (by omega))

private theorem wcListEmpty_eq_nil {a : Type} : forall {xs : List a}, wcListEmpty xs = true -> xs = []
  | [], _ => rfl
  | _ :: _, h => nomatch h

private theorem autoTraitShapeBool_sound {td : TraitDef} (h : autoTraitShapeBool td = true) :
    AutoTraitShape td := by
  dsimp only [autoTraitShapeBool] at h
  let .intro h1 h2345 := wbAnd_true h
  let .intro h2 h345 := wbAnd_true h2345
  let .intro h3 h45 := wbAnd_true h345
  let .intro h4 h5 := wbAnd_true h45
  exact And.intro (Nat.eq_of_beq_eq_true h1)
    (And.intro (Nat.eq_of_beq_eq_true h2)
      (And.intro (wcListEmpty_eq_nil h3)
        (And.intro (wcListEmpty_eq_nil h4) (wcListEmpty_eq_nil h5))))

theorem checkAutoTraitHygiene_sound {p : Prog} (h : checkAutoTraitHygiene p = true) :
    AutoTraitHygiene p := by
  intro tid hlt hAuto
  have hm : List.Mem tid (rangeList 0 p.traits.size) :=
    wcMem_rangeList (Nat.zero_le tid) (by rw [Nat.zero_add]; exact hlt)
  have h1 := wbAll_true h tid hm
  dsimp only at h1
  rw [hAuto] at h1
  exact autoTraitShapeBool_sound h1

theorem checkAssocDepAcyclic_sound {p : Prog} (h : checkAssocDepAcyclic p = true) :
    AssocDepAcyclic p := by
  intro src dst he
  have h1 := wbAll_true h (src, (dst, false)) he
  dsimp only at h1
  have hf : wcDecReach beqAssocKey (assocFullEdges p) dst src = false := by
    cases hb : wcDecReach beqAssocKey (assocFullEdges p) dst src with
    | false => rfl
    | true => rw [hb] at h1; exact nomatch h1
  exact (wcDecReach_false_iff beqAssocKey_iff (assocFullEdges p) dst src).mp hf

theorem checkOpaqueDepAcyclic_sound {p : Prog} (h : checkOpaqueDepAcyclic p = true) :
    OpaqueDepAcyclic p := by
  intro oid hlt hni v hm
  have h1 := wbAll_true h (OpaqAssocNode.opaq oid, v) hm
  dsimp only at h1
  have hcond : wbAnd (Nat.blt oid p.opaques.size) (wbNot (opaqAt p oid).isInline) = true := by
    rw [Nat.blt_eq.mpr hlt, hni]; rfl
  simp only [hcond] at h1
  have hf : wcDecReach beqOpaqAssocNode (opaqAssocGraph p) v (OpaqAssocNode.opaq oid) = false := by
    cases hb : wcDecReach beqOpaqAssocNode (opaqAssocGraph p) v (OpaqAssocNode.opaq oid) with
    | false => rfl
    | true => rw [hb] at h1; exact nomatch h1
  exact (wcDecReach_false_iff beqOpaqAssocNode_iff (opaqAssocGraph p) v (OpaqAssocNode.opaq oid)).mp hf

/- 3. Headline Wall C checker soundness (`wall_c_checker_sound`) -/
theorem wall_c_checker_sound (fuel : Nat) (p : Prog) (h : checkProgWallC fuel p = .ok ()) :
    WallCStaticOk p /\ CoherentWallBProg p := by
  cases fuel with
  | zero => exact nomatch h
  | succ f =>
    dsimp only [checkProgWallC] at h
    cases hok : (checkProgWallCDetailed (f + 1) p).ok with
    | false =>
      simp only [hok] at h
      cases hfe : (checkProgWallCDetailed (f + 1) p).fuelExhausted with
      | true => simp only [hfe] at h; exact nomatch h
      | false =>
        simp only [hfe] at h
        cases hre : (checkProgWallCDetailed (f + 1) p).reason <;>
          simp only [hre] at h <;> exact nomatch h
    | true =>
      dsimp only [checkProgWallCDetailed] at hok
      have k3pos : forall k : K3, K3.collapse .pos k = true -> k = .t := by
        intro k hk; cases k <;> first | rfl | cases hk
      have hfin := k3pos _ hok
      let .intro h6 _ := engCheckObsWith_t _ _ _ _ _ _ _ _ _ hfin
      let .intro h5 _ := engCheckArr_t _ _ _ _ _ _ _ h6
      let .intro h4 _ := engCheckArr_t _ _ _ _ _ _ _ h5
      let .intro h3 _ := engCheckArr_t _ _ _ _ _ _ _ h4
      let .intro h2 _ := engCheckArr_t _ _ _ _ _ _ _ h3
      let .intro h1 _ := engCheckArr_t _ _ _ _ _ _ _ h2
      let .intro hCohAll _ := engCheckArr_t _ _ _ _ _ _ _ h1
      let .intro hOpaqAll hWB := engKAnd_t hCohAll
      let .intro hAssocAll hOpaq := engKAnd_t hOpaqAll
      let .intro hHyg hAssoc := engKAnd_t hAssocAll
      exact And.intro
        (And.intro (checkAutoTraitHygiene_sound (engKBool_t hHyg))
          (And.intro (checkAssocDepAcyclic_sound (engKBool_t hAssoc))
            (checkOpaqueDepAcyclic_sound (engKBool_t hOpaq))))
        (checkWallBCoherence_sound hWB)

/- 4. End-to-end Wall A + B + C lifted soundness theorems (ZERO edits to Soundness/*) -/
theorem wallC_entails_sound {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
    {G : Ctx} {D : Delta} {q : Pred}
    (hChk : checkProgWallC fuel p = .ok ())
    (hPC : ProgClosed p (wallCTraitSystem p)) (hF : CtxFresh G)
    (hDcl : listAll (fun c => predClosed G.nextFresh c 0) D) (hqcl : predClosed G.nextFresh q 0)
    (hE : Entails p (wallCTraitSystem p) r G D .soundness q) (rho : Val M)
    (hCtx : SatCtx M G rho) (hProg : SatProg p (wallCTraitSystem p) M rho)
    (hD : SatDelta p (wallCTraitSystem p) M rho D) :
    WallCStaticOk p /\ CoherentWallBProg p /\
    SatPred p (wallCTraitSystem p) M rho q :=
  let hS := wall_c_checker_sound fuel p hChk
  And.intro hS.1 (And.intro hS.2 (entails_sound hPC hF hDcl hqcl hE rho hCtx hProg hD))

theorem wallC_impl_anchor_invariance {fuel : Nat} {p : Prog} {G : Ctx} {D : Delta} {t1 t2 : Ty}
    (hChk : checkProgWallC fuel p = .ok ())
    (hSameHead : eraseTy t1 = eraseTy t2) :
    WallCStaticOk p /\ CoherentWallBProg p /\ ImplAnchor p (wallCTraitSystem p) G D t1 t2 :=
  let hS := wall_c_checker_sound fuel p hChk
  And.intro hS.1 (And.intro hS.2 (implAnchor_of_erased (wallCTraitSystem p) hSameHead))

theorem wallC_preservation_and_progress {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
    {G : Ctx} {D : Delta} {retTy : Ty} {L L' : LocalEnv} {s : Stmt}
    {rho : Val M} {now : M.Carrier} {st : Store M}
    (hChk : checkProgWallC fuel p = .ok ())
    (hV : ValidProg p (wallCTraitSystem p))
    (hCtx : SatCtx M G rho) (hD : SatDelta p (wallCTraitSystem p) M rho D)
    (hStmt : CheckStmt p (wallCTraitSystem p) r G D retTy L s L')
    (hWf : StoreWf p (wallCTraitSystem p) M rho now st L) :
    WallCStaticOk p /\ CoherentWallBProg p /\
    (forall st', Step p (wallCTraitSystem p) st s = .stepped st' ->
      StoreWf p (wallCTraitSystem p) M rho now st' L') /\
    (forall reason, Not (Step p (wallCTraitSystem p) st s = .stuck reason)) :=
  let hS := wall_c_checker_sound fuel p hChk
  And.intro hS.1 (And.intro hS.2 (And.intro
    (fun _ hStep => preservation hV hCtx hD hStmt hWf hStep)
    (progress_erased hV hCtx hD hStmt hWf)))

theorem wallC_no_ex_falso {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {b : Bias} (t : TyVarId)
    (hChk : checkProgWallC fuel p = .ok ()) :
    WallCStaticOk p /\ CoherentWallBProg p /\
    Not (Entails p (wallCTraitSystem p) r G
      [Pred.forAll (.mk 1 []) (Pred.outlivesTy (.tvar (t + 1)) (.bvar 0))] b
      (Pred.outlivesTy (.tvar t) .static)) :=
  let hS := wall_c_checker_sound fuel p hChk
  And.intro hS.1 (And.intro hS.2 (no_ex_falso t))

theorem wallC_no_static_forgery {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {D : Delta}
    {a : LtId} {t : Ty}
    (hChk : checkProgWallC fuel p = .ok ())
    (hSub : SubTy p (wallCTraitSystem p) r G D .pos (.ref (.fvar a) .imm t) (.ref .static .imm t)) :
    WallCStaticOk p /\ CoherentWallBProg p /\
    forall (M : Poset) (rho : Val M),
      SatCtx M G rho -> SatDelta p (wallCTraitSystem p) M rho D -> rho.lt a = M.top :=
  let hS := wall_c_checker_sound fuel p hChk
  And.intro hS.1 (And.intro hS.2 (no_static_forgery hSub))

end MiniRustTy
