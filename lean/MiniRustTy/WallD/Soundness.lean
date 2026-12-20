/-
  MiniRustTy.WallD.Soundness
  Headline Wall D Borrowck CFG & Polonius soundness theorems:
  - `initCfgState_rel`
  - `wall_d_cfg_preservation`
  - `wall_d_cfg_progress`
  - `wall_d_cfg_multi_step_safe`
  - `wall_d_checker_sound`
  - `wall_d_end_to_end_safe`
  - `wall_d_two_phase_no_alias`
  - `wall_d_place_mention_no_uninit_deref`
  - `wall_d_polonius_no_escaped_loan`
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.SoundnessCall

namespace MiniRustTy.WallD

/- List indexing helpers for `stepCfg` -/

theorem wdGetOpt_lt {a : Type} (xs : List a) (i : Nat) (x : a)
    (h : wdGetOpt xs i = some x) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases h
  | cons y r ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (ih j h)

theorem wdGetOpt_none_le {a : Type} (xs : List a) (i : Nat)
    (h : wdGetOpt xs i = none) : xs.length <= i := by
  induction xs generalizing i with
  | nil => exact Nat.zero_le _
  | cons y r ih =>
    cases i with
    | zero => cases h
    | succ j => exact Nat.succ_le_succ (ih j h)

theorem list_drop_of_wdGetOpt {a : Type} (xs : List a) (i : Nat) (x : a)
    (h : wdGetOpt xs i = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases h
  | cons y r ih =>
    cases i with
    | zero => cases h; rfl
    | succ j => exact ih j h

/- Initial concrete state simulation -/

theorem initCfgState_rel (cfg : CfgProg) (ann : CfgAnalysis)
    (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
    (hValid : ValidAnalysis cfg ann) :
    StateRel cfg ann (initCfgState cfg initEnv oracle) := by
  have hU := verifyAnalysis_unpack cfg ann hValid
  have hReach : memNat cfg.entry ann.reachable = true :=
    ((wdAnd_true _ _).mp hU.2.1).1
  have hLe : absLe (initAbsState cfg) (blockEntryAt cfg ann cfg.entry) = true := hU.2.2.2.2.2.1
  have hP0 : PointRel cfg (initAbsState cfg) (liveAt cfg ann cfg.entry 0)
      (initCfgState cfg initEnv oracle) := by
    refine And.intro (by unfold initCfgState initEmptyMap; exact wdReplicate_length _ _)
      (And.intro (by unfold initCfgState initEmptyMap; exact wdReplicate_length _ _)
        (And.intro (by unfold initCfgState initReflMap; rw [wdMap_length, wdRange_length])
          (And.intro (subsetNat_refl _) (And.intro (fun _ hc => by cases hc)
            (And.intro ((subsetMap_iff _ _).mpr (And.intro rfl fun _ _ => subsetNat_refl _))
              (And.intro ((subsetMap_iff _ _).mpr (And.intro rfl fun _ _ => subsetNat_refl _))
                (And.intro (fun _ hc => by cases hc)
                  (And.intro (fun _ _ _ hc => by cases hc)
                    (And.intro (fun _ hc => by cases hc)
                      (And.intro (fun _ _ _ hc => by cases hc)
                        (And.intro (fun x t hx ht => ?_)
                          (And.intro (fun _ ht => by cases ht) (fun _ _ hc => by cases hc)))))))))))))
    unfold initCfgState initEmptyMap getMapSet at ht
    have hGet : wdGetD (wdReplicate cfg.locals.length ([] : NatSet)) x [] = [] := by
      have hAux : forall (n k : Nat), wdGetD (wdReplicate n ([] : NatSet)) k [] = [] := by
        intro n; induction n with
        | zero => intro k; rfl
        | succ m ih => intro k; cases k with | zero => rfl | succ j => exact ih j
      exact hAux cfg.locals.length x
    rw [hGet] at ht
    cases ht
  have hP := pointRel_absLe_mono hP0 hLe (subsetNat_refl _)
  exact pointRel_to_stateRel cfg ann (initCfgState cfg initEnv oracle) rfl hReach (Nat.zero_le _) hP

/- Core single-step safety + preservation lemma -/

theorem stepCfg_safe_and_preserves (cfg : CfgProg) (ann : CfgAnalysis) (st : CfgState)
    (hValid : ValidAnalysis cfg ann) (hRel : StateRel cfg ann st) :
    stepCfg cfg st = .halted \/
    Exists fun st' => stepCfg cfg st = .stepped st' /\ StateRel cfg ann st' := by
  have hU := verifyAnalysis_unpack cfg ann hValid
  let .intro hHalt hR1 := stateRel_to_pointRel cfg ann st hRel
  let .intro hReach hR2 := hR1
  let .intro hIdxLe hP := hR2
  have hBbLt : st.bb < cfg.blocks.length := wfCfg_reach_lt cfg ann st.bb hValid hReach
  have hVBlk : verifyBlock cfg ann st.bb = .ok () := hU.2.2.2.2.2.2 st.bb hReach
  unfold verifyBlock at hVBlk
  dsimp only [] at hVBlk
  cases hLenMap : wdAnd (wdEqNat (blockEntryAt cfg ann st.bb).originLoans.length cfg.origins.length)
                        (wdEqNat (blockEntryAt cfg ann st.bb).originReach.length cfg.origins.length) with
  | false => rw [hLenMap] at hVBlk; cases hVBlk
  | true =>
    simp only [hLenMap] at hVBlk
    cases hGateIn : checkOriginGate cfg ann.univ (blockEntryAt cfg ann st.bb) with
    | error _ => simp only [hGateIn] at hVBlk; cases hVBlk
    | ok u0 =>
      cases u0; simp only [hGateIn] at hVBlk
      cases hStmts : checkStmtsAbs cfg ann.univ (liveTerm ann.liveEntry (blockAt cfg st.bb).term)
          (blockEntryAt cfg ann st.bb) (blockAt cfg st.bb).stmts with
      | error _ => simp only [hStmts] at hVBlk; cases hVBlk
      | ok sEnd =>
        simp only [hStmts] at hVBlk
        cases hTermChk : checkTermAbs cfg ann.univ ann.liveEntry sEnd (blockAt cfg st.bb).term with
        | error _ => simp only [hTermChk] at hVBlk; cases hVBlk
        | ok sTerm =>
          simp only [hTermChk] at hVBlk
          cases hSuccLe : wdAll (fun succ => absLe sEnd (blockEntryAt cfg ann succ))
              (termSuccs (blockAt cfg st.bb).term) with
          | false => simp only [hSuccLe] at hVBlk; cases hVBlk
          | true =>
            simp only [stepCfg, hHalt]
            cases hGet : wdGetOpt (blockAt cfg st.bb).stmts st.stmtIdx with
            | some stmt =>
              simp only []
              have hWfStmt := wfCfg_block_stmt cfg st.bb st.stmtIdx stmt hU.1 hBbLt hGet
              have hChkAt := checkStmtsAbs_at cfg ann.univ (liveTerm ann.liveEntry (blockAt cfg st.bb).term)
                (blockEntryAt cfg ann st.bb) sEnd (blockAt cfg st.bb).stmts hStmts st.stmtIdx stmt hGet
              have hDrop := list_drop_of_wdGetOpt (blockAt cfg st.bb).stmts st.stmtIdx stmt hGet
              have hLiveEq : liveAt cfg ann st.bb st.stmtIdx =
                  liveStmtBefore cfg stmt (liveAt cfg ann st.bb (st.stmtIdx + 1)) := by
                unfold liveAt
                rw [hDrop]
                rfl
              rw [hLiveEq] at hP
              let .intro st1 hStep1 := stepStmtConcrete_sound hValid hWfStmt hP hChkAt
              let .intro hStepEq hS1 := hStep1
              let .intro hHalt1 hS2 := hS1
              let .intro hBb1 hS3 := hS2
              let .intro hIdx1 hP1 := hS3
              simp only [hStepEq]
              refine Or.inr (Exists.intro { st1 with stmtIdx := st.stmtIdx + 1, stepCount := st.stepCount + 1 }
                (And.intro rfl ?_))
              have hHaltNext : ({ st1 with stmtIdx := st.stmtIdx + 1, stepCount := st.stepCount + 1 }).halted = false :=
                Eq.trans hHalt1 hHalt
              have hReachNext : memNat ({ st1 with stmtIdx := st.stmtIdx + 1, stepCount := st.stepCount + 1 }).bb ann.reachable = true := by
                change memNat st1.bb ann.reachable = true
                rw [hBb1]; exact hReach
              have hIdxNext : st.stmtIdx + 1 <= (blockAt cfg st1.bb).stmts.length := by
                rw [hBb1]; exact wdGetOpt_lt _ _ _ hGet
              have hPNext : PointRel cfg (absAt cfg ann st1.bb (st.stmtIdx + 1))
                  (liveAt cfg ann st1.bb (st.stmtIdx + 1))
                  { st1 with stmtIdx := st.stmtIdx + 1, stepCount := st.stepCount + 1 } := by
                rw [hBb1]; exact hP1
              exact pointRel_to_stateRel cfg ann _ hHaltNext hReachNext hIdxNext hPNext
            | none =>
              simp only []
              have hGe := wdGetOpt_none_le (blockAt cfg st.bb).stmts st.stmtIdx hGet
              have hEqLen : st.stmtIdx = (blockAt cfg st.bb).stmts.length := Nat.le_antisymm hIdxLe hGe
              have hAbsEnd : absAt cfg ann st.bb st.stmtIdx = sEnd := by
                unfold absAt
                rw [hEqLen, List.take_length]
                exact (checkStmtsAbs_eq_foldl cfg ann.univ (liveTerm ann.liveEntry (blockAt cfg st.bb).term)
                  (blockEntryAt cfg ann st.bb) sEnd (blockAt cfg st.bb).stmts hStmts).symm
              have hLiveEnd : liveAt cfg ann st.bb st.stmtIdx = liveTerm ann.liveEntry (blockAt cfg st.bb).term := by
                unfold liveAt
                rw [hEqLen, List.drop_length]
                rfl
              rw [hAbsEnd, hLiveEnd] at hP
              exact stepTermConcrete_sound hValid hReach hHalt hP hTermChk hSuccLe

/- Headline Wall D soundness theorems -/

theorem wall_d_cfg_preservation (cfg : CfgProg) (ann : CfgAnalysis) (st st' : CfgState)
    (hValid : ValidAnalysis cfg ann) (hRel : StateRel cfg ann st)
    (hStep : stepCfg cfg st = .stepped st') :
    StateRel cfg ann st' := by
  cases stepCfg_safe_and_preserves cfg ann st hValid hRel with
  | inl hH => rw [hH] at hStep; cases hStep
  | inr hex =>
    let .intro st1 h1 := hex
    rw [h1.1] at hStep
    cases hStep
    exact h1.2

theorem wall_d_cfg_progress (cfg : CfgProg) (ann : CfgAnalysis) (st : CfgState) (reason : StuckReason)
    (hValid : ValidAnalysis cfg ann) (hRel : StateRel cfg ann st) :
    Not (stepCfg cfg st = .stuck reason) := by
  intro hStuck
  cases stepCfg_safe_and_preserves cfg ann st hValid hRel with
  | inl hH => rw [hH] at hStuck; cases hStuck
  | inr hex =>
    let .intro _ h1 := hex
    rw [h1.1] at hStuck; cases hStuck

theorem runSteps_safe_from_rel (cfg : CfgProg) (ann : CfgAnalysis)
    (n : Nat) (st : CfgState) (reason : StuckReason)
    (hValid : ValidAnalysis cfg ann) (hRel : StateRel cfg ann st) :
    Not (runSteps cfg n st = .stuck reason) := by
  induction n generalizing st with
  | zero =>
    intro hStuck
    unfold runSteps at hStuck
    rw [hRel.1] at hStuck
    cases hStuck
  | succ k ih =>
    intro hStuck
    unfold runSteps at hStuck
    rw [hRel.1] at hStuck
    cases stepCfg_safe_and_preserves cfg ann st hValid hRel with
    | inl hH => rw [hH] at hStuck; cases hStuck
    | inr hex =>
      let .intro st' h1 := hex
      rw [h1.1] at hStuck
      exact ih st' h1.2 hStuck

theorem wall_d_cfg_multi_step_safe (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
    (n : Nat) (reason : StuckReason) (hValid : ValidCfgProg cfg) :
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck reason) := by
  let .intro ann hAnn := hValid
  exact runSteps_safe_from_rel cfg ann n (initCfgState cfg initEnv oracle) reason
    hAnn (initCfgState_rel cfg ann initEnv oracle hAnn)

theorem wall_d_checker_sound (fuel : Nat) (cfg : CfgProg)
    (hOk : checkCfgProg fuel cfg = .ok ()) :
    ValidCfgProg cfg := by
  cases fuel with
  | zero => cases hOk
  | succ f =>
    simp only [checkCfgProg] at hOk
    cases hAn : analyzeCfgFuel (f + 1) cfg with
    | error _ => rw [hAn] at hOk; cases hOk
    | ok res =>
      cases res with | mk ann rem =>
      rw [hAn] at hOk
      exact Exists.intro ann hOk

theorem wall_d_end_to_end_safe (fuel : Nat) (cfg : CfgProg)
    (initEnv : LocalId -> Nat) (oracle : Nat -> Nat) (n : Nat) (reason : StuckReason)
    (hOk : checkCfgProg fuel cfg = .ok ()) :
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck reason) :=
  wall_d_cfg_multi_step_safe cfg initEnv oracle n reason (wall_d_checker_sound fuel cfg hOk)

theorem wall_d_two_phase_no_alias (fuel : Nat) (cfg : CfgProg)
    (initEnv : LocalId -> Nat) (oracle : Nat -> Nat) (n : Nat)
    (hOk : checkCfgProg fuel cfg = .ok ()) :
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .aliasingMut) :=
  wall_d_end_to_end_safe fuel cfg initEnv oracle n .aliasingMut hOk

theorem wall_d_place_mention_no_uninit_deref (fuel : Nat) (cfg : CfgProg)
    (initEnv : LocalId -> Nat) (oracle : Nat -> Nat) (n : Nat)
    (hOk : checkCfgProg fuel cfg = .ok ()) :
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .uninitDeref) :=
  wall_d_end_to_end_safe fuel cfg initEnv oracle n .uninitDeref hOk

theorem wall_d_polonius_no_escaped_loan (fuel : Nat) (cfg : CfgProg)
    (initEnv : LocalId -> Nat) (oracle : Nat -> Nat) (n : Nat)
    (hOk : checkCfgProg fuel cfg = .ok ()) :
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .danglingOrigin) /\
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .useAfterFree) :=
  And.intro
    (wall_d_end_to_end_safe fuel cfg initEnv oracle n .danglingOrigin hOk)
    (wall_d_end_to_end_safe fuel cfg initEnv oracle n .useAfterFree hOk)

end MiniRustTy.WallD
