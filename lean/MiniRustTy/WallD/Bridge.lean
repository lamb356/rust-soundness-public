/-
  MiniRustTy.WallD.Bridge
  Adversarial Spec-Pin bridge: proves by definitional equality (`rfl`) and
  direct instantiation that every headline Wall D theorem in `WallD.Place`,
  `WallD.Polonius`, and `WallD.Soundness` matches its standalone
  `WallD.Guarantee` specification.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.Guarantee
import MiniRustTy.WallD.Soundness

namespace MiniRustTy.WallD.Bridge

open MiniRustTy.WallD
open MiniRustTy.WallD.Guarantee

theorem pin_checkCfgProg_zero_err :
    checkCfgProg_zero_err_spec =
      (forall (cfg : CfgProg), checkCfgProg 0 cfg = .error .fuelExhausted) := rfl

theorem pin_placeOverlaps_refl :
    placeOverlaps_refl_spec =
      (forall (p : Place), placeOverlaps p p = true) := rfl

theorem pin_placeOverlaps_symm :
    placeOverlaps_symm_spec =
      (forall (p1 p2 : Place), placeOverlaps p1 p2 = placeOverlaps p2 p1) := rfl

theorem pin_wall_d_place_overlap_sound :
    wall_d_place_overlap_sound_spec =
      (forall (env : LocalId -> Nat) (p1 p2 : Place) (addr : ConcreteAddr),
        MatchesConcrete env p1 addr ->
        MatchesConcrete env p2 addr ->
        placeOverlaps p1 p2 = true) := rfl

theorem pin_wall_d_cfg_preservation :
    wall_d_cfg_preservation_spec =
      (forall (cfg : CfgProg) (ann : CfgAnalysis) (st st' : CfgState),
        ValidAnalysis cfg ann ->
        StateRel cfg ann st ->
        stepCfg cfg st = .stepped st' ->
        StateRel cfg ann st') := rfl

theorem pin_wall_d_cfg_progress :
    wall_d_cfg_progress_spec =
      (forall (cfg : CfgProg) (ann : CfgAnalysis) (st : CfgState) (reason : StuckReason),
        ValidAnalysis cfg ann ->
        StateRel cfg ann st ->
        Not (stepCfg cfg st = .stuck reason)) := rfl

theorem pin_wall_d_cfg_multi_step_safe :
    wall_d_cfg_multi_step_safe_spec =
      (forall (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
        (n : Nat) (reason : StuckReason),
        ValidCfgProg cfg ->
        Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck reason)) := rfl

theorem pin_wall_d_checker_sound :
    wall_d_checker_sound_spec =
      (forall (fuel : Nat) (cfg : CfgProg),
        checkCfgProg fuel cfg = .ok () ->
        ValidCfgProg cfg) := rfl

theorem pin_wall_d_end_to_end_safe :
    wall_d_end_to_end_safe_spec =
      (forall (fuel : Nat) (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
        (n : Nat) (reason : StuckReason),
        checkCfgProg fuel cfg = .ok () ->
        Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck reason)) := rfl

theorem pin_wall_d_two_phase_no_alias :
    wall_d_two_phase_no_alias_spec =
      (forall (fuel : Nat) (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
        (n : Nat),
        checkCfgProg fuel cfg = .ok () ->
        Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .aliasingMut)) := rfl

theorem pin_wall_d_place_mention_no_uninit_deref :
    wall_d_place_mention_no_uninit_deref_spec =
      (forall (fuel : Nat) (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
        (n : Nat),
        checkCfgProg fuel cfg = .ok () ->
        Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .uninitDeref)) := rfl

theorem pin_wall_d_polonius_no_escaped_loan :
    wall_d_polonius_no_escaped_loan_spec =
      (forall (fuel : Nat) (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
        (n : Nat),
        checkCfgProg fuel cfg = .ok () ->
        Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .danglingOrigin) /\
        Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .useAfterFree)) := rfl

theorem bridge_checkCfgProg_zero_err : checkCfgProg_zero_err_spec :=
  @checkCfgProg_zero_err

theorem bridge_placeOverlaps_refl : placeOverlaps_refl_spec :=
  @placeOverlaps_refl

theorem bridge_placeOverlaps_symm : placeOverlaps_symm_spec :=
  @placeOverlaps_symm

theorem bridge_wall_d_place_overlap_sound : wall_d_place_overlap_sound_spec :=
  @wall_d_place_overlap_sound

theorem bridge_wall_d_cfg_preservation : wall_d_cfg_preservation_spec :=
  @wall_d_cfg_preservation

theorem bridge_wall_d_cfg_progress : wall_d_cfg_progress_spec :=
  @wall_d_cfg_progress

theorem bridge_wall_d_cfg_multi_step_safe : wall_d_cfg_multi_step_safe_spec :=
  @wall_d_cfg_multi_step_safe

theorem bridge_wall_d_checker_sound : wall_d_checker_sound_spec :=
  @wall_d_checker_sound

theorem bridge_wall_d_end_to_end_safe : wall_d_end_to_end_safe_spec :=
  @wall_d_end_to_end_safe

theorem bridge_wall_d_two_phase_no_alias : wall_d_two_phase_no_alias_spec :=
  @wall_d_two_phase_no_alias

theorem bridge_wall_d_place_mention_no_uninit_deref : wall_d_place_mention_no_uninit_deref_spec :=
  @wall_d_place_mention_no_uninit_deref

theorem bridge_wall_d_polonius_no_escaped_loan : wall_d_polonius_no_escaped_loan_spec :=
  @wall_d_polonius_no_escaped_loan

end MiniRustTy.WallD.Bridge
