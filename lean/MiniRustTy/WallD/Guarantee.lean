/-
  MiniRustTy.WallD.Guarantee
  Standalone zero-proof-import adversarial Spec-Lock firewall for all
  MiniRustTy Wall D headline theorems.
  Imports ONLY WallD.Cfg, WallD.Place, WallD.Polonius, WallD.Semantics
  (ZERO direct or transitive imports of WallD.Soundness*, WallD.SetLemmas,
   WallC.*, WallB.*, Checker.Sound*, or Soundness.*).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.Cfg
import MiniRustTy.WallD.Place
import MiniRustTy.WallD.Polonius
import MiniRustTy.WallD.Semantics

namespace MiniRustTy.WallD.Guarantee

open MiniRustTy.WallD

def checkCfgProg_zero_err_spec : Prop :=
  forall (cfg : CfgProg), checkCfgProg 0 cfg = .error .fuelExhausted

def placeOverlaps_refl_spec : Prop :=
  forall (p : Place), placeOverlaps p p = true

def placeOverlaps_symm_spec : Prop :=
  forall (p1 p2 : Place), placeOverlaps p1 p2 = placeOverlaps p2 p1

def wall_d_place_overlap_sound_spec : Prop :=
  forall (env : LocalId -> Nat) (p1 p2 : Place) (addr : ConcreteAddr),
    MatchesConcrete env p1 addr ->
    MatchesConcrete env p2 addr ->
    placeOverlaps p1 p2 = true

def wall_d_cfg_preservation_spec : Prop :=
  forall (cfg : CfgProg) (ann : CfgAnalysis) (st st' : CfgState),
    ValidAnalysis cfg ann ->
    StateRel cfg ann st ->
    stepCfg cfg st = .stepped st' ->
    StateRel cfg ann st'

def wall_d_cfg_progress_spec : Prop :=
  forall (cfg : CfgProg) (ann : CfgAnalysis) (st : CfgState) (reason : StuckReason),
    ValidAnalysis cfg ann ->
    StateRel cfg ann st ->
    Not (stepCfg cfg st = .stuck reason)

def wall_d_cfg_multi_step_safe_spec : Prop :=
  forall (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
    (n : Nat) (reason : StuckReason),
    ValidCfgProg cfg ->
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck reason)

def wall_d_checker_sound_spec : Prop :=
  forall (fuel : Nat) (cfg : CfgProg),
    checkCfgProg fuel cfg = .ok () ->
    ValidCfgProg cfg

def wall_d_end_to_end_safe_spec : Prop :=
  forall (fuel : Nat) (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
    (n : Nat) (reason : StuckReason),
    checkCfgProg fuel cfg = .ok () ->
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck reason)

def wall_d_two_phase_no_alias_spec : Prop :=
  forall (fuel : Nat) (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
    (n : Nat),
    checkCfgProg fuel cfg = .ok () ->
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .aliasingMut)

def wall_d_place_mention_no_uninit_deref_spec : Prop :=
  forall (fuel : Nat) (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
    (n : Nat),
    checkCfgProg fuel cfg = .ok () ->
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .uninitDeref)

def wall_d_polonius_no_escaped_loan_spec : Prop :=
  forall (fuel : Nat) (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat)
    (n : Nat),
    checkCfgProg fuel cfg = .ok () ->
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .danglingOrigin) /\
    Not (runSteps cfg n (initCfgState cfg initEnv oracle) = .stuck .useAfterFree)

end MiniRustTy.WallD.Guarantee
