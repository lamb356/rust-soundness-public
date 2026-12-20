/-
  MiniRustTy.SpecAudit
  Axiom audit and thin kernel regression witnesses (W2 Blueprint section 6).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
  Avoids kernel-reducing SHA-256 or large decide/Finset.range tables.
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.Variance
import MiniRustTy.TraitSystem
import MiniRustTy.Rules
import MiniRustTy.Semantics
import MiniRustTy.Soundness.Anchor
import MiniRustTy.Soundness.NonVacuity
import MiniRustTy.Soundness.Retag
import MiniRustTy.Soundness.Preservation
import MiniRustTy.Soundness.Progress
import MiniRustTy.Checker.Sha256
import MiniRustTy.Checker.Json
import MiniRustTy.Checker.Engine
import MiniRustTy.Checker.Sound
import MiniRustTy.WallB.Bridge
import MiniRustTy.WallC.Bridge
import MiniRustTy.WallD.Bridge

namespace MiniRustTy.SpecAudit

open MiniRustTy
open MiniRustTy.Checker

/- Thin regression witnesses (structural rfl only) -/

-- K3 polarity-aware cutoff collapse (fail-closed positive, conservative negative)
theorem witness_k3_pos_unknown : K3.collapse .pos .unknown = false := rfl
theorem witness_k3_neg_unknown : K3.collapse .neg .unknown = true := rfl
theorem witness_k3_pos_t : K3.collapse .pos .t = true := rfl
theorem witness_k3_neg_f : K3.collapse .neg .f = false := rfl

-- TwoChain has strict top > false (no bottom assumed in Poset)
theorem witness_twochain_gt : TwoChain.gt true false := TwoChain.top_gt_false

-- Decidable poset reachability (transitive, irreflexive when disconnected)
theorem witness_decReach_trans : decReach 3 [(0, 1), (1, 2)] 0 2 = true := rfl
theorem witness_decReach_no_rev : decReach 3 [(0, 1), (1, 2)] 2 0 = false := rfl

-- Variance lattice & raw-pointer transform
theorem witness_var_glb_cov_contra : Variance.glb .cov .contra = .inv := rfl
theorem witness_var_xform_contra_contra : Variance.xform .contra .contra = .cov := rfl

-- Erasure drops lifetimes and preserves erased head
theorem witness_erase_ref :
    eraseTy (.ref (.fvar 7) .imm (.prim .i32)) =
    eraseTy (.ref .static .imm (.prim .i32)) := rfl

-- Locally-nameless opening: inner bvar untouched, outer bvar opened at depth k
theorem witness_open_inner : openLtAtLt 1 [.fvar 9] (.bvar 0) = .bvar 0 := rfl
theorem witness_open_outer : openLtAtLt 1 [.fvar 9] (.bvar 1) = .fvar 9 := rfl

-- Bitwise 32-bit helpers (tiny single-word rfl)
theorem witness_natXor32 : Sha256.natXor32 0x5a 0x3c = 0x66 := rfl
theorem witness_natAnd32 : Sha256.natAnd32 0x5a 0x3c = 0x18 := rfl
theorem witness_natOr32  : Sha256.natOr32  0x5a 0x3c = 0x7e := rfl

-- Fail-closed fuel = 0 witness
theorem witness_checkProg_zero (p : Prog) : checkProg 0 p = .error .fuelExhausted := rfl
theorem witness_checkProgWallB_zero (p : Prog) : checkProgWallB 0 p = .error .fuelExhausted := rfl
theorem witness_checkProgWallC_zero (p : Prog) : checkProgWallC 0 p = .error .fuelExhausted := rfl
theorem witness_checkCfgProg_zero (cfg : WallD.CfgProg) : WallD.checkCfgProg 0 cfg = .error .fuelExhausted := rfl

end MiniRustTy.SpecAudit

/- All 8 headline theorems + companion & checker axiom audit -/
#print axioms MiniRustTy.entails_sound
#print axioms MiniRustTy.no_ex_falso
#print axioms MiniRustTy.no_ex_falso_impossible
#print axioms MiniRustTy.no_static_forgery
#print axioms MiniRustTy.impl_anchor_invariance
#print axioms MiniRustTy.impl_anchor_of_valid_erased
#print axioms MiniRustTy.frame_containment_sound
#print axioms MiniRustTy.preservation
#print axioms MiniRustTy.progress_erased
#print axioms MiniRustTy.checker_sound
#print axioms MiniRustTy.checkProg_zero_err
#print axioms MiniRustTy.initial_poset_chase
#print axioms MiniRustTy.decReach
#print axioms MiniRustTy.decReach_sound
#print axioms MiniRustTy.eraseTy
#print axioms MiniRustTy.eraseTy_substFvarLt
#print axioms MiniRustTy.eraseTy_openLtAt
#print axioms MiniRustTy.computeAdtVariances
#print axioms MiniRustTy.resolveImplIdx_erasure
#print axioms MiniRustTy.defaultTraitSystem
#print axioms MiniRustTy.pin_deref_ref_coherent
#print axioms MiniRustTy.castPtr_fiber_coherent
#print axioms MiniRustTy.checkProg
#print axioms MiniRustTy.checkProgDetailed
#print axioms MiniRustTy.Checker.Sha256.sha256Hex
#print axioms MiniRustTy.Checker.Sha256.sha256Str
#print axioms MiniRustTy.Checker.Json.parseStrict
#print axioms MiniRustTy.Checker.Json.toCanon
#print axioms MiniRustTy.Checker.Json.parseProg
#print axioms MiniRustTy.Checker.Json.parseProgNoSha
#print axioms MiniRustTy.Checker.Json.parseProgValNoSha
#print axioms MiniRustTy.Checker.Json.parseBatch
#print axioms MiniRustTy.Checker.Json.parseJsonlLine

/- Wall B computable definitions (`[]` axioms required!) & headline theorems -/
#print axioms MiniRustTy.erasedEntailsSpecSafe
#print axioms MiniRustTy.wallBResolveErased
#print axioms MiniRustTy.wallBResolve
#print axioms MiniRustTy.wallBAssocOwner
#print axioms MiniRustTy.wallBAssocOf
#print axioms MiniRustTy.wallBTraitSystem
#print axioms MiniRustTy.wallBResolver
#print axioms MiniRustTy.checkWallBCoherence
#print axioms MiniRustTy.checkProgWallBDetailed
#print axioms MiniRustTy.checkProgWallB
#print axioms MiniRustTy.checkProgWallB_zero_err
#print axioms MiniRustTy.specLt_irrefl
#print axioms MiniRustTy.specLt_asym
#print axioms MiniRustTy.specLt_trans
#print axioms MiniRustTy.wallB_erasure_lifting
#print axioms MiniRustTy.wallBResolve_erasure
#print axioms MiniRustTy.wallB_coherent_unique
#print axioms MiniRustTy.wallB_pos_neg_disjoint
#print axioms MiniRustTy.wallB_no_builtin_dyn_overlap
#print axioms MiniRustTy.wallB_no_ex_falso_spec
#print axioms MiniRustTy.wallB_no_spec_implies_coherentErased
#print axioms MiniRustTy.wallB_checker_sound
#print axioms MiniRustTy.wallB_entails_sound
#print axioms MiniRustTy.wallB_impl_anchor_invariance
#print axioms MiniRustTy.wallB_preservation_and_progress
#print axioms MiniRustTy.wallB_no_ex_falso
#print axioms MiniRustTy.wallB_no_static_forgery
#print axioms MiniRustTy.WallB.Bridge.pin_wallB_checker_sound
#print axioms MiniRustTy.WallB.Bridge.bridge_wallB_checker_sound
#print axioms MiniRustTy.WallB.Bridge.bridge_wallB_preservation_and_progress

/- Wall C computable definitions (`[]` axioms required!) & headline theorems -/
#print axioms MiniRustTy.checkAutoTraitHygiene
#print axioms MiniRustTy.checkAssocDepAcyclic
#print axioms MiniRustTy.checkOpaqueDepAcyclic
#print axioms MiniRustTy.buildItemBoundForbidMask
#print axioms MiniRustTy.checkAutoErased
#print axioms MiniRustTy.wallCResolveErased
#print axioms MiniRustTy.wallCResolve
#print axioms MiniRustTy.wallCResolver
#print axioms MiniRustTy.wallCTraitSystem
#print axioms MiniRustTy.checkProgWallCDetailed
#print axioms MiniRustTy.checkProgWallC
#print axioms MiniRustTy.checkProgWallC_zero_err
#print axioms MiniRustTy.strictSubterm_size_lt
#print axioms MiniRustTy.strictSubterm_subst_lt
#print axioms MiniRustTy.autoValidN_mono
#print axioms MiniRustTy.wall_c_productive_coind_sound
#print axioms MiniRustTy.wall_c_no_item_bound_self_cycle
#print axioms MiniRustTy.wall_c_no_opaque_alias_cycle
#print axioms MiniRustTy.wall_c_no_cyclic_assoc_norm
#print axioms MiniRustTy.wall_c_no_neg_auto_cycle
#print axioms MiniRustTy.not_autoValidGfp_finite_depth_bad_payload
#print axioms MiniRustTy.wall_c_inductive_coind_separation
#print axioms MiniRustTy.wallCResolve_erasure
#print axioms MiniRustTy.checkAutoTraitHygiene_sound
#print axioms MiniRustTy.checkAssocDepAcyclic_sound
#print axioms MiniRustTy.checkOpaqueDepAcyclic_sound
#print axioms MiniRustTy.wall_c_checker_sound
#print axioms MiniRustTy.wallC_entails_sound
#print axioms MiniRustTy.wallC_impl_anchor_invariance
#print axioms MiniRustTy.wallC_preservation_and_progress
#print axioms MiniRustTy.wallC_no_ex_falso
#print axioms MiniRustTy.wallC_no_static_forgery
#print axioms MiniRustTy.WallC.Bridge.pin_wall_c_productive_coind_sound
#print axioms MiniRustTy.WallC.Bridge.pin_wall_c_checker_sound
#print axioms MiniRustTy.WallC.Bridge.bridge_wall_c_productive_coind_sound
#print axioms MiniRustTy.WallC.Bridge.bridge_wall_c_checker_sound
#print axioms MiniRustTy.WallC.Bridge.bridge_wallC_preservation_and_progress

/- Wall D computable definitions (`[]` axioms required!) & headline theorems -/
#print axioms MiniRustTy.WallD.parseCfg
#print axioms MiniRustTy.WallD.parseCfgNoSha
#print axioms MiniRustTy.WallD.parseCfgVal
#print axioms MiniRustTy.WallD.parseCfgValNoSha
#print axioms MiniRustTy.WallD.wfCfgBool
#print axioms MiniRustTy.WallD.placeOverlaps
#print axioms MiniRustTy.WallD.projElemOverlaps
#print axioms MiniRustTy.WallD.indexReads
#print axioms MiniRustTy.WallD.derefPrefixes
#print axioms MiniRustTy.WallD.isPrefix
#print axioms MiniRustTy.WallD.isStrictPrefix
#print axioms MiniRustTy.WallD.hasDynamicIndex
#print axioms MiniRustTy.WallD.evalPlace
#print axioms MiniRustTy.WallD.computeReachable
#print axioms MiniRustTy.WallD.computeUnivOutlives
#print axioms MiniRustTy.WallD.computeLiveLocals
#print axioms MiniRustTy.WallD.univOutlives
#print axioms MiniRustTy.WallD.isEntryParamReborrow
#print axioms MiniRustTy.WallD.isFrameLocalLoan
#print axioms MiniRustTy.WallD.analyzeCfg
#print axioms MiniRustTy.WallD.verifyAnalysis
#print axioms MiniRustTy.WallD.checkCfgProgDetailed
#print axioms MiniRustTy.WallD.checkCfgProg
#print axioms MiniRustTy.WallD.initCfgState
#print axioms MiniRustTy.WallD.stepCfg
#print axioms MiniRustTy.WallD.runSteps
#print axioms MiniRustTy.WallD.checkCfgProg_zero_err
#print axioms MiniRustTy.WallD.placeOverlaps_refl
#print axioms MiniRustTy.WallD.placeOverlaps_symm
#print axioms MiniRustTy.WallD.wall_d_place_overlap_sound
#print axioms MiniRustTy.WallD.wall_d_cfg_preservation
#print axioms MiniRustTy.WallD.wall_d_cfg_progress
#print axioms MiniRustTy.WallD.wall_d_cfg_multi_step_safe
#print axioms MiniRustTy.WallD.wall_d_checker_sound
#print axioms MiniRustTy.WallD.wall_d_end_to_end_safe
#print axioms MiniRustTy.WallD.wall_d_two_phase_no_alias
#print axioms MiniRustTy.WallD.wall_d_place_mention_no_uninit_deref
#print axioms MiniRustTy.WallD.wall_d_polonius_no_escaped_loan
#print axioms MiniRustTy.WallD.Bridge.pin_wall_d_place_overlap_sound
#print axioms MiniRustTy.WallD.Bridge.pin_wall_d_cfg_preservation
#print axioms MiniRustTy.WallD.Bridge.pin_wall_d_cfg_progress
#print axioms MiniRustTy.WallD.Bridge.pin_wall_d_cfg_multi_step_safe
#print axioms MiniRustTy.WallD.Bridge.pin_wall_d_checker_sound
#print axioms MiniRustTy.WallD.Bridge.pin_wall_d_end_to_end_safe
#print axioms MiniRustTy.WallD.Bridge.pin_wall_d_two_phase_no_alias
#print axioms MiniRustTy.WallD.Bridge.pin_wall_d_place_mention_no_uninit_deref
#print axioms MiniRustTy.WallD.Bridge.pin_wall_d_polonius_no_escaped_loan
#print axioms MiniRustTy.WallD.Bridge.bridge_wall_d_place_overlap_sound
#print axioms MiniRustTy.WallD.Bridge.bridge_wall_d_cfg_preservation
#print axioms MiniRustTy.WallD.Bridge.bridge_wall_d_cfg_progress
#print axioms MiniRustTy.WallD.Bridge.bridge_wall_d_cfg_multi_step_safe
#print axioms MiniRustTy.WallD.Bridge.bridge_wall_d_checker_sound
#print axioms MiniRustTy.WallD.Bridge.bridge_wall_d_end_to_end_safe
#print axioms MiniRustTy.WallD.Bridge.bridge_wall_d_two_phase_no_alias
#print axioms MiniRustTy.WallD.Bridge.bridge_wall_d_place_mention_no_uninit_deref
#print axioms MiniRustTy.WallD.Bridge.bridge_wall_d_polonius_no_escaped_loan
