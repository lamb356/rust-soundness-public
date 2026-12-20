/-
  MiniRustTy.WallC.Bridge
  Adversarial Spec-Pin bridge: proves by definitional equality (`rfl`) and
  direct instantiation that every headline Wall C theorem in `WallC.Soundness`
  and `WallC.Sound` matches its standalone `WallC.Guarantee` specification.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallC.Guarantee
import MiniRustTy.WallC.Sound

namespace MiniRustTy.WallC.Bridge

open MiniRustTy
open MiniRustTy.WallC.Guarantee

theorem pin_strictSubterm_size_lt :
    strictSubterm_size_lt_spec =
      (forall {sub sup : Ty}, StrictSubterm sub sup -> tySize sub < tySize sup) := rfl

theorem pin_strictSubterm_subst_lt :
    strictSubterm_subst_lt_spec =
      (forall {sub sup : Ty} {lts : List Lt} {tys : List Ty},
        StrictSubterm sub sup ->
        tySize (substItemTy lts tys sub) < tySize (substItemTy lts tys sup)) := rfl

theorem pin_autoValidN_mono :
    autoValidN_mono_spec =
      (forall {P : Prog} {tr : TraitId} {n : Nat} {et : ErasedTy},
        AutoValidN P tr (n + 1) et -> AutoValidN P tr n et) := rfl

theorem pin_wall_c_productive_coind_sound :
    wall_c_productive_coind_sound_spec =
      (forall {P : Prog} {tr : TraitId} {root : ErasedTy},
        AutoTraitEligible (traitAt P tr) ->
        DerivesAutoClosed P tr root ->
        AutoValidGfp P tr root) := rfl

theorem pin_wall_c_no_item_bound_self_cycle :
    wall_c_no_item_bound_self_cycle_spec =
      (forall (P : Prog) (im : ImplDef) (aid : AssocId),
        NoSelfItemBoundElab P im aid
          (fun tr' aid' subj => itemBoundAllowedBool P im aid tr' aid' subj = true) /\
        (forall tr' aid' subj, StrictSubterm subj im.selfTy ->
          itemBoundAllowedBool P im aid tr' aid' subj = true)) := rfl

theorem pin_wall_c_no_opaque_alias_cycle :
    wall_c_no_opaque_alias_cycle_spec =
      (forall {P : Prog}, OpaqueDepAcyclic P ->
        OpaqueNoSelfCycle P /\
        (forall oid oid', oid < P.opaques.size -> (opaqAt P oid).isInline = false ->
          List.Mem (OpaqAssocNode.opaq oid, OpaqAssocNode.opaq oid') (opaqAssocGraph P) ->
          Not (GraphReach (opaqAssocGraph P) (OpaqAssocNode.opaq oid') (OpaqAssocNode.opaq oid))) /\
        (forall oid tr aid, oid < P.opaques.size -> (opaqAt P oid).isInline = false ->
          List.Mem (OpaqAssocNode.opaq oid, OpaqAssocNode.assoc tr aid) (opaqAssocGraph P) ->
          Not (GraphReach (opaqAssocGraph P) (OpaqAssocNode.assoc tr aid) (OpaqAssocNode.opaq oid)))) := rfl

theorem pin_wall_c_no_cyclic_assoc_norm :
    wall_c_no_cyclic_assoc_norm_spec =
      (forall {P : Prog}, AssocDepAcyclic P ->
        (forall src dst, AssocDepEdge P src dst false -> Not (AssocDepReach P dst src)) /\
        (forall src dst sh, AssocDepEdge P src dst sh -> AssocDepReach P dst src -> sh = true)) := rfl

theorem pin_wall_c_no_neg_auto_cycle :
    wall_c_no_neg_auto_cycle_spec =
      (forall {P : Prog} {tr : TraitId},
        (forall et, HasMatchingNegImpl P et tr -> Not (AutoValidGfp P tr et)) /\
        (forall d et0 etBad, AdtFieldChain P tr d et0 etBad ->
          HasMatchingNegImpl P etBad tr -> Not (AutoValidGfp P tr et0))) := rfl

theorem pin_not_autoValidGfp_finite_depth_bad_payload :
    not_autoValidGfp_finite_depth_bad_payload_spec =
      (forall {P : Prog} {tr : TraitId} {d : Nat} {et0 etBad : ErasedTy},
        AdtFieldChain P tr d et0 etBad ->
        HasMatchingNegImpl P etBad tr ->
        Not (AutoValidGfp P tr et0)) := rfl

theorem pin_wall_c_inductive_coind_separation :
    wall_c_inductive_coind_separation_spec =
      (forall {P : Prog} {tr : TraitId},
        (forall et, OnlySelfCyclicManualImpl P tr et -> Not (AutoValidGfp P tr et)) /\
        (forall et, WeirdProjAdt P tr et -> Not (AutoValidGfp P tr et)) /\
        (Not (AutoTraitEligible (traitAt P tr)) -> forall et, Not (AutoValidGfp P tr et))) := rfl

theorem pin_checkProgWallC_zero_err :
    checkProgWallC_zero_err_spec =
      (forall (p : Prog), checkProgWallC 0 p = .error .fuelExhausted) := rfl

theorem pin_wallCResolve_erasure :
    wallCResolve_erasure_spec =
      (forall (p : Prog) (G : Ctx) (D : Delta) (b : Bias)
        {t1 t2 : Ty} {tr : TraitId} {a1 a2 : List GenericArg},
        eraseTy t1 = eraseTy t2 -> eraseArgs a1 = eraseArgs a2 ->
        wallCResolve p G D b t1 tr a1 = wallCResolve p G D b t2 tr a2) := rfl

theorem pin_checkAutoTraitHygiene_sound :
    checkAutoTraitHygiene_sound_spec =
      (forall {p : Prog}, checkAutoTraitHygiene p = true -> AutoTraitHygiene p) := rfl

theorem pin_checkAssocDepAcyclic_sound :
    checkAssocDepAcyclic_sound_spec =
      (forall {p : Prog}, checkAssocDepAcyclic p = true -> AssocDepAcyclic p) := rfl

theorem pin_checkOpaqueDepAcyclic_sound :
    checkOpaqueDepAcyclic_sound_spec =
      (forall {p : Prog}, checkOpaqueDepAcyclic p = true -> OpaqueDepAcyclic p) := rfl

theorem pin_wall_c_checker_sound :
    wall_c_checker_sound_spec =
      (forall (fuel : Nat) (p : Prog), checkProgWallC fuel p = .ok () ->
        WallCStaticOk p /\ CoherentWallBProg p) := rfl

theorem pin_wallC_entails_sound :
    wallC_entails_sound_spec =
      (forall {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
        {G : Ctx} {D : Delta} {q : Pred},
        checkProgWallC fuel p = .ok () ->
        ProgClosed p (wallCTraitSystem p) -> CtxFresh G ->
        listAll (fun c => predClosed G.nextFresh c 0) D -> predClosed G.nextFresh q 0 ->
        Entails p (wallCTraitSystem p) r G D .soundness q ->
        forall (rho : Val M),
          SatCtx M G rho -> SatProg p (wallCTraitSystem p) M rho ->
          SatDelta p (wallCTraitSystem p) M rho D ->
          WallCStaticOk p /\ CoherentWallBProg p /\
          SatPred p (wallCTraitSystem p) M rho q) := rfl

theorem pin_wallC_impl_anchor_invariance :
    wallC_impl_anchor_invariance_spec =
      (forall {fuel : Nat} {p : Prog} {G : Ctx} {D : Delta} {t1 t2 : Ty},
        checkProgWallC fuel p = .ok () -> eraseTy t1 = eraseTy t2 ->
        WallCStaticOk p /\ CoherentWallBProg p /\ ImplAnchor p (wallCTraitSystem p) G D t1 t2) := rfl

theorem pin_wallC_preservation_and_progress :
    wallC_preservation_and_progress_spec =
      (forall {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
        {G : Ctx} {D : Delta} {retTy : Ty} {L L' : LocalEnv} {s : Stmt}
        {rho : Val M} {now : M.Carrier} {st : Store M},
        checkProgWallC fuel p = .ok () ->
        ValidProg p (wallCTraitSystem p) ->
        SatCtx M G rho -> SatDelta p (wallCTraitSystem p) M rho D ->
        CheckStmt p (wallCTraitSystem p) r G D retTy L s L' ->
        StoreWf p (wallCTraitSystem p) M rho now st L ->
        WallCStaticOk p /\ CoherentWallBProg p /\
        (forall st', Step p (wallCTraitSystem p) st s = .stepped st' ->
          StoreWf p (wallCTraitSystem p) M rho now st' L') /\
        (forall reason, Not (Step p (wallCTraitSystem p) st s = .stuck reason))) := rfl

theorem pin_wallC_no_ex_falso :
    wallC_no_ex_falso_spec =
      (forall {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {b : Bias} (t : TyVarId),
        checkProgWallC fuel p = .ok () ->
        WallCStaticOk p /\ CoherentWallBProg p /\
        Not (Entails p (wallCTraitSystem p) r G
          [Pred.forAll (.mk 1 []) (Pred.outlivesTy (.tvar (t + 1)) (.bvar 0))] b
          (Pred.outlivesTy (.tvar t) .static))) := rfl

theorem pin_wallC_no_static_forgery :
    wallC_no_static_forgery_spec =
      (forall {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {D : Delta} {a : LtId} {t : Ty},
        checkProgWallC fuel p = .ok () ->
        SubTy p (wallCTraitSystem p) r G D .pos (.ref (.fvar a) .imm t) (.ref .static .imm t) ->
        WallCStaticOk p /\ CoherentWallBProg p /\
        forall (M : Poset) (rho : Val M),
          SatCtx M G rho -> SatDelta p (wallCTraitSystem p) M rho D -> rho.lt a = M.top) := rfl

/- Direct proofs discharging every WallC.Guarantee specification via the verified theorems -/
theorem bridge_strictSubterm_size_lt : strictSubterm_size_lt_spec := @strictSubterm_size_lt
theorem bridge_strictSubterm_subst_lt : strictSubterm_subst_lt_spec := @strictSubterm_subst_lt
theorem bridge_autoValidN_mono : autoValidN_mono_spec := @autoValidN_mono
theorem bridge_wall_c_productive_coind_sound : wall_c_productive_coind_sound_spec := @wall_c_productive_coind_sound
theorem bridge_wall_c_no_item_bound_self_cycle : wall_c_no_item_bound_self_cycle_spec := @wall_c_no_item_bound_self_cycle
theorem bridge_wall_c_no_opaque_alias_cycle : wall_c_no_opaque_alias_cycle_spec := @wall_c_no_opaque_alias_cycle
theorem bridge_wall_c_no_cyclic_assoc_norm : wall_c_no_cyclic_assoc_norm_spec := @wall_c_no_cyclic_assoc_norm
theorem bridge_wall_c_no_neg_auto_cycle : wall_c_no_neg_auto_cycle_spec := @wall_c_no_neg_auto_cycle
theorem bridge_not_autoValidGfp_finite_depth_bad_payload : not_autoValidGfp_finite_depth_bad_payload_spec := @not_autoValidGfp_finite_depth_bad_payload
theorem bridge_wall_c_inductive_coind_separation : wall_c_inductive_coind_separation_spec := @wall_c_inductive_coind_separation
theorem bridge_checkProgWallC_zero_err : checkProgWallC_zero_err_spec := @checkProgWallC_zero_err
theorem bridge_wallCResolve_erasure : wallCResolve_erasure_spec := @wallCResolve_erasure
theorem bridge_checkAutoTraitHygiene_sound : checkAutoTraitHygiene_sound_spec := @checkAutoTraitHygiene_sound
theorem bridge_checkAssocDepAcyclic_sound : checkAssocDepAcyclic_sound_spec := @checkAssocDepAcyclic_sound
theorem bridge_checkOpaqueDepAcyclic_sound : checkOpaqueDepAcyclic_sound_spec := @checkOpaqueDepAcyclic_sound
theorem bridge_wall_c_checker_sound : wall_c_checker_sound_spec := @wall_c_checker_sound
theorem bridge_wallC_entails_sound : wallC_entails_sound_spec := @wallC_entails_sound
theorem bridge_wallC_impl_anchor_invariance : wallC_impl_anchor_invariance_spec := @wallC_impl_anchor_invariance
theorem bridge_wallC_preservation_and_progress : wallC_preservation_and_progress_spec := @wallC_preservation_and_progress
theorem bridge_wallC_no_ex_falso : wallC_no_ex_falso_spec := @wallC_no_ex_falso
theorem bridge_wallC_no_static_forgery : wallC_no_static_forgery_spec := @wallC_no_static_forgery

end MiniRustTy.WallC.Bridge
