/-
  MiniRustTy.WallC.Guarantee
  Standalone zero-proof-import adversarial Spec-Lock firewall for all
  MiniRustTy Wall C headline theorems.
  Imports ONLY Poset, Syntax, Subst, TraitSystem, Rules, Semantics,
  WallB.SpecOrder, WallB.TraitSystem, WallB.Checker,
  WallC.Productivity, WallC.Checker
  (ZERO direct or transitive imports of WallC.Soundness, WallC.Sound,
   WallB.Sound, Checker.Sound*, or Soundness/*).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.TraitSystem
import MiniRustTy.Rules
import MiniRustTy.Semantics
import MiniRustTy.WallB.SpecOrder
import MiniRustTy.WallB.TraitSystem
import MiniRustTy.WallB.Checker
import MiniRustTy.WallC.Productivity
import MiniRustTy.WallC.Checker

namespace MiniRustTy.WallC.Guarantee

open MiniRustTy

def strictSubterm_size_lt_spec : Prop :=
  forall {sub sup : Ty}, StrictSubterm sub sup -> tySize sub < tySize sup

def strictSubterm_subst_lt_spec : Prop :=
  forall {sub sup : Ty} {lts : List Lt} {tys : List Ty},
    StrictSubterm sub sup ->
    tySize (substItemTy lts tys sub) < tySize (substItemTy lts tys sup)

def autoValidN_mono_spec : Prop :=
  forall {P : Prog} {tr : TraitId} {n : Nat} {et : ErasedTy},
    AutoValidN P tr (n + 1) et -> AutoValidN P tr n et

def wall_c_productive_coind_sound_spec : Prop :=
  forall {P : Prog} {tr : TraitId} {root : ErasedTy},
    AutoTraitEligible (traitAt P tr) ->
    DerivesAutoClosed P tr root ->
    AutoValidGfp P tr root

def wall_c_no_item_bound_self_cycle_spec : Prop :=
  forall (P : Prog) (im : ImplDef) (aid : AssocId),
    NoSelfItemBoundElab P im aid
      (fun tr' aid' subj => itemBoundAllowedBool P im aid tr' aid' subj = true) /\
    (forall tr' aid' subj, StrictSubterm subj im.selfTy ->
      itemBoundAllowedBool P im aid tr' aid' subj = true)

def wall_c_no_opaque_alias_cycle_spec : Prop :=
  forall {P : Prog}, OpaqueDepAcyclic P ->
    OpaqueNoSelfCycle P /\
    (forall oid oid', oid < P.opaques.size -> (opaqAt P oid).isInline = false ->
      List.Mem (OpaqAssocNode.opaq oid, OpaqAssocNode.opaq oid') (opaqAssocGraph P) ->
      Not (GraphReach (opaqAssocGraph P) (OpaqAssocNode.opaq oid') (OpaqAssocNode.opaq oid))) /\
    (forall oid tr aid, oid < P.opaques.size -> (opaqAt P oid).isInline = false ->
      List.Mem (OpaqAssocNode.opaq oid, OpaqAssocNode.assoc tr aid) (opaqAssocGraph P) ->
      Not (GraphReach (opaqAssocGraph P) (OpaqAssocNode.assoc tr aid) (OpaqAssocNode.opaq oid)))

def wall_c_no_cyclic_assoc_norm_spec : Prop :=
  forall {P : Prog}, AssocDepAcyclic P ->
    (forall src dst, AssocDepEdge P src dst false -> Not (AssocDepReach P dst src)) /\
    (forall src dst sh, AssocDepEdge P src dst sh -> AssocDepReach P dst src -> sh = true)

def wall_c_no_neg_auto_cycle_spec : Prop :=
  forall {P : Prog} {tr : TraitId},
    (forall et, HasMatchingNegImpl P et tr -> Not (AutoValidGfp P tr et)) /\
    (forall d et0 etBad, AdtFieldChain P tr d et0 etBad ->
      HasMatchingNegImpl P etBad tr -> Not (AutoValidGfp P tr et0))

def not_autoValidGfp_finite_depth_bad_payload_spec : Prop :=
  forall {P : Prog} {tr : TraitId} {d : Nat} {et0 etBad : ErasedTy},
    AdtFieldChain P tr d et0 etBad ->
    HasMatchingNegImpl P etBad tr ->
    Not (AutoValidGfp P tr et0)

def wall_c_inductive_coind_separation_spec : Prop :=
  forall {P : Prog} {tr : TraitId},
    (forall et, OnlySelfCyclicManualImpl P tr et -> Not (AutoValidGfp P tr et)) /\
    (forall et, WeirdProjAdt P tr et -> Not (AutoValidGfp P tr et)) /\
    (Not (AutoTraitEligible (traitAt P tr)) -> forall et, Not (AutoValidGfp P tr et))

def checkProgWallC_zero_err_spec : Prop :=
  forall (p : Prog), checkProgWallC 0 p = .error .fuelExhausted

def wallCResolve_erasure_spec : Prop :=
  forall (p : Prog) (G : Ctx) (D : Delta) (b : Bias)
    {t1 t2 : Ty} {tr : TraitId} {a1 a2 : List GenericArg},
    eraseTy t1 = eraseTy t2 -> eraseArgs a1 = eraseArgs a2 ->
    wallCResolve p G D b t1 tr a1 = wallCResolve p G D b t2 tr a2

def checkAutoTraitHygiene_sound_spec : Prop :=
  forall {p : Prog}, checkAutoTraitHygiene p = true -> AutoTraitHygiene p

def checkAssocDepAcyclic_sound_spec : Prop :=
  forall {p : Prog}, checkAssocDepAcyclic p = true -> AssocDepAcyclic p

def checkOpaqueDepAcyclic_sound_spec : Prop :=
  forall {p : Prog}, checkOpaqueDepAcyclic p = true -> OpaqueDepAcyclic p

def wall_c_checker_sound_spec : Prop :=
  forall (fuel : Nat) (p : Prog), checkProgWallC fuel p = .ok () ->
    WallCStaticOk p /\ CoherentWallBProg p

def wallC_entails_sound_spec : Prop :=
  forall {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
    {G : Ctx} {D : Delta} {q : Pred},
    checkProgWallC fuel p = .ok () ->
    ProgClosed p (wallCTraitSystem p) -> CtxFresh G ->
    listAll (fun c => predClosed G.nextFresh c 0) D -> predClosed G.nextFresh q 0 ->
    Entails p (wallCTraitSystem p) r G D .soundness q ->
    forall (rho : Val M),
      SatCtx M G rho -> SatProg p (wallCTraitSystem p) M rho ->
      SatDelta p (wallCTraitSystem p) M rho D ->
      WallCStaticOk p /\ CoherentWallBProg p /\
      SatPred p (wallCTraitSystem p) M rho q

def wallC_impl_anchor_invariance_spec : Prop :=
  forall {fuel : Nat} {p : Prog} {G : Ctx} {D : Delta} {t1 t2 : Ty},
    checkProgWallC fuel p = .ok () -> eraseTy t1 = eraseTy t2 ->
    WallCStaticOk p /\ CoherentWallBProg p /\ ImplAnchor p (wallCTraitSystem p) G D t1 t2

def wallC_preservation_and_progress_spec : Prop :=
  forall {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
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
    (forall reason, Not (Step p (wallCTraitSystem p) st s = .stuck reason))

def wallC_no_ex_falso_spec : Prop :=
  forall {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {b : Bias} (t : TyVarId),
    checkProgWallC fuel p = .ok () ->
    WallCStaticOk p /\ CoherentWallBProg p /\
    Not (Entails p (wallCTraitSystem p) r G
      [Pred.forAll (.mk 1 []) (Pred.outlivesTy (.tvar (t + 1)) (.bvar 0))] b
      (Pred.outlivesTy (.tvar t) .static))

def wallC_no_static_forgery_spec : Prop :=
  forall {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {D : Delta} {a : LtId} {t : Ty},
    checkProgWallC fuel p = .ok () ->
    SubTy p (wallCTraitSystem p) r G D .pos (.ref (.fvar a) .imm t) (.ref .static .imm t) ->
    WallCStaticOk p /\ CoherentWallBProg p /\
    forall (M : Poset) (rho : Val M),
      SatCtx M G rho -> SatDelta p (wallCTraitSystem p) M rho D -> rho.lt a = M.top

end MiniRustTy.WallC.Guarantee
