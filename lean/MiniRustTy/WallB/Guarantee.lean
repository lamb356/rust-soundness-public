/-
  MiniRustTy.WallB.Guarantee
  Standalone zero-proof-import adversarial Spec-Lock firewall for all
  MiniRustTy Wall B headline theorems.
  Imports ONLY Syntax, Subst, Poset, TraitSystem, Rules, Semantics,
  WallB.SpecOrder, WallB.TraitSystem, WallB.Checker
  (ZERO direct or transitive imports of WallB.Sound, Checker.Sound*,
   or Soundness/*).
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

namespace MiniRustTy.WallB.Guarantee

open MiniRustTy

def specLt_irrefl_spec : Prop :=
  forall (P : Prog) (i : Nat), Not (SpecLt P i i)

def specLt_asym_spec : Prop :=
  forall (P : Prog) {i j : Nat}, SpecLt P i j -> Not (SpecLt P j i)

def specLt_trans_spec : Prop :=
  forall (P : Prog) {i j k : Nat}, SpecLt P i j -> SpecLt P j k -> SpecLt P i k

def wallB_erasure_lifting_spec : Prop :=
  forall {P : Prog} {i j : Nat},
    CoherentWallBProg P -> SpecLt P i j ->
    forall {S : Ty} {gargs : List GenericArg},
      HeaderMatchesNonErased P j S gargs ->
      matchImplHeader (implAt P i) (eraseTy S) (implAt P j).traitId (eraseArgs gargs) = true ->
      SkeletonCompatHeader P i S gargs ->
      HeaderMatchesNonErased P i S gargs

def wallBResolve_erasure_spec : Prop :=
  forall (P : Prog) (G : Ctx) (D : Delta) (b : Bias)
    {t1 t2 : Ty} {tr : TraitId} {a1 a2 : List GenericArg},
    eraseTy t1 = eraseTy t2 -> eraseArgs a1 = eraseArgs a2 ->
    wallBResolve P G D b t1 tr a1 = wallBResolve P G D b t2 tr a2

def wallB_coherent_unique_spec : Prop :=
  forall {P : Prog}, CoherentWallBProg P ->
    forall {G : Ctx} {D : Delta} {b : Bias} {s : Ty} {tr : TraitId} {args : List GenericArg} {i : Nat},
      WallBCandidate P (eraseDelta D) (eraseTy s) tr (eraseArgs args) i ->
      exists k,
        wallBResolve P G D b s tr args = some k /\
        WallBCandidate P (eraseDelta D) (eraseTy s) tr (eraseArgs args) k /\
        (forall j, WallBCandidate P (eraseDelta D) (eraseTy s) tr (eraseArgs args) j ->
          Not (j = k) -> SpecLt P k j)

def wallB_pos_neg_disjoint_spec : Prop :=
  forall {P : Prog}, CoherentWallBProg P ->
    forall {i j : Nat}, i < P.impls.size -> j < P.impls.size ->
      (implAt P j).isNeg = true ->
      forall {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg},
        Not (matchImplHeader (implAt P i) es tr ea = true /\
             matchNegImplHeader (implAt P j) es tr ea = true)

def wallB_no_builtin_dyn_overlap_spec : Prop :=
  forall {P : Prog}, CoherentWallBProg P ->
    forall {i j : Nat}, i < P.impls.size -> j < P.impls.size -> Not (i = j) ->
      (implAt P i).isBuiltin = true ->
      forall {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg},
        Not (matchImplHeader (implAt P i) es tr ea = true /\
             (matchImplHeader (implAt P j) es tr ea = true \/
              matchNegImplHeader (implAt P j) es tr ea = true))

def wallB_no_ex_falso_spec_stmt : Prop :=
  forall {P : Prog}, CoherentWallBProg P ->
    forall {i j : Nat}, SpecLt P i j ->
      forall {es : ErasedTy} {ea : List ErasedArg},
        matchImplHeader (implAt P i) es (implAt P j).traitId ea = true ->
        Not (List.Mem Pred.impossible (implAt P i).clauses)

def wallB_no_spec_implies_coherentErased_spec : Prop :=
  forall {P : Prog}, CoherentWallBProg P ->
    (forall i, i < P.impls.size -> (implAt P i).isDefault = false) ->
    CoherentErasedProg P

def checkProgWallB_zero_err_spec : Prop :=
  forall (p : Prog), checkProgWallB 0 p = .error .fuelExhausted

def wallB_checker_sound_spec : Prop :=
  forall (fuel : Nat) (p : Prog), checkProgWallB fuel p = .ok () ->
    CoherentWallBProg p /\ ValidProg p (wallBTraitSystem p)

def wallB_entails_sound_spec : Prop :=
  forall {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
    {G : Ctx} {D : Delta} {q : Pred},
    checkProgWallB fuel p = .ok () ->
    ProgClosed p (wallBTraitSystem p) -> CtxFresh G ->
    listAll (fun c => predClosed G.nextFresh c 0) D -> predClosed G.nextFresh q 0 ->
    Entails p (wallBTraitSystem p) r G D .soundness q ->
    forall (rho : Val M),
      SatCtx M G rho -> SatProg p (wallBTraitSystem p) M rho ->
      SatDelta p (wallBTraitSystem p) M rho D ->
      CoherentWallBProg p /\ ValidProg p (wallBTraitSystem p) /\
      SatPred p (wallBTraitSystem p) M rho q

def wallB_impl_anchor_invariance_spec : Prop :=
  forall {fuel : Nat} {p : Prog} {G : Ctx} {D : Delta} {t1 t2 : Ty},
    checkProgWallB fuel p = .ok () -> eraseTy t1 = eraseTy t2 ->
    ImplAnchor p (wallBTraitSystem p) G D t1 t2

def wallB_preservation_and_progress_spec : Prop :=
  forall {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
    {G : Ctx} {D : Delta} {retTy : Ty} {L L' : LocalEnv} {s : Stmt}
    {rho : Val M} {now : M.Carrier} {st : Store M},
    checkProgWallB fuel p = .ok () ->
    SatCtx M G rho -> SatDelta p (wallBTraitSystem p) M rho D ->
    CheckStmt p (wallBTraitSystem p) r G D retTy L s L' ->
    StoreWf p (wallBTraitSystem p) M rho now st L ->
    (forall st', Step p (wallBTraitSystem p) st s = .stepped st' ->
      StoreWf p (wallBTraitSystem p) M rho now st' L') /\
    (forall reason, Not (Step p (wallBTraitSystem p) st s = .stuck reason))

def wallB_no_ex_falso_spec : Prop :=
  forall {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {b : Bias} (t : TyVarId),
    checkProgWallB fuel p = .ok () ->
    CoherentWallBProg p /\
    Not (Entails p (wallBTraitSystem p) r G
      [Pred.forAll (.mk 1 []) (Pred.outlivesTy (.tvar (t + 1)) (.bvar 0))] b
      (Pred.outlivesTy (.tvar t) .static))

def wallB_no_static_forgery_spec : Prop :=
  forall {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {D : Delta} {a : LtId} {t : Ty},
    checkProgWallB fuel p = .ok () ->
    SubTy p (wallBTraitSystem p) r G D .pos (.ref (.fvar a) .imm t) (.ref .static .imm t) ->
    CoherentWallBProg p /\
    forall (M : Poset) (rho : Val M),
      SatCtx M G rho -> SatDelta p (wallBTraitSystem p) M rho D -> rho.lt a = M.top

end MiniRustTy.WallB.Guarantee
