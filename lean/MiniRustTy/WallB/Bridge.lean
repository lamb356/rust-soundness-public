/-
  MiniRustTy.WallB.Bridge
  Adversarial Spec-Pin bridge: proves by definitional equality (`rfl`) and
  direct instantiation that every headline Wall B theorem in `WallB.Sound` /
  `WallB.TraitSystem` / `WallB.SpecOrder` matches its standalone
  `WallB.Guarantee` specification.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallB.Guarantee
import MiniRustTy.WallB.Sound

namespace MiniRustTy.WallB.Bridge

open MiniRustTy
open MiniRustTy.WallB.Guarantee

theorem pin_specLt_irrefl :
    specLt_irrefl_spec = (forall (P : Prog) (i : Nat), Not (SpecLt P i i)) := rfl

theorem pin_specLt_asym :
    specLt_asym_spec = (forall (P : Prog) {i j : Nat}, SpecLt P i j -> Not (SpecLt P j i)) := rfl

theorem pin_specLt_trans :
    specLt_trans_spec = (forall (P : Prog) {i j k : Nat}, SpecLt P i j -> SpecLt P j k -> SpecLt P i k) := rfl

theorem pin_wallB_erasure_lifting :
    wallB_erasure_lifting_spec =
      (forall {P : Prog} {i j : Nat}, CoherentWallBProg P -> SpecLt P i j ->
        forall {S : Ty} {gargs : List GenericArg},
          HeaderMatchesNonErased P j S gargs ->
          matchImplHeader (implAt P i) (eraseTy S) (implAt P j).traitId (eraseArgs gargs) = true ->
          SkeletonCompatHeader P i S gargs ->
          HeaderMatchesNonErased P i S gargs) := rfl

theorem pin_wallBResolve_erasure :
    wallBResolve_erasure_spec =
      (forall (P : Prog) (G : Ctx) (D : Delta) (b : Bias)
        {t1 t2 : Ty} {tr : TraitId} {a1 a2 : List GenericArg},
        eraseTy t1 = eraseTy t2 -> eraseArgs a1 = eraseArgs a2 ->
        wallBResolve P G D b t1 tr a1 = wallBResolve P G D b t2 tr a2) := rfl

theorem pin_wallB_coherent_unique :
    wallB_coherent_unique_spec =
      (forall {P : Prog}, CoherentWallBProg P ->
        forall {G : Ctx} {D : Delta} {b : Bias} {s : Ty} {tr : TraitId} {args : List GenericArg} {i : Nat},
          WallBCandidate P (eraseDelta D) (eraseTy s) tr (eraseArgs args) i ->
          exists k,
            wallBResolve P G D b s tr args = some k /\
            WallBCandidate P (eraseDelta D) (eraseTy s) tr (eraseArgs args) k /\
            (forall j, WallBCandidate P (eraseDelta D) (eraseTy s) tr (eraseArgs args) j ->
              Not (j = k) -> SpecLt P k j)) := rfl

theorem pin_wallB_pos_neg_disjoint :
    wallB_pos_neg_disjoint_spec =
      (forall {P : Prog}, CoherentWallBProg P ->
        forall {i j : Nat}, i < P.impls.size -> j < P.impls.size ->
          (implAt P j).isNeg = true ->
          forall {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg},
            Not (matchImplHeader (implAt P i) es tr ea = true /\
                 matchNegImplHeader (implAt P j) es tr ea = true)) := rfl

theorem pin_wallB_no_builtin_dyn_overlap :
    wallB_no_builtin_dyn_overlap_spec =
      (forall {P : Prog}, CoherentWallBProg P ->
        forall {i j : Nat}, i < P.impls.size -> j < P.impls.size -> Not (i = j) ->
          (implAt P i).isBuiltin = true ->
          forall {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg},
            Not (matchImplHeader (implAt P i) es tr ea = true /\
                 (matchImplHeader (implAt P j) es tr ea = true \/
                  matchNegImplHeader (implAt P j) es tr ea = true))) := rfl

theorem pin_wallB_no_ex_falso_spec_stmt :
    wallB_no_ex_falso_spec_stmt =
      (forall {P : Prog}, CoherentWallBProg P ->
        forall {i j : Nat}, SpecLt P i j ->
          forall {es : ErasedTy} {ea : List ErasedArg},
            matchImplHeader (implAt P i) es (implAt P j).traitId ea = true ->
            Not (List.Mem Pred.impossible (implAt P i).clauses)) := rfl

theorem pin_wallB_no_spec_implies_coherentErased :
    wallB_no_spec_implies_coherentErased_spec =
      (forall {P : Prog}, CoherentWallBProg P ->
        (forall i, i < P.impls.size -> (implAt P i).isDefault = false) ->
        CoherentErasedProg P) := rfl

theorem pin_checkProgWallB_zero_err :
    checkProgWallB_zero_err_spec =
      (forall (p : Prog), checkProgWallB 0 p = .error .fuelExhausted) := rfl

theorem pin_wallB_checker_sound :
    wallB_checker_sound_spec =
      (forall (fuel : Nat) (p : Prog), checkProgWallB fuel p = .ok () ->
        CoherentWallBProg p /\ ValidProg p (wallBTraitSystem p)) := rfl

theorem pin_wallB_entails_sound :
    wallB_entails_sound_spec =
      (forall {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
        {G : Ctx} {D : Delta} {q : Pred},
        checkProgWallB fuel p = .ok () ->
        ProgClosed p (wallBTraitSystem p) -> CtxFresh G ->
        listAll (fun c => predClosed G.nextFresh c 0) D -> predClosed G.nextFresh q 0 ->
        Entails p (wallBTraitSystem p) r G D .soundness q ->
        forall (rho : Val M),
          SatCtx M G rho -> SatProg p (wallBTraitSystem p) M rho ->
          SatDelta p (wallBTraitSystem p) M rho D ->
          CoherentWallBProg p /\ ValidProg p (wallBTraitSystem p) /\
          SatPred p (wallBTraitSystem p) M rho q) := rfl

theorem pin_wallB_impl_anchor_invariance :
    wallB_impl_anchor_invariance_spec =
      (forall {fuel : Nat} {p : Prog} {G : Ctx} {D : Delta} {t1 t2 : Ty},
        checkProgWallB fuel p = .ok () -> eraseTy t1 = eraseTy t2 ->
        ImplAnchor p (wallBTraitSystem p) G D t1 t2) := rfl

theorem pin_wallB_preservation_and_progress :
    wallB_preservation_and_progress_spec =
      (forall {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
        {G : Ctx} {D : Delta} {retTy : Ty} {L L' : LocalEnv} {s : Stmt}
        {rho : Val M} {now : M.Carrier} {st : Store M},
        checkProgWallB fuel p = .ok () ->
        SatCtx M G rho -> SatDelta p (wallBTraitSystem p) M rho D ->
        CheckStmt p (wallBTraitSystem p) r G D retTy L s L' ->
        StoreWf p (wallBTraitSystem p) M rho now st L ->
        (forall st', Step p (wallBTraitSystem p) st s = .stepped st' ->
          StoreWf p (wallBTraitSystem p) M rho now st' L') /\
        (forall reason, Not (Step p (wallBTraitSystem p) st s = .stuck reason))) := rfl

theorem pin_wallB_no_ex_falso :
    MiniRustTy.WallB.Guarantee.wallB_no_ex_falso_spec =
      (forall {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {b : Bias} (t : TyVarId),
        checkProgWallB fuel p = .ok () ->
        CoherentWallBProg p /\
        Not (Entails p (wallBTraitSystem p) r G
          [Pred.forAll (.mk 1 []) (Pred.outlivesTy (.tvar (t + 1)) (.bvar 0))] b
          (Pred.outlivesTy (.tvar t) .static))) := rfl

theorem pin_wallB_no_static_forgery :
    wallB_no_static_forgery_spec =
      (forall {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {D : Delta} {a : LtId} {t : Ty},
        checkProgWallB fuel p = .ok () ->
        SubTy p (wallBTraitSystem p) r G D .pos (.ref (.fvar a) .imm t) (.ref .static .imm t) ->
        CoherentWallBProg p /\
        forall (M : Poset) (rho : Val M),
          SatCtx M G rho -> SatDelta p (wallBTraitSystem p) M rho D -> rho.lt a = M.top) := rfl

/- Direct proofs discharging every Guarantee specification via the verified theorems -/
theorem bridge_specLt_irrefl : specLt_irrefl_spec := @specLt_irrefl
theorem bridge_specLt_asym : specLt_asym_spec := @specLt_asym
theorem bridge_specLt_trans : specLt_trans_spec := @specLt_trans
theorem bridge_wallB_erasure_lifting : wallB_erasure_lifting_spec := @wallB_erasure_lifting
theorem bridge_wallBResolve_erasure : wallBResolve_erasure_spec := @wallBResolve_erasure
theorem bridge_wallB_coherent_unique : wallB_coherent_unique_spec := @wallB_coherent_unique
theorem bridge_wallB_pos_neg_disjoint : wallB_pos_neg_disjoint_spec := @wallB_pos_neg_disjoint
theorem bridge_wallB_no_builtin_dyn_overlap : wallB_no_builtin_dyn_overlap_spec := @wallB_no_builtin_dyn_overlap
theorem bridge_wallB_no_ex_falso_spec_stmt : wallB_no_ex_falso_spec_stmt := @MiniRustTy.wallB_no_ex_falso_spec
theorem bridge_wallB_no_spec_implies_coherentErased : wallB_no_spec_implies_coherentErased_spec := @wallB_no_spec_implies_coherentErased
theorem bridge_checkProgWallB_zero_err : checkProgWallB_zero_err_spec := @checkProgWallB_zero_err
theorem bridge_wallB_checker_sound : wallB_checker_sound_spec := @wallB_checker_sound
theorem bridge_wallB_entails_sound : wallB_entails_sound_spec := @wallB_entails_sound
theorem bridge_wallB_impl_anchor_invariance : wallB_impl_anchor_invariance_spec := @wallB_impl_anchor_invariance
theorem bridge_wallB_preservation_and_progress : wallB_preservation_and_progress_spec := @wallB_preservation_and_progress
theorem bridge_wallB_no_ex_falso : MiniRustTy.WallB.Guarantee.wallB_no_ex_falso_spec := @wallB_no_ex_falso
theorem bridge_wallB_no_static_forgery : wallB_no_static_forgery_spec := @wallB_no_static_forgery

end MiniRustTy.WallB.Bridge
