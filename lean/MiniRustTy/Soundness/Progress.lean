/-
  MiniRustTy.Soundness.Progress
  Progress under lifetime erasure (Theorem 7): well-typed statements never step
  to `.stuck reason` across all 13 `Stmt` forms and all 7 `StuckReason` values
  (`danglingRead`, `illFormedDrop`, `vtableMismatch`, `pinDerefMismatch`,
   `typeMismatch`, `unboundLocal`, `unboundItem`).
  Pure core Lean v4.34.0 (pure ASCII, LF-only, 0 sorry, zero Mathlib).
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.Variance
import MiniRustTy.TraitSystem
import MiniRustTy.Rules
import MiniRustTy.Semantics
import MiniRustTy.Soundness.Retag
import MiniRustTy.Soundness.Preservation

namespace MiniRustTy

/-- Progress under lifetime erasure (Theorem 7): no well-typed statement gets stuck. -/
theorem progress_erased {P : Prog} {ts : TraitSystem P} {r : Nat} {M : Poset} {G : Ctx} {D : Delta}
    {retTy : Ty} {L : LocalEnv} {s : Stmt} {L' : LocalEnv} {rho : Val M} {now : M.Carrier}
    {st : Store M}
    (hP : ValidProg P ts) (hCtx : SatCtx M G rho) (hD : SatDelta P ts M rho D)
    (hChk : CheckStmt P ts r G D retTy L s L')
    (hWf : StoreWf P ts M rho now st L) :
    forall reason, Not (Step P ts st s = .stuck reason) := by
  intro reason hStuck
  cases hChk with
  | @letVar _ ty srcOpt hwf hsrc =>
    cases srcOpt with
    | none => simp only [Step, allocLet] at hStuck; exact nomatch hStuck
    | some src =>
      cases hsrc with | intro lst hl =>
      have hll := hl.1; rw [<- lookupAssoc_eq_localLookup] at hll
      cases hWf.1 src lst hll with | intro v hv =>
      cases retagRVal_state_sound hP hCtx hD hl.2.1 hl.2.2 (hasWf_tyHeadsOk r G D ty hwf) hWf.2 hv.2 with
      | intro _ h1 => cases h1 with | intro _ h2 =>
      simp only [Step, withLocal, stepSubCoerce, hv.1, h2.1] at hStuck; exact nomatch hStuck
  | @borrow _ _ src _ lst _ hsrc _ =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro _ hv =>
    simp only [Step, withLocal, hv.1] at hStuck; exact nomatch hStuck
  | @construct _ aid args _ a _ ha _ _ _ hf _ =>
    have hsp := arrGet?_spec ha
    have hblt : Nat.blt aid P.adts.size = true := Nat.blt_eq.mpr hsp.1
    cases lookupAdtFields_ok (args := args) hWf (fun fi fty h => by
      cases hf fi fty h with | intro loc hl => cases hl with | intro lst hlst =>
      exact Exists.intro loc (Exists.intro lst (And.intro hlst.1 (And.intro hlst.2.1 hlst.2.2.2)))) 0 a.fields.length (by omega) with
    | intro _ hfvs =>
    simp only [Step, hblt, hsp.2, hfvs.1, Bool.not_true, Bool.false_eq_true, ite_false] at hStuck
    exact nomatch hStuck
  | @readLocal dst src fOpt lst _ hsrc hf hwf =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    have hlive := (localStateWf_erased lst v hv.2).2.2
    simp only [Step, withLocal, hv.1, hlive, Bool.not_true, Bool.false_eq_true, ite_false] at hStuck
    cases fOpt with
    | none => exact nomatch hStuck
    | some _ =>
      cases fieldStateOf_adt hf hv.2 with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 =>
      rw [h3.1] at hStuck
      cases stepReadField_ok (tyOpt := none) (dst := dst) hP hCtx hD hWf h3.2.1 h3.2.2 (And.intro rfl hwf) with
      | intro _ hs1 => simp only [hs1.1] at hStuck; exact nomatch hStuck
  | @projectField dst src _ _ lst _ _ hsrc hf hty =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    cases fieldStateOf_adt hf hv.2 with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 =>
    simp only [Step, withLocal, hv.1, h3.1] at hStuck
    cases stepReadField_ok (dst := dst) hP hCtx hD hWf h3.2.1 h3.2.2 hty with
    | intro _ hs1 => simp only [hs1.1] at hStuck; exact nomatch hStuck
  | @readConst _ cid _ _ hc _ _ _ =>
    have hblt : Nat.blt cid P.consts.size = true := Nat.blt_eq.mpr (arrGet?_spec hc).1
    simp only [Step, allocLet, hblt, Bool.not_true, Bool.false_eq_true, ite_false] at hStuck; exact nomatch hStuck
  | @writeField target _ val aid args _ _ _ vst htgt _ _ hval _ _ =>
    rw [<- lookupAssoc_eq_localLookup] at hval
    cases hWf.1 val vst hval with | intro _ hvv =>
    have htv : Exists fun aid' => Exists fun eargs => Exists fun fvs =>
        lookupAssoc target st.locals = some (.adt aid' eargs fvs) := by
      cases htgt with
      | inl h =>
        rw [<- lookupAssoc_eq_localLookup] at h
        cases hWf.1 target _ h with | intro tv htv =>
        cases tv with
        | adt _ _ _ => exact Exists.intro _ (Exists.intro _ (Exists.intro _ htv.1))
        | _ => exact False.elim htv.2
      | inr h =>
        have hl := h.1; rw [<- lookupAssoc_eq_localLookup] at hl
        cases hWf.1 target _ hl with | intro tv htv =>
        have hvt := htv.2; dsimp only [LocalStateWf] at hvt; unfold LocalStateWfAux at hvt
        have hva := valWf_erased tv (.adt aid args) hvt
        cases tv <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
        exact Exists.intro _ (Exists.intro _ (Exists.intro _ htv.1))
    cases htv with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 =>
    simp only [Step, withLocal, h3, hvv.1] at hStuck; exact nomatch hStuck
  | @subCoerce _ src targetTy lst hsrc hfit hwf hsub =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    cases retagRVal_state_sound hP hCtx hD hfit hsub.1 (hasWf_tyHeadsOk r G D targetTy hwf) hWf.2 hv.2 with
    | intro _ h1 => cases h1 with | intro _ h2 =>
    simp only [Step, withLocal, stepSubCoerce, hv.1, h2.1] at hStuck; exact nomatch hStuck
  | @castPtr _ src _ lst _ _ _ _ _ _ hsrc ho ht _ _ _ _ _ _ =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    have he := localStateWf_erased lst v hv.2; rw [ho] at he
    cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at he; cases he.1)
    simp only [Step, withLocal, hv.1, ht, eraseTy] at hStuck; exact nomatch hStuck
  | @call dstOpt callee _ callArgs f hf _ _ hargs _ =>
    have hblt : Nat.blt callee P.fns.size = true := Nat.blt_eq.mpr (arrGet?_spec hf).1
    have hab := allBound_of_listAll2 hWf callArgs f.params hargs
    simp only [Step, hblt, hab, Bool.not_true, Bool.false_eq_true, ite_false] at hStuck
    cases dstOpt with
    | none => exact nomatch hStuck
    | some _ => simp only [allocLet] at hStuck; exact nomatch hStuck
  | @dynAnyDowncast _ src _ lst ptr _ hsrc ho _ _ _ =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    have he := localStateWf_erased lst v hv.2; rw [ho] at he
    cases ptr
    cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at he; cases he.1)
    have hlive : st.alive _ = true := he.2.2
    simp only [Step, withLocal, allocLet, hv.1, hlive, Bool.not_true, Bool.false_eq_true, ite_false] at hStuck
    exact nomatch hStuck
  | @dropLocal src lst hsrc _ =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    have he := localStateWf_erased lst v hv.2
    simp only [Step, withLocal, hv.1] at hStuck
    cases v with
    | ref _ _ _ =>
      have hlive : st.alive _ = true := he.2.2; simp only [hlive, ite_true] at hStuck; exact nomatch hStuck
    | adt _ _ _ =>
      cases ho : lst.outerTy with
      | adt _ _ =>
        rw [ho] at he; cases (ErasedTy.adt.inj he.1).1
        have hblt : Nat.blt _ P.adts.size = true := Nat.blt_eq.mpr he.2.1.1
        simp only [hblt, ite_true] at hStuck; exact nomatch hStuck
      | dynTrait ptr _ => cases ptr; rw [ho] at he; cases he.1
      | _ => rw [ho] at he; dsimp [RVal.erasedTy, eraseTy] at he; cases he.1
    | _ => simp only at hStuck; exact nomatch hStuck
  | @ret srcOpt hret =>
    cases srcOpt with
    | none => simp only [Step] at hStuck; exact nomatch hStuck
    | some src =>
      cases hret with | intro lst hl =>
      have hll := hl.1; rw [<- lookupAssoc_eq_localLookup] at hll
      cases hWf.1 src lst hll with | intro _ hv =>
      simp only [Step, withLocal, hv.1] at hStuck; exact nomatch hStuck

end MiniRustTy
