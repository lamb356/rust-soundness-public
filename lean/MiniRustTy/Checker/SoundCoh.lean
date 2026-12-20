/-
  MiniRustTy.Checker.SoundCoh
  Base helper equivalences, KRes combinators, lifetime outlives soundness,
  and erased-header Robinson-unification coherence soundness for Checker.Sound.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, complete).
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.Variance
import MiniRustTy.TraitSystem
import MiniRustTy.Rules
import MiniRustTy.Checker.Engine

namespace MiniRustTy

/- 1. Base helper equivalences (Engine <-> Rules / Std) -/
theorem andB_true {a b : Bool} (h : engAndB a b = true) : a = true /\ b = true :=
  match a, h with | true, hb => And.intro rfl hb
theorem orB_true {a b : Bool} (h : engOrB a b = true) : a = true \/ b = true :=
  match a, h with | true, _ => Or.inl rfl | false, hb => Or.inr hb
theorem notB_true {a : Bool} (h : engNotB a = true) : a = false :=
  match a, h with | false, _ => rfl
theorem blt_false_le {a b : Nat} (h : Nat.blt a b = false) : b <= a :=
  Nat.le_of_not_lt fun hlt => Bool.false_ne_true (h.symm.trans (Nat.blt_eq.mpr hlt))
theorem blt_false_of_le {a b : Nat} (h : b <= a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with | false => rfl | true => exact False.elim (Nat.not_lt_of_ge h (Nat.blt_eq.mp hb))
theorem engLen_eq {a : Type} : forall xs : List a, engLen xs = xs.length
  | [] => rfl | _ :: xs => congrArg Nat.succ (engLen_eq xs)
private theorem engRevAux_eq {a : Type} : forall (acc xs : List a), engRevAux acc xs = xs.reverse ++ acc
  | _, [] => rfl
  | acc, x :: xs => by dsimp only [engRevAux]; rw [engRevAux_eq, List.reverse_cons, List.append_assoc]; rfl
theorem engRev_eq {a : Type} (xs : List a) : engRev xs = xs.reverse := by
  dsimp only [engRev]; rw [engRevAux_eq, List.append_nil]
theorem engMap_eq {a b : Type} (f : a -> b) : forall xs : List a, engMap f xs = xs.map f
  | [] => rfl | _ :: xs => congrArg _ (engMap_eq f xs)
theorem engFoldr_eq {a b : Type} (f : a -> b -> b) (z : b) : forall xs : List a, engFoldr f z xs = xs.foldr f z
  | [] => rfl | _ :: xs => congrArg _ (engFoldr_eq f z xs)
theorem engGetOpt_eq {a : Type} : forall (xs : List a) (n : Nat), engGetOpt xs n = listGetOpt xs n
  | [], _ => rfl | _ :: _, 0 => rfl | _ :: xs, n + 1 => engGetOpt_eq xs n
theorem engAssocGet_eq {a : Type} : forall (xs : List (Prod Nat a)) (x : Nat), engAssocGet xs x = assocLookup xs x
  | [], _ => rfl
  | (k, v) :: r, x => by dsimp only [engAssocGet, assocLookup]; cases Nat.beq k x <;> first | exact engAssocGet_eq r x | rfl
theorem engAssocSet_eq {a : Type} : forall (xs : List (Prod Nat a)) (x : Nat) (v : a), engAssocSet xs x v = assocSet xs x v
  | [], _, _ => rfl
  | (k, c) :: r, x, v => by dsimp only [engAssocSet, assocSet]; cases Nat.beq k x <;> first | exact congrArg _ (engAssocSet_eq r x v) | rfl
theorem engAssocUpd_eq {a : Type} : forall (xs : List (Prod Nat a)) (x : Nat) (v : a), engAssocUpd xs x v = assocUpdate xs x v
  | [], _, _ => rfl
  | (k, c) :: r, x, v => by dsimp only [engAssocUpd, assocUpdate]; cases Nat.beq k x <;> first | exact congrArg _ (engAssocUpd_eq r x v) | rfl
theorem memNat_mem (x : Nat) : forall xs, memNat x xs = true -> List.Mem x xs
  | [], h => nomatch h
  | y :: ys, h => by
    dsimp only [memNat] at h
    cases hy : Nat.beq x y with
    | true => rw [Nat.eq_of_beq_eq_true hy]; exact List.Mem.head ys
    | false => rw [hy] at h; exact List.Mem.tail y (memNat_mem x ys h)
theorem mem_memNat {x : Nat} {xs : List Nat} (h : List.Mem x xs) : memNat x xs = true := by
  induction h with
  | head ys => dsimp only [memNat]; rw [Nat.beq_refl]
  | tail y _ ih => dsimp only [memNat]; cases Nat.beq x y <;> first | exact ih | rfl
theorem engMemPred_mem (q : Pred) : forall xs, engMemPred q xs = true -> List.Mem q xs
  | [], h => nomatch h
  | x :: r, h => by
    dsimp only [engMemPred] at h
    cases hx : beqPred x q with
    | true => rw [beqPred_eq x q hx]; exact List.Mem.head r
    | false => rw [hx] at h; exact List.Mem.tail x (engMemPred_mem q r h)
theorem engMemTy_mem (t : Ty) : forall xs, engMemTy t xs = true -> List.Mem t xs
  | [], h => nomatch h
  | x :: r, h => by
    dsimp only [engMemTy] at h
    cases hx : beqTy x t with
    | true => rw [beqTy_eq x t hx]; exact List.Mem.head r
    | false => rw [hx] at h; exact List.Mem.tail x (engMemTy_mem t r h)
theorem engArrOpt_eq {a : Type} (arr : Array a) (i : Nat) (d : a) : engArrOpt arr i d = arrGet? arr i := by
  dsimp only [engArrOpt, arrGet?]
  cases h : Nat.blt i arr.size with
  | true =>
    have hlt : i < arr.size := Nat.blt_eq.mp h
    simp only [Array.getD, hlt, dite_true]; rfl
  | false =>
    have hge : Not (i < arr.size) := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; exact Bool.false_ne_true h.symm
    simp only [hge, dite_false]
theorem engLtRep_eq : forall n l, engLtRep n l = ltReplicate n l
  | 0, _ => rfl | n + 1, l => congrArg _ (engLtRep_eq n l)
theorem engSelectIdx_eq {a : Type} : forall (is_ : List Nat) (xs : List a), engSelectIdx is_ xs = selectByIdx is_ xs
  | [], _ => rfl
  | i :: r, xs => by dsimp only [engSelectIdx, selectByIdx]; rw [engGetOpt_eq]; cases listGetOpt xs i <;> first | exact engSelectIdx_eq r xs | exact congrArg _ (engSelectIdx_eq r xs)
theorem engFvars_eq (ids : List LtId) : engFvars ids = fvars ids := engMap_eq Lt.fvar ids
theorem engLtToNat_eq : forall l, engLtToNat l = ltToNat l | .static | .fnBody | .fvar _ | .bvar _ => rfl
theorem engLtWf_sound (G : Ctx) : forall l, engLtWf G l = true -> LtWf G l
  | .static, _ => trivial | .fnBody, _ => trivial | .bvar _, h => nomatch h
  | .fvar id, h => memNat_mem id G.freeLts h
private theorem engDropChain_eq : forall xs, engDropChainEdges xs = dropChainEdges xs
  | [] => rfl | [_] => rfl | _ :: b :: r => congrArg _ (engDropChain_eq (b :: r))
theorem engDropLtWf_sound (G : Ctx) : forall l, engDropLtWf G l = true -> DropLtWf G l
  | .static, _ => trivial | .fvar id, h => memNat_mem id G.freeLts h | .fnBody, h | .bvar _, h => nomatch h
theorem engAllLtWf_sound (G : Ctx) : forall {ls}, engAllLtWf G ls = true -> listAll (LtWf G) ls
  | [], _, _, hm => nomatch hm
  | l :: r, h, x, hm => by
    have (.intro h1 h2) := andB_true h; cases hm with | head => exact engLtWf_sound G l h1 | tail _ ht => exact engAllLtWf_sound G h2 x ht
theorem engAllDropLtWf_sound (G : Ctx) : forall {ls}, engAllDropLtWf G ls = true -> listAll (DropLtWf G) ls
  | [], _, _, hm => nomatch hm
  | l :: r, h, x, hm => by
    have (.intro h1 h2) := andB_true h; cases hm with | head => exact engDropLtWf_sound G l h1 | tail _ ht => exact engAllDropLtWf_sound G h2 x ht
mutual
  theorem engDecompOutTy_eq (l : Lt) : forall t, engDecompOutTy l t = decomposeOutlivesTy l t
    | .ref _ _ u => congrArg _ (engDecompOutTy_eq l u) | .rawPtr _ u => engDecompOutTy_eq l u
    | .adt _ xs => engDecompOutArgs_eq l xs | .dynTrait .. | .prim _ | .tvar _ | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => rfl
  private theorem engDecompOutArgs_eq (l : Lt) : forall xs, engDecompOutArgs l xs = decomposeOutlivesArgs l xs
    | [] => rfl | .lt _ :: r => congrArg _ (engDecompOutArgs_eq l r) | .const _ :: r => engDecompOutArgs_eq l r
    | .ty t :: r => by dsimp only [engDecompOutArgs, decomposeOutlivesArgs]; rw [engDecompOutTy_eq, engDecompOutArgs_eq]
end
private theorem engOutPredEdges_eq : forall ps, engOutPredEdges ps = outlivesPredEdges ps
  | [] => rfl
  | .outlivesLt a b :: r => by
    dsimp only [engOutPredEdges, outlivesPredEdges]; rw [engLtToNat_eq, engLtToNat_eq]
    cases ltToNat a <;> cases ltToNat b <;> first | exact engOutPredEdges_eq r | exact congrArg _ (engOutPredEdges_eq r)
  | .outlivesTy .. :: r | .traitBound .. :: r | .projEq .. :: r | .wf .. :: r | .sized .. :: r | .forAll .. :: r | .impossible :: r => engOutPredEdges_eq r
private theorem engDeltaLt_eq : forall D, engDeltaLtEdges D = deltaLtEdges D
  | [] => rfl
  | .outlivesLt a b :: r => by
    dsimp only [engDeltaLtEdges, deltaLtEdges]; rw [engLtToNat_eq, engLtToNat_eq]
    cases ltToNat a <;> cases ltToNat b <;> first | exact engDeltaLt_eq r | exact congrArg _ (engDeltaLt_eq r)
  | .outlivesTy t l :: r => by dsimp only [engDeltaLtEdges, deltaLtEdges]; rw [engDecompOutTy_eq, engOutPredEdges_eq, engDeltaLt_eq]
  | .traitBound .. :: r | .projEq .. :: r | .wf .. :: r | .sized .. :: r | .forAll .. :: r | .impossible :: r => engDeltaLt_eq r
theorem engLtEdges_eq (G : Ctx) (D : Delta) : engLtEdges G D = ltEdges G D := by
  dsimp only [engLtEdges, ltEdges]; rw [engMap_eq, engMap_eq, engDropChain_eq, engDeltaLt_eq]
theorem engSelfArgs_eq (nLt nTy : Nat) : engSelfArgs nLt nTy = itemSelfArgs nLt nTy := by
  dsimp only [engSelfArgs, itemSelfArgs]; rw [engMap_eq, engMap_eq]
theorem engFrameDelta_eq (nLt : Nat) (cs : List Pred) : engFrameDelta nLt cs = frameDelta nLt cs := by
  dsimp only [engFrameDelta, frameDelta]; rw [engMap_eq]
theorem engOpenEnv_eq (G : Ctx) (D : Delta) (b : Binder) : engOpenEnv G D b = openEnv G D b := by
  dsimp only [engOpenEnv, openEnv]; rw [engFvars_eq]
private theorem match_bool_ite {a : Type} (b : Bool) (x y : a) : (match b with | true => x | false => y) = (if b = true then x else y) := by cases b <;> rfl
theorem engClauseProjEqs_eq (si : Nat) (ta : List GenericArg) (cs : List Pred) :
    engClauseProjEqs si ta cs = clauseProjEqs si ta cs := by
  dsimp only [engClauseProjEqs, clauseProjEqs]; rw [engFoldr_eq]; congr 1; funext q acc
  match q with
  | .projEq (.tvar k) _ _ _ [] _ => dsimp only [engArgsLts, engArgsTys, argsLts, argsTys]; exact match_bool_ite (Nat.beq k si) _ _
  | .traitBound (.tvar k) (.mk (.mk 0 []) _ _ _) => dsimp only [engArgsLts, engArgsTys, argsLts, argsTys]; exact match_bool_ite (Nat.beq k si) _ _
  | .projEq (.tvar _) _ _ _ (_ :: _) _ | .projEq (.prim ..) .. | .projEq (.ref ..) .. | .projEq (.rawPtr ..) ..
  | .projEq (.adt ..) .. | .projEq (.proj ..) .. | .projEq (.dynTrait ..) .. | .projEq (.fnPtr ..) .. | .projEq (.opaqueRef ..) .. | .projEq (.closureRef ..) ..
  | .traitBound (.tvar _) (.mk (.mk 0 (_ :: _)) _ _ _) | .traitBound (.tvar _) (.mk (.mk (_ + 1) _) _ _ _)
  | .traitBound (.prim ..) _ | .traitBound (.ref ..) _ | .traitBound (.rawPtr ..) _ | .traitBound (.adt ..) _
  | .traitBound (.proj ..) _ | .traitBound (.dynTrait ..) _ | .traitBound (.fnPtr ..) _ | .traitBound (.opaqueRef ..) _ | .traitBound (.closureRef ..) _
  | .outlivesLt .. | .outlivesTy .. | .wf .. | .sized .. | .forAll .. | .impossible => rfl
theorem engSuperAssocEqs_eq (p : Prog) : forall f trId ta, engSuperAssocEqs p f trId ta = superAssocEqs p f trId ta
  | 0, _, _ => rfl
  | f + 1, trId, ta => by
    dsimp only [engSuperAssocEqs, superAssocEqs, engTrait]; rw [engArrOpt_eq]
    cases arrGet? p.traits trId with
    | none => rfl
    | some td =>
      dsimp only; rw [engClauseProjEqs_eq, engFoldr_eq]
      apply congrArg (clauseProjEqs td.arityTy ta td.clauses ++ .); apply congrArg (fun fn => List.foldr fn [] td.supers); funext sup acc
      cases sup with
      | mk bd sid sargs sab =>
        cases bd with
        | mk k gs =>
          cases k with
          | succ _ => rfl
          | zero => cases gs with
            | cons _ _ => rfl
            | nil => simp only [engArgsLts, engArgsTys, argsLts, argsTys, engInstArgs, instArgs, engSuperAssocEqs_eq]
theorem engCollectSuperTraits_eq (p : Prog) : forall f trId ta, engCollectSuperTraits p f trId ta = collectSuperTraits p f trId ta
  | 0, _, _ => rfl
  | f + 1, trId, ta => by
    dsimp only [engCollectSuperTraits, collectSuperTraits, engTrait]; rw [engArrOpt_eq]
    cases arrGet? p.traits trId with
    | none => rfl
    | some td =>
      dsimp only; rw [engFoldr_eq]
      apply congrArg ((trId, ta) :: .); apply congrArg (fun fn => List.foldr fn [] td.supers); funext sup acc
      cases sup with
      | mk bd sid sargs sab =>
        cases bd with
        | mk k gs =>
          cases k with
          | succ _ => rfl
          | zero => cases gs with
            | cons _ _ => rfl
            | nil => simp only [engArgsLts, engArgsTys, argsLts, argsTys, engInstArgs, instArgs, engCollectSuperTraits_eq]
theorem engFindSuperArgs_eq (qtr : TraitId) : forall xs, engFindSuperArgs qtr xs = findSuperArgs qtr xs
  | [] => rfl
  | (sid, sargs) :: r => by
    dsimp only [engFindSuperArgs, findSuperArgs]
    cases Nat.beq sid qtr with | true => rfl | false => exact engFindSuperArgs_eq qtr r
theorem engArityEq_sound {nLt nTy : Nat} {args : List GenericArg} (h : engArityEq nLt nTy args = true) :
    argsMatchArity nLt nTy args := by
  dsimp only [engArityEq] at h
  have (.intro h1 h2) := andB_true h; rw [engLen_eq] at h1 h2
  exact And.intro (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)
theorem engBuildSubst_len {a : Type} (hs : List (Prod Nat a)) (ds : List a) (d : a) :
    forall idx n, (engBuildSubst hs ds d idx n).length = n
  | _, 0 => rfl | idx, n + 1 => congrArg Nat.succ (engBuildSubst_len hs ds d (idx + 1) n)
theorem engIsEmptyBinder_false {bd : Binder} (h : engIsEmptyBinder bd = false) :
    0 < bd.arity \/ Not (bd.guards = []) := by
  cases bd with | mk k gs => cases k with
    | succ m => exact Or.inl (Nat.zero_lt_succ m)
    | zero => cases gs with | nil => exact nomatch h | cons _ _ => exact Or.inr (fun he => nomatch he)
theorem engIsEmptyBinder_true {bd : Binder} (h : engIsEmptyBinder bd = true) : bd = .empty := by
  cases bd with | mk k gs => cases k with
    | succ _ => exact nomatch h | zero => cases gs with | nil => rfl | cons _ _ => exact nomatch h
theorem engOptSome_eq {a : Type} : forall o : Option a, engOptSome o = true -> exists x, o = some x
  | none, h => nomatch h | some x, _ => Exists.intro x rfl
theorem engAssocItemBoundPreds_eq (p : Prog) (s : Ty) (tr : TraitId) (ta : List GenericArg) :
    engAssocItemBoundPreds p s tr ta = assocItemBoundPreds p s tr ta := by
  dsimp only [engAssocItemBoundPreds, assocItemBoundPreds, engTrait]; rw [engArrOpt_eq]
  cases arrGet? p.traits tr with
  | none => rfl
  | some td =>
    dsimp only; rw [engFoldr_eq]; congr 1; funext ad acc
    cases Nat.beq ad.arityLt 0 <;> cases Nat.beq ad.arityTy 0 <;> rfl
mutual
  theorem engImpTy_eq_ref : forall t, engImpTy (fun _ _ => []) t = extractRefWfTy t
    | .ref _ _ u => congrArg _ (engImpTy_eq_ref u) | .rawPtr _ u => engImpTy_eq_ref u
    | .adt _ xs => by dsimp only [engImpTy, extractRefWfTy]; rw [List.append_nil, engImpArgs_eq_ref]
    | .prim _ | .tvar _ | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => rfl
  private theorem engImpArgs_eq_ref : forall xs, engImpArgs (fun _ _ => []) xs = extractRefWfArgs xs
    | [] => rfl | .ty t :: r => by dsimp only [engImpArgs, extractRefWfArgs]; rw [engImpTy_eq_ref, engImpArgs_eq_ref]
    | .lt _ :: r | .const _ :: r => engImpArgs_eq_ref r
end
theorem engExtractRefWfTys_eq (tys : List Ty) : engExtractRefWfTys tys = extractRefWfTys tys := by
  dsimp only [engExtractRefWfTys, extractRefWfTys]; rw [engFoldr_eq]; congr 1; funext t acc; rw [engImpTy_eq_ref]
mutual
  private theorem engImpTy_eq_fn (p : Prog) (f : Nat) (st : Nat -> List GenericArg -> List Pred)
      (hst : forall id args, st id args = match f with | 0 => [] | f' + 1 => match arrGet? p.adts id with
        | none => [] | some a => a.fields.foldr (fun ft acc => impliedFnBoundsTy p f' (instTy args ft) ++ acc) [])
      (t : Ty) : engImpTy st t = impliedFnBoundsTy p f t := by
    cases t with
    | ref _ _ u => simp only [engImpTy, impliedFnBoundsTy, engImpTy_eq_fn p f st hst u]
    | rawPtr _ u => simp only [engImpTy, impliedFnBoundsTy, engImpTy_eq_fn p f st hst u]
    | adt id args => unfold engImpTy impliedFnBoundsTy; rw [engImpArgs_eq_fn p f st hst args, hst]; cases f <;> rfl
    | prim _ => unfold engImpTy impliedFnBoundsTy; rfl | tvar _ => unfold engImpTy impliedFnBoundsTy; rfl
    | proj _ _ _ _ _ => unfold engImpTy impliedFnBoundsTy; rfl | dynTrait _ _ => unfold engImpTy impliedFnBoundsTy; rfl
    | fnPtr _ _ _ => unfold engImpTy impliedFnBoundsTy; rfl | opaqueRef _ _ => unfold engImpTy impliedFnBoundsTy; rfl
    | closureRef _ _ => unfold engImpTy impliedFnBoundsTy; rfl
  private theorem engImpArgs_eq_fn (p : Prog) (f : Nat) (st : Nat -> List GenericArg -> List Pred)
      (hst : forall id args, st id args = match f with | 0 => [] | f' + 1 => match arrGet? p.adts id with
        | none => [] | some a => a.fields.foldr (fun ft acc => impliedFnBoundsTy p f' (instTy args ft) ++ acc) [])
      (xs : List GenericArg) : engImpArgs st xs = impliedFnBoundsArgs p f xs := by
    cases xs with
    | nil => rw [engImpArgs, impliedFnBoundsArgs]
    | cons a r => cases a with
      | ty t => simp only [engImpArgs, impliedFnBoundsArgs, engImpTy_eq_fn p f st hst t, engImpArgs_eq_fn p f st hst r]
      | lt _ => simp only [engImpArgs, impliedFnBoundsArgs, engImpArgs_eq_fn p f st hst r]
      | const _ => simp only [engImpArgs, impliedFnBoundsArgs, engImpArgs_eq_fn p f st hst r]
end
theorem engExtractRefWfPred_eq : forall q, engExtractRefWfPred q = extractRefWfPred q
  | .traitBound _ (.mk (.mk 0 _) _ _ _) => by dsimp only [engExtractRefWfPred, extractRefWfPred, PolyTraitRef.binder, Binder.arity]; rw [engExtractRefWfTys_eq, engMap_eq]; rfl
  | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _) => rfl
  | .outlivesTy t _ | .wf t | .sized t => engImpTy_eq_ref t
  | .projEq .. => by dsimp only [engExtractRefWfPred, extractRefWfPred]; rw [engExtractRefWfTys_eq]; rfl
  | .outlivesLt .. | .forAll .. | .impossible => rfl
private theorem engImpFnLoop_eq (p : Prog) : forall f t, engImpFnLoop p f t = impliedFnBoundsTy p f t
  | 0, t => engImpTy_eq_fn p 0 _ (fun _ _ => rfl) t
  | f + 1, t => engImpTy_eq_fn p (f + 1) _ (fun id args => by
      dsimp only [engAdt]; rw [engArrOpt_eq]; cases arrGet? p.adts id with
      | none => rfl | some a => dsimp only; rw [engFoldr_eq]; congr 1; funext ft acc; rw [engImpFnLoop_eq p f]; rfl) t
theorem engImpliedFnBounds_eq (p : Prog) (tys : List Ty) : engImpliedFnBounds p tys = impliedFnBounds p tys := by
  dsimp only [engImpliedFnBounds, impliedFnBounds]; rw [engFoldr_eq]; congr 1; funext t acc; rw [engImpFnLoop_eq]
theorem engFindImplAssoc_eq (aid : AssocId) : forall xs, engFindImplAssoc aid xs = findImplAssoc aid xs
  | [] => rfl | ab :: r => by dsimp only [engFindImplAssoc, findImplAssoc]; cases Nat.beq ab.assoc aid <;> first | exact engFindImplAssoc_eq aid r | rfl
theorem engTraitSuperEdgesAux_eq (ts : Array TraitDef) : forall i r, engTraitSuperEdgesAux ts i r = traitSuperEdgesAux ts i r
  | _, 0 => rfl
  | i, r + 1 => by
    dsimp only [engTraitSuperEdgesAux, traitSuperEdgesAux]; rw [engArrOpt_eq, engTraitSuperEdgesAux_eq ts (i + 1) r]
    cases arrGet? ts i with | none => rfl | some td => dsimp only; rw [engMap_eq]
theorem engCheckSupertrait_sound {p : Prog} {sub sup : TraitId} (h : engCheckSupertrait p sub sup = true) : isSupertrait p sub sup := by
  dsimp only [engCheckSupertrait] at h; rw [engTraitSuperEdgesAux_eq] at h; exact decReach_sound h
theorem engPlainSlots_eq (args : List GenericArg) : forall i ts, engPlainSlots args i ts = plainSlots args i ts
  | _, [] => rfl | i, _ :: ts => congrArg _ (engPlainSlots_eq args (i + 1) ts)
theorem engInitFnLocals_eq : forall i L ts, engInitFnLocals i L ts = initFnLocals i L ts
  | _, _, [] => rfl | i, L, t :: ts => engInitFnLocals_eq (i + 1) (L.insert i (.plain t)) ts
theorem engCollectBorrowLts_eq (m : Nat) : forall ss, engCollectBorrowLts m ss = collectBorrowLts m ss
  | [] => rfl
  | .borrow _ _ _ l :: r => by dsimp only [engCollectBorrowLts, collectBorrowLts]; cases Nat.blt l m <;> first | exact engCollectBorrowLts_eq m r | exact congrArg _ (engCollectBorrowLts_eq m r)
  | .letVar .. :: r | .construct .. :: r | .readLocal .. :: r | .projectField .. :: r | .readConst .. :: r
  | .writeField .. :: r | .subCoerce .. :: r | .castPtr .. :: r | .call .. :: r | .dynAnyDowncast .. :: r | .dropLocal .. :: r | .ret .. :: r => engCollectBorrowLts_eq m r
theorem engMaxSucc_eq : forall b xs, engMaxSucc b xs = maxSucc b xs
  | _, [] => rfl | b, x :: xs => by dsimp only [engMaxSucc, maxSucc, engNatMax]; cases Nat.blt b (x + 1) <;> exact engMaxSucc_eq _ xs
theorem engCappedSearch_t {c : FailCode} {cap rem : Nat} {f : Nat -> KRes} (h : (engCappedSearch c cap rem f).val = .t) :
    exists sb, (f sb).val = .t := by
  dsimp only [engCappedSearch] at h
  cases hr : f (engNatMin rem cap) with | mk v _ _ =>
  rw [hr] at h; cases v with
  | t => exact Exists.intro _ (by rw [hr])
  | f => exact nomatch h
  | unknown => cases hsub : Nat.sub rem (engNatMin rem cap) <;> rw [hsub] at h <;> exact nomatch h

/- 2. KRes combinator lemmas -/
theorem engKAnd_t {r1 : KRes} {k : Nat -> KRes} (h : (engKAnd r1 k).val = .t) :
    r1.val = .t /\ (k r1.rem).val = .t := by
  cases r1 with | mk v c rem =>
  dsimp only [engKAnd] at h
  cases v with
  | f => exact nomatch h
  | t => exact And.intro rfl h
  | unknown => cases rem with
    | zero => exact nomatch h
    | succ m => dsimp only at h; cases h2 : (k (m + 1)) with | mk v2 _ _ => rw [h2] at h; cases v2 <;> exact nomatch h
theorem engKOr_t {r1 : KRes} {k : Nat -> KRes} (h : (engKOr r1 k).val = .t) :
    r1.val = .t \/ (k r1.rem).val = .t := by
  cases r1 with | mk v c rem =>
  dsimp only [engKOr] at h
  cases v with
  | t => exact Or.inl rfl
  | f => dsimp only at h; cases h2 : k rem with | mk v2 _ _ => rw [h2] at h; cases v2 with | t => exact Or.inr rfl | f => cases c <;> exact nomatch h | unknown => exact nomatch h
  | unknown => cases rem with
    | zero => exact nomatch h
    | succ m => dsimp only at h; cases h2 : k (m + 1) with | mk v2 _ _ => rw [h2] at h; cases v2 with | t => exact Or.inr rfl | f | unknown => exact nomatch h
theorem engKBool_t {b : Bool} {c : FailCode} {rem : Nat} (h : (engKBool b c rem).val = .t) : b = true :=
  match b, h with | true, _ => rfl
theorem engKSetCode_t {c : FailCode} {r : KRes} (h : (engKSetCode c r).val = .t) : r.val = .t := by
  cases r with | mk v _ _ => dsimp only [engKSetCode] at h; cases v with | t => rfl | f | unknown => exact nomatch h
theorem engKAll_t {a : Type} {f : a -> Nat -> KRes} :
    forall {xs : List a} {rem : Nat}, (engKAll f rem xs).val = .t ->
      forall x, List.Mem x xs -> exists r, (f x r).val = .t
  | [], _, _, _, hm => nomatch hm
  | y :: ys, rem, h, x, hm => by
    have (.intro h1 h2) := engKAnd_t h
    cases hm with
    | head => exact Exists.intro rem h1
    | tail _ ht => exact engKAll_t h2 x ht
theorem engKAny_t {a : Type} {c : FailCode} {f : a -> Nat -> KRes} :
    forall {xs : List a} {rem : Nat}, (engKAny c f rem xs).val = .t ->
      exists x r, List.Mem x xs /\ (f x r).val = .t
  | [], _, h => nomatch h
  | y :: ys, rem, h => by
    cases engKOr_t h with
    | inl h1 => exact Exists.intro y (Exists.intro rem (And.intro (List.Mem.head ys) h1))
    | inr h2 =>
      have (.intro x (.intro r (.intro hm hx))) := engKAny_t h2
      exact Exists.intro x (Exists.intro r (And.intro (List.Mem.tail y hm) hx))
theorem engKAll2_t {a b : Type} {c : FailCode} {f : a -> b -> Nat -> KRes} :
    forall {xs : List a} {ys : List b} {rem : Nat}, (engKAll2 c f rem xs ys).val = .t ->
      listAll2 (fun x y => exists r, (f x y r).val = .t) xs ys
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | x :: xs, y :: ys, rem, h => by
    have (.intro h1 h2) := engKAnd_t h
    exact And.intro (Exists.intro rem h1) (engKAll2_t h2)
theorem engMergeRes_t {acc cur : KRes} (h : (engMergeRes acc cur).val = .t) :
    acc.val = .t /\ cur.val = .t := by
  cases acc with | mk va _ _ => cases cur with | mk vc _ _ =>
  dsimp only [engMergeRes] at h; cases va with
  | t => exact And.intro rfl h
  | f => exact nomatch h
  | unknown => cases vc <;> exact nomatch h
theorem engCheckArr_t {a : Type} (arr : Array a) (d : a) (f : Nat -> a -> Nat -> KRes) :
    forall (cnt i rem : Nat) (acc : KRes), (engCheckArr arr d f i rem acc cnt).val = .t ->
      acc.val = .t /\ forall k, i <= k -> k < i + cnt -> exists r, (f k (arr.getD k d) r).val = .t
  | 0, _, _, acc, h => And.intro h fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2)
  | cnt + 1, i, rem, acc, h => by
    dsimp only [engCheckArr] at h
    have (.intro hm hrest) := engCheckArr_t arr d f cnt (i + 1) _ _ h
    have (.intro hacc hfi) := engMergeRes_t hm
    refine And.intro hacc fun k hlo hhi => ?_
    cases Nat.eq_or_lt_of_le hlo with
    | inl he => subst he; exact Exists.intro rem hfi
    | inr hlt => exact hrest k hlt (by omega)
theorem engCheckObsWith_t (p : Prog) (res : EngResolver) (c cf : EngCore) (coh : KRes) :
    forall (obs : List Obligation) (rem : Nat) (acc : KRes) (out : List ObResult),
      (engCheckObsWith p res c cf coh rem acc out obs).1.val = .t ->
      acc.val = .t /\ forall ob, List.Mem ob obs -> exists r, (cObWith p res c cf coh ob r).val = .t
  | [], _, acc, _, h => And.intro h fun _ hm => nomatch hm
  | o :: os, rem, acc, out, h => by
    dsimp only [engCheckObsWith] at h
    have (.intro hm hrest) := engCheckObsWith_t p res c cf coh os _ _ _ h
    have (.intro hacc ho) := engMergeRes_t hm
    refine And.intro hacc fun ob hob => ?_
    cases hob with | head => exact Exists.intro rem ho | tail _ ht => exact hrest ob ht
theorem engCheckObs_t (p : Prog) (c cf : EngCore) (coh : KRes) :
    forall (obs : List Obligation) (rem : Nat) (acc : KRes) (out : List ObResult),
      (engCheckObs p c cf coh rem acc out obs).1.val = .t ->
      acc.val = .t /\ forall ob, List.Mem ob obs -> exists r, (cOb p c cf coh ob r).val = .t :=
  engCheckObsWith_t p (defaultResolver p) c cf coh
theorem engNoImp_t {D : Delta} {rem : Nat} {k : Nat -> KRes} (h : (engNoImp D rem k).val = .t) :
    (k rem).val = .t := by
  dsimp only [engNoImp] at h; cases hi : engHasImpossible D with | true => rw [hi] at h; exact nomatch h | false => rw [hi] at h; exact h
theorem engLtCands_wf (G : Ctx) (inFn : Bool) (l : Lt) (hm : List.Mem l (engLtCandidates G inFn)) : LtWf G l := by
  dsimp only [engLtCandidates] at hm
  cases hm with
  | head => trivial
  | tail _ ht =>
    rw [engFvars_eq] at ht
    cases inFn with
    | true => cases ht with
      | head => trivial
      | tail _ h2 => cases List.mem_map.mp h2 with | intro id hid => rw [<- hid.2]; exact hid.1
    | false => cases List.mem_map.mp ht with | intro id hid => rw [<- hid.2]; exact hid.1
theorem engSlotCands_wf (G : Ctx) (inFn : Bool) (hs : List (Prod Nat Lt)) (idx : Nat) (l : Lt)
    (hm : List.Mem l (engSlotCands G hs (engLtCandidates G inFn) idx)) : LtWf G l := by
  dsimp only [engSlotCands] at hm
  cases hg : engAssocGet hs idx with
  | none => simp only [hg] at hm; exact engLtCands_wf G inFn l hm
  | some h =>
    cases hw : engLtWf G h with
    | false => simp only [hg, hw] at hm; exact engLtCands_wf G inFn l hm
    | true => simp only [hg, hw] at hm; cases hm with | head => exact engLtWf_sound G l hw | tail _ ht => exact engLtCands_wf G inFn l ht
theorem engSlotCandsExact_wf (G : Ctx) (inFn : Bool) (hs : List (Prod Nat Lt)) (idx : Nat) (l : Lt)
    (hm : List.Mem l (engSlotCandsExact G hs (engLtCandidates G inFn) idx)) : LtWf G l := by
  dsimp only [engSlotCandsExact] at hm
  cases hg : engAssocGet hs idx with
  | none => simp only [hg] at hm; exact engLtCands_wf G inFn l hm
  | some h => cases hw : engLtWf G h with
    | false => simp only [hg, hw] at hm; exact nomatch hm
    | true => simp only [hg, hw] at hm; cases hm with | head => exact engLtWf_sound G l hw | tail _ ht => exact nomatch ht
theorem engSearchThetaWith_t {P : Lt -> Prop} (c : FailCode) (cf : Nat -> List Lt)
    (hcf : forall idx l, List.Mem l (cf idx) -> P l) (tf : List Lt -> Nat -> KRes) :
    forall (n idx : Nat) (acc : List Lt) (rem : Nat),
      listAll P acc -> (engSearchThetaWith c cf tf idx n acc rem).val = .t ->
      exists th r, th.length = acc.length + n /\ listAll P th /\ (tf th r).val = .t
  | 0, _, acc, rem, hacc, h =>
    Exists.intro (engRev acc) (Exists.intro rem
      (And.intro (by rw [engRev_eq, List.length_reverse, Nat.add_zero])
        (And.intro (fun l hl => hacc l (by rw [engRev_eq] at hl; exact List.mem_reverse.mp hl)) h)))
  | n + 1, idx, acc, rem, hacc, h => by
    have (.intro l (.intro r1 (.intro hmem hl))) := engKAny_t h
    cases r1 with | zero => exact nomatch hl | succ b =>
      have (.intro th (.intro r (.intro hlen (.intro hwth htf)))) := engSearchThetaWith_t c cf hcf tf n (idx + 1) (l :: acc) b
        (fun x hx => by cases hx with | head => exact hcf idx l hmem | tail _ ht => exact hacc x ht) hl
      exact Exists.intro th (Exists.intro r (And.intro (by dsimp only [List.length] at hlen; omega) (And.intro hwth htf)))
private theorem engSearchImplList_hit {f : Lt -> Nat -> EngImplRes} :
    forall {ls : List Lt} {rem : Nat} {ls' : List Lt} {ts' : List Ty} {rOut : Nat},
      engSearchImplList f rem ls = .hit ls' ts' rOut -> exists l r, List.Mem l ls /\ f l r = .hit ls' ts' rOut
  | [], _, _, _, _, h => nomatch h
  | l :: ls, rem, ls', ts', rOut, h => by
    dsimp only [engSearchImplList] at h
    cases rem with | zero => exact nomatch h | succ b =>
      cases hf : f l b with
      | hit a c r1 => simp only [hf] at h; cases h; exact Exists.intro l (Exists.intro b (And.intro (List.Mem.head ls) hf))
      | miss r1 => simp only [hf] at h; have (.intro x (.intro r (.intro hm hx))) := engSearchImplList_hit h; exact Exists.intro x (Exists.intro r (And.intro (List.Mem.tail l hm) hx))
      | unk r1 => simp only [hf] at h; exact nomatch h
theorem engSearchImplTheta_hit {P : Lt -> Prop} (cf : Nat -> List Lt)
    (hcf : forall idx l, List.Mem l (cf idx) -> P l) (tf : List Lt -> Nat -> EngImplRes) :
    forall (n idx : Nat) (acc : List Lt) (rem : Nat) (ls' : List Lt) (ts' : List Ty) (rOut : Nat),
      listAll P acc -> engSearchImplTheta cf tf idx n acc rem = .hit ls' ts' rOut ->
      exists th r, th.length = acc.length + n /\ listAll P th /\ tf th r = .hit ls' ts' rOut
  | 0, _, acc, rem, _, _, _, hacc, h =>
    Exists.intro (engRev acc) (Exists.intro rem
      (And.intro (by rw [engRev_eq, List.length_reverse, Nat.add_zero])
        (And.intro (fun l hl => hacc l (by rw [engRev_eq] at hl; exact List.mem_reverse.mp hl)) h)))
  | n + 1, idx, acc, rem, ls', ts', rOut, hacc, h => by
    have (.intro l (.intro r1 (.intro hmem hl))) := engSearchImplList_hit h
    have (.intro th (.intro r (.intro hlen (.intro hwth htf)))) := engSearchImplTheta_hit cf hcf tf n (idx + 1) (l :: acc) r1 ls' ts' rOut
      (fun x hx => by cases hx with | head => exact hcf idx l hmem | tail _ ht => exact hacc x ht) hl
    exact Exists.intro th (Exists.intro r (And.intro (by dsimp only [List.length] at hlen; omega) (And.intro hwth htf)))
theorem engSearchTheta_t (G : Ctx) (inFn : Bool) (c : FailCode) (hs : List (Prod Nat Lt))
    (tf : List Lt -> Nat -> KRes) :
    forall (n idx : Nat) (acc : List Lt) (rem : Nat),
      listAll (LtWf G) acc ->
      (engSearchTheta G c hs (engLtCandidates G inFn) tf idx n acc rem).val = .t ->
      exists th r, th.length = acc.length + n /\ listAll (LtWf G) th /\ (tf th r).val = .t :=
  engSearchThetaWith_t c _ (engSlotCands_wf G inFn hs) tf
private theorem engSearchNormList_hit {f : Lt -> Nat -> NormRes} :
    forall {ls : List Lt} {rem : Nat} {u : Ty} {rOut : Nat},
      engSearchNormList f rem ls = .hit u rOut -> exists l r, List.Mem l ls /\ f l r = .hit u rOut
  | [], _, _, _, h => nomatch h
  | l :: ls, rem, u, rOut, h => by
    dsimp only [engSearchNormList] at h
    cases rem with
    | zero => exact nomatch h
    | succ b =>
      cases hf : f l b with
      | hit v r1 => simp only [hf] at h; cases h; exact Exists.intro l (Exists.intro b (And.intro (List.Mem.head ls) hf))
      | miss r1 => simp only [hf] at h; have (.intro x (.intro r (.intro hm hx))) := engSearchNormList_hit h; exact Exists.intro x (Exists.intro r (And.intro (List.Mem.tail l hm) hx))
      | unk r1 => simp only [hf] at h; exact nomatch h
theorem engSearchNormTheta_hit (G : Ctx) (inFn : Bool) (hs : List (Prod Nat Lt))
    (tf : List Lt -> Nat -> NormRes) :
    forall (n idx : Nat) (acc : List Lt) (rem : Nat) (u : Ty) (rOut : Nat),
      listAll (LtWf G) acc ->
      engSearchNormTheta G hs (engLtCandidates G inFn) tf idx n acc rem = .hit u rOut ->
      exists th r, th.length = acc.length + n /\ listAll (LtWf G) th /\ tf th r = .hit u rOut
  | 0, _, acc, rem, u, rOut, hacc, h =>
    Exists.intro (engRev acc) (Exists.intro rem
      (And.intro (by rw [engRev_eq, List.length_reverse, Nat.add_zero])
        (And.intro (fun l hl => hacc l (by rw [engRev_eq] at hl; exact List.mem_reverse.mp hl)) h)))
  | n + 1, idx, acc, rem, u, rOut, hacc, h => by
    have (.intro l (.intro r1 (.intro hmem hl))) := engSearchNormList_hit h
    have hwf : LtWf G l := engSlotCands_wf G inFn hs idx l hmem
    have hacc' : listAll (LtWf G) (l :: acc) := fun x hx => by cases hx with | head => exact hwf | tail _ ht => exact hacc x ht
    have (.intro th (.intro r (.intro hlen (.intro hwth htf)))) := engSearchNormTheta_hit G inFn hs tf n (idx + 1) (l :: acc) r1 u rOut hacc' hl
    exact Exists.intro th (Exists.intro r (And.intro (by dsimp only [List.length] at hlen; omega) (And.intro hwth htf)))

/- 3. Lifetime outlives soundness (checkLtGe & certified strict checkLtGt) -/
theorem checkLtGe_sound {G : Ctx} {D : Delta} {a b : Lt} (h : checkLtGe G D a b = true) : LtGe G D a b := by
  dsimp only [checkLtGe] at h; dsimp only [LtGe]; rw [engLtToNat_eq, engLtToNat_eq] at h
  cases hu : ltToNat a with
  | none => rw [hu] at h; exact nomatch h
  | some u =>
    rw [hu] at h; cases hv : ltToNat b with
    | none => rw [hv] at h; exact nomatch h
    | some v => rw [hv] at h; rw [engLtEdges_eq] at h; exact decReach_sound h
private theorem engRelax_grow : forall (E : List (Prod Nat Nat)) (acc : List Nat) (ch : Bool) (x : Nat),
    memNat x acc = true -> memNat x (engRelax acc ch E).1 = true
  | [], _, _, _, hx => hx
  | (a, b) :: r, acc, ch, x, hx => by
    dsimp only [engRelax]
    cases memNat a acc with
    | false => exact engRelax_grow r acc ch x hx
    | true => cases memNat b acc with
      | true => exact engRelax_grow r acc ch x hx
      | false =>
        apply engRelax_grow r (b :: acc) true x
        dsimp only [memNat]; cases Nat.beq x b <;> first | exact hx | rfl
private theorem engRelax_ch_true : forall (E : List (Prod Nat Nat)) (acc : List Nat), (engRelax acc true E).2 = true
  | [], _ => rfl
  | (a, b) :: r, acc => by
    dsimp only [engRelax]; cases memNat a acc with | false => exact engRelax_ch_true r acc | true => cases memNat b acc <;> exact engRelax_ch_true r _
private theorem engRelax_closed : forall (E : List (Prod Nat Nat)) (acc : List Nat),
    (engRelax acc false E).2 = false -> forall a b, List.Mem (a, b) E -> memNat a acc = true -> memNat b acc = true
  | [], _, _, _, _, hm, _ => nomatch hm
  | (x, y) :: r, acc, hch, a, b, hm, ha => by
    dsimp only [engRelax] at hch
    cases hx : memNat x acc with
    | false =>
      rw [hx] at hch
      cases hm with
      | head => rw [ha] at hx; exact nomatch hx
      | tail _ ht => exact engRelax_closed r acc hch a b ht ha
    | true =>
      rw [hx] at hch
      cases hy : memNat y acc with
      | false => rw [hy, engRelax_ch_true] at hch; exact nomatch hch
      | true =>
        rw [hy] at hch
        cases hm with
        | head => exact hy
        | tail _ ht => exact engRelax_closed r acc hch a b ht ha
private theorem engCloseClosed_spec (E : List (Prod Nat Nat)) :
    forall f init acc, engCloseClosed E f init = some acc ->
      (forall x, memNat x init = true -> memNat x acc = true) /\
      (forall a b, List.Mem (a, b) E -> memNat a acc = true -> memNat b acc = true)
  | 0, _, _, h => nomatch h
  | f + 1, init, acc, h => by
    dsimp only [engCloseClosed] at h
    cases hc : (engRelax init false E).2 with
    | false => rw [hc] at h; cases h; exact And.intro (fun _ hx => hx) (engRelax_closed E init hc)
    | true =>
      rw [hc] at h
      have (.intro hg hcl) := engCloseClosed_spec E f (engRelax init false E).1 acc h
      exact And.intro (fun x hx => hg x (engRelax_grow E init false x hx)) hcl
private theorem natReach_in_closed {E : List (Prod Nat Nat)} {acc : List Nat}
    (h0 : memNat 0 acc = false)
    (hcl : forall a b, List.Mem (a, b) E -> memNat a acc = true -> memNat b acc = true)
    {x y : Nat} (hr : NatReach E x y) : memNat x acc = true -> memNat y acc = true := by
  induction hr with
  | refl _ => exact id
  | top _ => intro hx; rw [h0] at hx; exact nomatch hx
  | edge hm _ ih => intro hx; exact ih (hcl _ _ hm hx)
private theorem engUnreach_sound {n : Nat} {E : List (Prod Nat Nat)} {src dst : Nat}
    (h : engUnreach n E src dst = true) : Not (NatReach E src dst) := by
  dsimp only [engUnreach] at h
  cases ho : engOrB (Nat.beq src dst) (Nat.beq src 0) with
  | true => rw [ho] at h; exact nomatch h
  | false =>
    rw [ho] at h
    cases hc : engCloseClosed E (n + 2) [src] with
    | none => rw [hc] at h; exact nomatch h
    | some acc =>
      rw [hc] at h
      have (.intro h1 h2) := andB_true h
      have (.intro hg hcl) := engCloseClosed_spec E (n + 2) [src] acc hc
      intro hr
      have hsrc : memNat src acc = true := hg src (by dsimp only [memNat]; rw [Nat.beq_refl])
      have hdst := natReach_in_closed (notB_true h1) hcl hr hsrc
      rw [notB_true h2] at hdst; exact nomatch hdst
theorem checkLtGt_sound {G : Ctx} {D : Delta} {a b : Lt} (h : checkLtGt G D a b = true) : LtGt G D a b := by
  dsimp only [checkLtGt] at h; dsimp only [LtGt]; rw [engLtToNat_eq, engLtToNat_eq] at h
  cases hu : ltToNat a with
  | none => rw [hu] at h; exact nomatch h
  | some u =>
    rw [hu] at h; cases hv : ltToNat b with
    | none => rw [hv] at h; exact nomatch h
    | some v =>
      rw [hv] at h; rw [engLtEdges_eq] at h
      have (.intro h1 h2) := andB_true h
      exact And.intro (decReach_sound h1) (engUnreach_sound h2)
theorem engAllLtGe_sound {G : Ctx} {D : Delta} {l : Lt} :
    forall {rs : List Lt}, engAllLtGe G D l rs = true -> ltInIdeal G D rs l
  | [], _, _, hm => nomatch hm
  | r :: rs, h, x, hm => by
    have (.intro h1 h2) := andB_true h
    cases hm with | head => exact checkLtGe_sound h1 | tail _ ht => exact engAllLtGe_sound h2 x ht

/- 4. Coherence soundness (matchErasedTy + Robinson unification -> CoherentErased) -/
section
variable (sigma : Nat -> ErasedTy)
mutual
  def applyEArg : ErasedArg -> ErasedArg | .ty t => .ty (applyETy t) | .const c => .const c
  def applyEArgs : List ErasedArg -> List ErasedArg | [] => [] | a :: r => applyEArg a :: applyEArgs r
  def applyEAb : List ErasedAbind -> List ErasedAbind | [] => [] | (d, (a, t)) :: r => (d, (a, applyETy t)) :: applyEAb r
  def applyETy : ErasedTy -> ErasedTy
    | .prim p => .prim p | .ref m t => .ref m (applyETy t) | .rawPtr m t => .rawPtr m (applyETy t)
    | .adt i xs => .adt i (applyEArgs xs) | .tvar i => sigma i
    | .proj s tr ta a ga => .proj (applyETy s) tr (applyEArgs ta) a (applyEArgs ga)
    | .dynTrait tr ta ab => .dynTrait tr (applyEArgs ta) (applyEAb ab)
    | .fnPtr ps r => .fnPtr (applyETys ps) (applyETy r)
    | .opaqueRef i xs => .opaqueRef i (applyEArgs xs) | .closureRef i xs => .closureRef i (applyEArgs xs)
  def applyETys : List ErasedTy -> List ErasedTy | [] => [] | t :: r => applyETy t :: applyETys r
end
end
mutual
  def eArgSz : ErasedArg -> Nat | .ty t => eTySz t + 1 | .const _ => 1
  def eArgsSz : List ErasedArg -> Nat | [] => 1 | a :: r => eArgSz a + eArgsSz r
  def eAbSz : List ErasedAbind -> Nat | [] => 1 | (_, (_, t)) :: r => eTySz t + eAbSz r + 1
  def eTySz : ErasedTy -> Nat
    | .prim _ => 1 | .ref _ t => eTySz t + 1 | .rawPtr _ t => eTySz t + 1
    | .adt _ xs => eArgsSz xs + 1 | .tvar _ => 1
    | .proj s _ ta _ ga => eTySz s + eArgsSz ta + eArgsSz ga + 1
    | .dynTrait _ ta ab => eArgsSz ta + eAbSz ab + 1
    | .fnPtr ps r => eTysSz ps + eTySz r + 1
    | .opaqueRef _ xs => eArgsSz xs + 1 | .closureRef _ xs => eArgsSz xs + 1
  def eTysSz : List ErasedTy -> Nat | [] => 1 | t :: r => eTySz t + eTysSz r
end
def EnvSat (sigma : Nat -> ErasedTy) (env : List (Prod Nat ErasedTy)) : Prop :=
  forall v u, engAssocGet env v = some u -> sigma v = applyETy sigma u
theorem applyETy_walk {sigma : Nat -> ErasedTy} {env : List (Prod Nat ErasedTy)}
    (hs : EnvSat sigma env) : forall d t, applyETy sigma (engWalkETy env d t) = applyETy sigma t
  | 0, _ => rfl
  | d + 1, t => by
    cases t <;> try rfl
    rename_i v; dsimp only [engWalkETy]
    cases hg : engAssocGet env v with
    | none => rfl
    | some u => rw [applyETy_walk hs d u, <- hs v u hg]; rfl
private theorem anyK3_t {a : Type} {f : a -> K3} : forall {xs : List a}, engAnyK3 f xs = .t -> exists x, List.Mem x xs /\ f x = .t
  | [], h => nomatch h
  | y :: ys, h => by
    dsimp only [engAnyK3] at h
    cases hf : f y with
    | t => exact Exists.intro y (And.intro (List.Mem.head ys) hf)
    | f =>
      have h2 : engAnyK3 f ys = .t := by cases hk : engAnyK3 f ys <;> first | rfl | (simp only [hf, hk, K3.or] at h; cases h)
      have (.intro x (.intro hm hx)) := anyK3_t h2; exact Exists.intro x (And.intro (List.Mem.tail y hm) hx)
    | unknown =>
      have h2 : engAnyK3 f ys = .t := by cases hk : engAnyK3 f ys <;> first | rfl | (simp only [hf, hk, K3.or] at h; cases h)
      have (.intro x (.intro hm hx)) := anyK3_t h2; exact Exists.intro x (And.intro (List.Mem.tail y hm) hx)
private theorem k3or_t {a b : K3} (h : K3.or a b = .t) : a = .t \/ b = .t := by
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h
private theorem eArgsSz_mem (sigma : Nat -> ErasedTy) : forall xs a, List.Mem a xs -> eArgSz (applyEArg sigma a) <= eArgsSz (applyEArgs sigma xs)
  | [], _, hm => nomatch hm
  | x :: r, a, hm => by
    dsimp only [applyEArgs, eArgsSz]
    cases hm with | head => omega | tail _ ht => have := eArgsSz_mem sigma r a ht; omega
private theorem eAbSz_mem (sigma : Nat -> ErasedTy) : forall xs d a u, List.Mem (d, (a, u)) xs -> eTySz (applyETy sigma u) < eAbSz (applyEAb sigma xs)
  | [], _, _, _, hm => nomatch hm
  | (d0, (a0, u0)) :: r, d, a, u, hm => by
    dsimp only [applyEAb, eAbSz]
    cases hm with | head => omega | tail _ ht => have := eAbSz_mem sigma r d a u ht; omega
private theorem eTysSz_pos (sigma : Nat -> ErasedTy) : forall xs, 1 <= eTysSz (applyETys sigma xs) | [] => Nat.le_refl 1 | _ :: r => by dsimp only [applyETys, eTysSz]; have := eTysSz_pos sigma r; omega
private theorem eTysSz_mem (sigma : Nat -> ErasedTy) : forall xs u, List.Mem u xs -> eTySz (applyETy sigma u) < eTysSz (applyETys sigma xs)
  | [], _, hm => nomatch hm
  | x :: r, u, hm => by
    dsimp only [applyETys, eTysSz]
    cases hm with | head => have := eTysSz_pos sigma r; omega | tail _ ht => have := eTysSz_mem sigma r u ht; omega
private theorem occurs_le {v : Nat} {sigma : Nat -> ErasedTy} {env : List (Prod Nat ErasedTy)}
    (hs : EnvSat sigma env) :
    forall d t, engOccursETy v env d t = .t -> eTySz (sigma v) <= eTySz (applyETy sigma t)
  | 0, _, h => nomatch h
  | d + 1, t, h => by
    rw [<- applyETy_walk hs (d + 1) t]
    dsimp only [engOccursETy] at h
    cases hw : engWalkETy env (d + 1) t with
    | tvar w => cases hb : Nat.beq v w with | true => dsimp only [applyETy]; rw [Nat.eq_of_beq_eq_true hb]; exact Nat.le_refl _ | false => simp only [hw, hb] at h; exact nomatch h
    | prim _ => rw [hw] at h; exact nomatch h
    | ref _ u => rw [hw] at h; have := occurs_le hs d u h; dsimp only [applyETy, eTySz]; omega
    | rawPtr _ u => rw [hw] at h; have := occurs_le hs d u h; dsimp only [applyETy, eTySz]; omega
    | adt _ xs =>
      rw [hw] at h; have (.intro a (.intro hm ha)) := anyK3_t h
      cases a with | const _ => exact nomatch ha | ty u =>
        have h1 := occurs_le hs d u ha; have h2 := eArgsSz_mem sigma xs (.ty u) hm; dsimp only [applyETy, eTySz, applyEArg, eArgSz] at h2 |-; omega
    | opaqueRef _ xs =>
      rw [hw] at h; have (.intro a (.intro hm ha)) := anyK3_t h
      cases a with | const _ => exact nomatch ha | ty u =>
        have h1 := occurs_le hs d u ha; have h2 := eArgsSz_mem sigma xs (.ty u) hm; dsimp only [applyETy, eTySz, applyEArg, eArgSz] at h2 |-; omega
    | closureRef _ xs =>
      rw [hw] at h; have (.intro a (.intro hm ha)) := anyK3_t h
      cases a with | const _ => exact nomatch ha | ty u =>
        have h1 := occurs_le hs d u ha; have h2 := eArgsSz_mem sigma xs (.ty u) hm; dsimp only [applyETy, eTySz, applyEArg, eArgSz] at h2 |-; omega
    | proj s _ ta _ ga =>
      rw [hw] at h; dsimp only [applyETy, eTySz]
      cases k3or_t h with
      | inl h1 => have := occurs_le hs d s h1; omega
      | inr h2 => cases k3or_t h2 with
        | inl h3 => have (.intro a (.intro hm ha)) := anyK3_t h3; cases a with | const _ => exact nomatch ha | ty u => have := occurs_le hs d u ha; have hm' := eArgsSz_mem sigma ta (.ty u) hm; dsimp only [applyEArg, eArgSz] at hm'; omega
        | inr h4 => have (.intro a (.intro hm ha)) := anyK3_t h4; cases a with | const _ => exact nomatch ha | ty u => have := occurs_le hs d u ha; have hm' := eArgsSz_mem sigma ga (.ty u) hm; dsimp only [applyEArg, eArgSz] at hm'; omega
    | dynTrait _ ta ab =>
      rw [hw] at h; dsimp only [applyETy, eTySz]
      cases k3or_t h with
      | inl h1 => have (.intro a (.intro hm ha)) := anyK3_t h1; cases a with | const _ => exact nomatch ha | ty u => have := occurs_le hs d u ha; have hm' := eArgsSz_mem sigma ta (.ty u) hm; dsimp only [applyEArg, eArgSz] at hm'; omega
      | inr h2 => have (.intro x (.intro hm hx)) := anyK3_t h2; cases x with | mk d0 p0 => cases p0 with | mk a0 u => have := occurs_le hs d u hx; have hm' := eAbSz_mem sigma ab d0 a0 u hm; omega
    | fnPtr ps r =>
      rw [hw] at h; dsimp only [applyETy, eTySz]
      cases k3or_t h with
      | inl h1 => have (.intro u (.intro hm hu)) := anyK3_t h1; have := occurs_le hs d u hu; have hm' := eTysSz_mem sigma ps u hm; omega
      | inr h2 => have := occurs_le hs d r h2; omega
private theorem occurs_lt_nonvar {v : Nat} {sigma : Nat -> ErasedTy} {env : List (Prod Nat ErasedTy)}
    (hs : EnvSat sigma env) (d : Nat) (t : ErasedTy) (hnv : engAsETvar t = none)
    (h : engOccursETy v env d t = .t) : eTySz (sigma v) < eTySz (applyETy sigma t) := by
  cases d with
  | zero => exact nomatch h
  | succ d =>
    cases t <;> first | cases hnv | skip
    all_goals dsimp only [engOccursETy, engWalkETy] at h; dsimp only [applyETy, eTySz]
    . exact nomatch h
    . rename_i u; have := occurs_le hs d u h; omega
    . rename_i u; have := occurs_le hs d u h; omega
    . rename_i xs; have (.intro a (.intro hm ha)) := anyK3_t h; cases a with | const _ => exact nomatch ha | ty u => have := occurs_le hs d u ha; have hm' := eArgsSz_mem sigma xs (.ty u) hm; dsimp only [applyEArg, eArgSz] at hm'; omega
    . rename_i s _ ta _ ga
      cases k3or_t h with
      | inl h1 => have := occurs_le hs d s h1; omega
      | inr h2 => cases k3or_t h2 with
        | inl h3 => have (.intro a (.intro hm ha)) := anyK3_t h3; cases a with | const _ => exact nomatch ha | ty u => have := occurs_le hs d u ha; have hm' := eArgsSz_mem sigma ta (.ty u) hm; dsimp only [applyEArg, eArgSz] at hm'; omega
        | inr h4 => have (.intro a (.intro hm ha)) := anyK3_t h4; cases a with | const _ => exact nomatch ha | ty u => have := occurs_le hs d u ha; have hm' := eArgsSz_mem sigma ga (.ty u) hm; dsimp only [applyEArg, eArgSz] at hm'; omega
    . rename_i ta ab
      cases k3or_t h with
      | inl h1 => have (.intro a (.intro hm ha)) := anyK3_t h1; cases a with | const _ => exact nomatch ha | ty u => have := occurs_le hs d u ha; have hm' := eArgsSz_mem sigma ta (.ty u) hm; dsimp only [applyEArg, eArgSz] at hm'; omega
      | inr h2 => have (.intro x (.intro hm hx)) := anyK3_t h2; cases x with | mk d0 p0 => cases p0 with | mk a0 u => have := occurs_le hs d u hx; have hm' := eAbSz_mem sigma ab d0 a0 u hm; omega
    . rename_i ps r
      cases k3or_t h with
      | inl h1 => have (.intro u (.intro hm hu)) := anyK3_t h1; have := occurs_le hs d u hu; have hm' := eTysSz_mem sigma ps u hm; omega
      | inr h2 => have := occurs_le hs d r h2; omega
    . rename_i xs; have (.intro a (.intro hm ha)) := anyK3_t h; cases a with | const _ => exact nomatch ha | ty u => have := occurs_le hs d u ha; have hm' := eArgsSz_mem sigma xs (.ty u) hm; dsimp only [applyEArg, eArgSz] at hm'; omega
    . rename_i xs; have (.intro a (.intro hm ha)) := anyK3_t h; cases a with | const _ => exact nomatch ha | ty u => have := occurs_le hs d u ha; have hm' := eArgsSz_mem sigma xs (.ty u) hm; dsimp only [applyEArg, eArgSz] at hm'; omega
def WorkSat (sigma : Nat -> ErasedTy) (w : EngEWork) : Prop :=
  forall p, List.Mem p w -> applyETy sigma p.1 = applyETy sigma p.2
def RigidId (mf : Nat) (sigma : Nat -> ErasedTy) : Prop :=
  forall v, mf <= v -> sigma v = .tvar (v - mf)
theorem zipEArgs_sound {sigma : Nat -> ErasedTy} :
    forall acc a1 a2, WorkSat sigma acc -> applyEArgs sigma a1 = applyEArgs sigma a2 ->
      exists w, engZipEArgs acc a1 a2 = some w /\ WorkSat sigma w
  | acc, [], [], ha, _ => Exists.intro acc (And.intro rfl ha)
  | _, [], _ :: _, _, he => nomatch he
  | _, _ :: _, [], _, he => nomatch he
  | acc, .ty a :: r1, .ty b :: r2, ha, he => by
    dsimp only [applyEArgs, applyEArg] at he; injection he with h1 h2; injection h1 with h1'
    exact zipEArgs_sound ((a, b) :: acc) r1 r2 (fun p hp => by cases hp with | head => exact h1' | tail _ ht => exact ha p ht) h2
  | _, .ty _ :: _, .const _ :: _, _, he => nomatch he
  | _, .const _ :: _, .ty _ :: _, _, he => nomatch he
  | acc, .const a :: r1, .const b :: r2, ha, he => by
    dsimp only [applyEArgs, applyEArg] at he; injection he with h1 h2; injection h1 with h1'; subst h1'
    have hbr : beqConstVal a a = true := by
      cases a with | int n => (cases n with | ofNat k => exact beqNat_refl k | negSucc k => exact beqNat_refl k) | bool b => cases b <;> rfl
    dsimp only [engZipEArgs]; rw [hbr]; exact zipEArgs_sound acc r1 r2 ha h2
private theorem zipEAb_sound {sigma : Nat -> ErasedTy} :
    forall acc a1 a2, WorkSat sigma acc -> applyEAb sigma a1 = applyEAb sigma a2 ->
      exists w, engZipEAb acc a1 a2 = some w /\ WorkSat sigma w
  | acc, [], [], ha, _ => Exists.intro acc (And.intro rfl ha)
  | _, [], _ :: _, _, he => nomatch he
  | _, _ :: _, [], _, he => nomatch he
  | acc, (d1, (a1, t1)) :: r1, (d2, (a2, t2)) :: r2, ha, he => by
    dsimp only [applyEAb] at he; injection he with h1 h2; injection h1 with hd hp; injection hp with ha' ht
    subst hd; subst ha'; dsimp only [engZipEAb]; rw [Nat.beq_refl, Nat.beq_refl]
    exact zipEAb_sound ((t1, t2) :: acc) r1 r2 (fun p hp => by cases hp with | head => exact ht | tail _ htl => exact ha p htl) h2
private theorem zipETys_sound {sigma : Nat -> ErasedTy} :
    forall acc a1 a2, WorkSat sigma acc -> applyETys sigma a1 = applyETys sigma a2 ->
      exists w, engZipETys acc a1 a2 = some w /\ WorkSat sigma w
  | acc, [], [], ha, _ => Exists.intro acc (And.intro rfl ha)
  | _, [], _ :: _, _, he => nomatch he
  | _, _ :: _, [], _, he => nomatch he
  | acc, a :: r1, b :: r2, ha, he => by
    dsimp only [applyETys] at he; injection he with h1 h2
    exact zipETys_sound ((a, b) :: acc) r1 r2 (fun p hp => by cases hp with | head => exact h1 | tail _ ht => exact ha p ht) h2
theorem peelETy_sound {sigma : Nat -> ErasedTy} (rest : EngEWork) (hr : WorkSat sigma rest)
    (a c : ErasedTy) (ha : engAsETvar a = none) (hc : engAsETvar c = none)
    (he : applyETy sigma a = applyETy sigma c) :
    exists w, engPeelETy rest a c = some w /\ WorkSat sigma w := by
  cases a <;> cases c <;> dsimp only [applyETy, engAsETvar] at ha hc he <;> first | (cases ha; done) | (cases hc; done) | (cases he; done) | skip
  . injection he with hp; subst hp
    dsimp only [engPeelETy]; rename_i p0; cases p0 <;> exact Exists.intro rest (And.intro rfl hr)
  . injection he with hm ht; subst hm
    dsimp only [engPeelETy]; rename_i m0 _ _; cases m0 <;> exact Exists.intro _ (And.intro rfl (fun p hp => by cases hp with | head => exact ht | tail _ h => exact hr p h))
  . injection he with hm ht; subst hm
    dsimp only [engPeelETy]; rename_i m0 _ _; cases m0 <;> exact Exists.intro _ (And.intro rfl (fun p hp => by cases hp with | head => exact ht | tail _ h => exact hr p h))
  . injection he with hi hx; subst hi
    dsimp only [engPeelETy]; rw [Nat.beq_refl]; exact zipEArgs_sound rest _ _ hr hx
  . rename_i s1 _ ta1 _ _ s2 _ ta2 _ _
    injection he with hs htr hta ha' hga; subst htr; subst ha'
    dsimp only [engPeelETy]; rw [Nat.beq_refl, Nat.beq_refl]; dsimp only [engAndB]
    have (.intro w1 (.intro hw1 hws1)) := zipEArgs_sound ((s1, s2) :: rest) ta1 ta2 (fun p hp => by cases hp with | head => exact hs | tail _ h => exact hr p h) hta
    rw [hw1]; exact zipEArgs_sound w1 _ _ hws1 hga
  . injection he with htr hta hab; subst htr
    dsimp only [engPeelETy]; rw [Nat.beq_refl]
    have (.intro w1 (.intro hw1 hws1)) := zipEArgs_sound rest _ _ hr hta
    rw [hw1]; exact zipEAb_sound w1 _ _ hws1 hab
  . injection he with hps hr'
    exact zipETys_sound _ _ _ (fun p hp => by cases hp with | head => exact hr' | tail _ h => exact hr p h) hps
  . injection he with hi hx; subst hi
    dsimp only [engPeelETy]; rw [Nat.beq_refl]; exact zipEArgs_sound rest _ _ hr hx
  . injection he with hi hx; subst hi
    dsimp only [engPeelETy]; rw [Nat.beq_refl]; exact zipEArgs_sound rest _ _ hr hx
theorem envSat_cons {sigma : Nat -> ErasedTy} {env : List (Prod Nat ErasedTy)} {v : Nat} {rhs : ErasedTy}
    (hs : EnvSat sigma env) (he : sigma v = applyETy sigma rhs) : EnvSat sigma ((v, rhs) :: env) := by
  intro w u hg; dsimp only [engAssocGet] at hg
  cases hvw : Nat.beq v w with
  | true => rw [hvw] at hg; cases hg; rw [<- Nat.eq_of_beq_eq_true hvw]; exact he
  | false => rw [hvw] at hg; exact hs w u hg
def EnvFlex (mf : Nat) (env : List (Prod Nat ErasedTy)) : Prop :=
  forall v, mf <= v -> engAssocGet env v = none
theorem envFlex_cons {mf v : Nat} {rhs : ErasedTy} {env : List (Prod Nat ErasedTy)}
    (hf : EnvFlex mf env) (hv : v < mf) : EnvFlex mf ((v, rhs) :: env) := by
  intro w hw; dsimp only [engAssocGet]
  cases hvw : Nat.beq v w with
  | true => have := Nat.eq_of_beq_eq_true hvw; omega
  | false => exact hf w hw
theorem walk_rigid {mf v : Nat} {env : List (Prod Nat ErasedTy)} (hf : EnvFlex mf env) (hv : mf <= v) :
    forall d, engWalkETy env d (.tvar v) = .tvar v
  | 0 => rfl
  | _ + 1 => by dsimp only [engWalkETy]; rw [hf v hv]
theorem occurs_lt_nonvar_pub {v : Nat} {sigma : Nat -> ErasedTy} {env : List (Prod Nat ErasedTy)}
    (hs : EnvSat sigma env) (d : Nat) (t : ErasedTy) (hnv : engAsETvar t = none)
    (h : engOccursETy v env d t = .t) : eTySz (sigma v) < eTySz (applyETy sigma t) :=
  occurs_lt_nonvar hs d t hnv h
private theorem bindVar_ne_f {mf d v : Nat} {rhs : ErasedTy} {sigma : Nat -> ErasedTy}
    {env : List (Prod Nat ErasedTy)} {rem : Nat} {k : List (Prod Nat ErasedTy) -> KRes}
    (hrig : RigidId mf sigma) (hs : EnvSat sigma env) (hnv : engAsETvar rhs = none)
    (he : sigma v = applyETy sigma rhs)
    (hk : EnvSat sigma ((v, rhs) :: env) -> v < mf -> Not ((k ((v, rhs) :: env)).val = .f)) :
    Not ((engBindVar mf d v rhs env rem k).val = .f) := by
  dsimp only [engBindVar]
  cases hlt : Nat.blt v mf with
  | false =>
    have hge : mf <= v := blt_false_le hlt
    rw [hrig v hge] at he
    cases rhs <;> dsimp only [engAsETvar, applyETy] at hnv he <;> first | (cases hnv; done) | (cases he; done)
  | true =>
    cases ho : engOccursETy v env d rhs with
    | t =>
      have hsz := occurs_lt_nonvar hs d rhs hnv ho
      rw [he] at hsz; exact False.elim (Nat.lt_irrefl _ hsz)
    | unknown => exact fun hf => nomatch hf
    | f => exact hk (envSat_cons hs he) (Nat.blt_eq.mp hlt)
private theorem unifyWork_ne_f (mf : Nat) {sigma : Nat -> ErasedTy} (hrig : RigidId mf sigma) :
    forall d rem work env, EnvSat sigma env -> EnvFlex mf env -> WorkSat sigma work -> Not ((engUnifyWork mf d rem work env).val = .f)
  | 0, _, _, _, _, _, _ => fun h => nomatch h
  | _ + 1, 0, _, _, _, _, _ => fun h => nomatch h
  | _ + 1, _ + 1, [], _, _, _, _ => fun h => nomatch h
  | d + 1, b + 1, (a0, b0) :: rest, env, hs, hfl, hw => by
    dsimp only [engUnifyWork]
    have hrest : WorkSat sigma rest := fun p hp => hw p (List.Mem.tail _ hp)
    have hpair : applyETy sigma (engWalkETy env (d + 1) a0) = applyETy sigma (engWalkETy env (d + 1) b0) := by
      rw [applyETy_walk hs, applyETy_walk hs]; exact hw (a0, b0) (List.Mem.head rest)
    generalize ha_eq : engWalkETy env (d + 1) a0 = a at hpair |-
    generalize hc_eq : engWalkETy env (d + 1) b0 = c at hpair |-
    cases hav : engAsETvar a with
    | some v1 =>
      have hva : a = .tvar v1 := by cases a <;> first | (cases hav; rfl) | cases hav
      subst hva; dsimp only [applyETy] at hpair
      cases hcv : engAsETvar c with
      | some v2 =>
        have hvc : c = .tvar v2 := by cases c <;> first | (cases hcv; rfl) | cases hcv
        subst hvc; dsimp only [applyETy] at hpair
        dsimp only [engAsETvar]; cases heq : Nat.beq v1 v2 with
        | true => exact unifyWork_ne_f mf hrig d b rest env hs hfl hrest
        | false =>
          cases hl1 : Nat.blt v1 mf with
          | true => exact unifyWork_ne_f mf hrig d b rest ((v1, .tvar v2) :: env) (envSat_cons hs hpair) (envFlex_cons hfl (Nat.blt_eq.mp hl1)) hrest
          | false =>
            dsimp only [engBindVar]
            cases hl2 : Nat.blt v2 mf with
            | false =>
              have hg1 : mf <= v1 := blt_false_le hl1
              have hg2 : mf <= v2 := blt_false_le hl2
              rw [hrig v1 hg1, hrig v2 hg2] at hpair; have hs' : v1 - mf = v2 - mf := ErasedTy.tvar.inj hpair
              have hveq : v1 = v2 := by omega
              rw [hveq, Nat.beq_refl] at heq; exact nomatch heq
            | true =>
              cases ho : engOccursETy v2 env d (.tvar v1) with
              | unknown => exact fun hf => nomatch hf
              | f => exact unifyWork_ne_f mf hrig d b rest ((v2, .tvar v1) :: env) (envSat_cons hs hpair.symm) (envFlex_cons hfl (Nat.blt_eq.mp hl2)) hrest
              | t =>
                have hg1 : mf <= v1 := blt_false_le hl1
                have hv2 : v2 < mf := Nat.blt_eq.mp hl2
                cases d with
                | zero => exact nomatch ho
                | succ d' =>
                  dsimp only [engOccursETy] at ho; rw [walk_rigid hfl hg1] at ho
                  cases h21 : Nat.beq v2 v1 with
                  | true => have := Nat.eq_of_beq_eq_true h21; omega
                  | false => simp only [h21] at ho; exact nomatch ho
      | none => dsimp only [engAsETvar]; exact bindVar_ne_f hrig hs hcv hpair fun hs' hv => unifyWork_ne_f mf hrig d b _ _ hs' (envFlex_cons hfl hv) hrest
    | none =>
      cases hcv : engAsETvar c with
      | some v2 =>
        have hvc : c = .tvar v2 := by cases c <;> first | (cases hcv; rfl) | cases hcv
        subst hvc; dsimp only [applyETy] at hpair
        dsimp only [engAsETvar]; exact bindVar_ne_f hrig hs hav hpair.symm fun hs' hv => unifyWork_ne_f mf hrig d b _ _ hs' (envFlex_cons hfl hv) hrest
      | none =>
        have (.intro w (.intro hpw hws)) := peelETy_sound rest hrest a c hav hcv hpair
        rw [hpw]; exact unifyWork_ne_f mf hrig d b w env hs hfl hws
section
variable (ar off rig : Nat) (sig tau : Nat -> ErasedTy)
  (hlt : forall i, i < ar -> sig i = tau (off + i)) (hge : forall i, ar <= i -> sig i = tau (rig + i))
set_option linter.unusedSectionVars false
include hlt hge
mutual
  theorem shiftEA : forall a, applyEArg tau (engShiftEArg ar off rig a) = applyEArg sig a
    | .ty t => congrArg ErasedArg.ty (shiftET t) | .const _ => rfl
  theorem shiftEAs : forall xs, applyEArgs tau (engShiftEArgs ar off rig xs) = applyEArgs sig xs
    | [] => rfl | a :: r => by dsimp only [engShiftEArgs, applyEArgs]; rw [shiftEA a, shiftEAs r]
  theorem shiftEAb : forall ab, applyEAb tau (engShiftEAb ar off rig ab) = applyEAb sig ab
    | [] => rfl | (_, (_, t)) :: r => by dsimp only [engShiftEAb, applyEAb]; rw [shiftET t, shiftEAb r]
  theorem shiftET : forall t, applyETy tau (engShiftETy ar off rig t) = applyETy sig t
    | .prim _ => rfl | .ref _ t => congrArg _ (shiftET t) | .rawPtr _ t => congrArg _ (shiftET t)
    | .adt _ xs => congrArg _ (shiftEAs xs) | .opaqueRef _ xs => congrArg _ (shiftEAs xs) | .closureRef _ xs => congrArg _ (shiftEAs xs)
    | .proj s _ ta _ ga => by dsimp only [engShiftETy, applyETy]; rw [shiftET s, shiftEAs ta, shiftEAs ga]
    | .dynTrait _ ta ab => by dsimp only [engShiftETy, applyETy]; rw [shiftEAs ta, shiftEAb ab]
    | .fnPtr ps r => by dsimp only [engShiftETy, applyETy]; rw [shiftETs ps, shiftET r]
    | .tvar i => by
      dsimp only [engShiftETy, applyETy]; cases hb : Nat.blt i ar with
      | true => exact (hlt i (Nat.blt_eq.mp hb)).symm
      | false => exact (hge i (blt_false_le hb)).symm
  theorem shiftETs : forall ts, applyETys tau (engShiftETys ar off rig ts) = applyETys sig ts
    | [] => rfl | t :: r => by dsimp only [engShiftETys, applyETys]; rw [shiftET t, shiftETs r]
end
end
def BindExt (e1 e2 : List (Prod Nat ErasedTy)) : Prop :=
  forall k u, engAssocGet e1 k = some u -> engAssocGet e2 k = some u
def BindMap (ar : Nat) (e : List (Prod Nat ErasedTy)) (k : Nat) : ErasedTy :=
  if Nat.blt k ar then match engAssocGet e k with | some u => u | none => .tvar k else .tvar k
private theorem matchTvar_eq (ar i : Nat) (tgt : ErasedTy) (env : List (Prod Nat ErasedTy))
    (hlt : Nat.blt i ar = true) :
    matchErasedTy ar (.tvar i) tgt env =
      match engAssocGet env i with
      | none => some ((i, tgt) :: env)
      | some prev => match beqErasedTy prev tgt with | true => some env | false => none := by
  dsimp only [matchErasedTy]; rw [hlt]
  suffices h : forall e, engAssocGet e i = _ by
    exact congrArg (fun o => match o with | none => some ((i, tgt) :: env) | some prev => match beqErasedTy prev tgt with | true => some env | false => none) (h env).symm
  intro e; induction e with
  | nil => rfl
  | cons p r ih =>
    cases p with | mk j v =>
      change (match Nat.beq j i with | true => some v | false => engAssocGet r i) =
             (match Nat.beq j i with | true => some v | false => _)
      cases Nat.beq j i with | true => rfl | false => exact ih
private theorem bindExt_trans {a b c : List (Prod Nat ErasedTy)} (h1 : BindExt a b) (h2 : BindExt b c) : BindExt a c :=
  fun k u h => h2 k u (h1 k u h)
section
variable (ar : Nat)
mutual
  theorem mEA : forall a b e1 e2, matchErasedArg ar a b e1 = some e2 -> BindExt e1 e2 /\ forall ef, BindExt e2 ef -> applyEArg (BindMap ar ef) a = b
    | .ty a, .ty b, e1, e2, h => let r := mET a b e1 e2 h; And.intro r.1 fun ef hf => congrArg ErasedArg.ty (r.2 ef hf)
    | .const a, .const b, e1, e2, h => by
      change (match beqErasedArg (.const a) (.const b) with | true => some e1 | false => none) = some e2 at h
      cases hb : beqErasedArg (.const a) (.const b) <;> simp only [hb] at h <;> first | (cases h; done) | skip
      cases h; exact And.intro (fun _ _ x => x) fun _ _ => beqErasedArg_eq _ _ hb
    | .ty _, .const _, _, _, h | .const _, .ty _, _, _, h => nomatch h
  theorem mEAs : forall a b e1 e2, matchErasedArgs ar a b e1 = some e2 -> BindExt e1 e2 /\ forall ef, BindExt e2 ef -> applyEArgs (BindMap ar ef) a = b
    | [], [], e1, e2, h => by cases h; exact And.intro (fun _ _ x => x) fun _ _ => rfl
    | a :: r1, b :: r2, e1, e2, h => by
      change (match matchErasedArg ar a b e1 with | none => none | some em => matchErasedArgs ar r1 r2 em) = some e2 at h
      cases hm : matchErasedArg ar a b e1 <;> simp only [hm] at h <;> first | (cases h; done) | skip
      rename_i em; let x := mEA a b e1 em hm; let y := mEAs r1 r2 em e2 h
      exact And.intro (bindExt_trans x.1 y.1) fun ef hf => by dsimp only [applyEArgs]; rw [x.2 ef (bindExt_trans y.1 hf), y.2 ef hf]
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => nomatch h
  theorem mEAb : forall a b e1 e2, matchErasedAbinds ar a b e1 = some e2 -> BindExt e1 e2 /\ forall ef, BindExt e2 ef -> applyEAb (BindMap ar ef) a = b
    | [], [], e1, e2, h => by cases h; exact And.intro (fun _ _ x => x) fun _ _ => rfl
    | (d1, (a1, t1)) :: r1, (d2, (a2, t2)) :: r2, e1, e2, h => by
      change (match Nat.beq d1 d2 with | false => none | true => match Nat.beq a1 a2 with | false => none | true => match matchErasedTy ar t1 t2 e1 with | none => none | some em => matchErasedAbinds ar r1 r2 em) = some e2 at h
      cases hd : Nat.beq d1 d2 <;> simp only [hd] at h <;> first | (cases h; done) | skip; cases ha : Nat.beq a1 a2 <;> simp only [ha] at h <;> first | (cases h; done) | skip
      cases hm : matchErasedTy ar t1 t2 e1 <;> simp only [hm] at h <;> first | (cases h; done) | skip
      rename_i em; let x := mET t1 t2 e1 em hm; let y := mEAb r1 r2 em e2 h
      exact And.intro (bindExt_trans x.1 y.1) fun ef hf => by dsimp only [applyEAb]; rw [Nat.eq_of_beq_eq_true hd, Nat.eq_of_beq_eq_true ha, x.2 ef (bindExt_trans y.1 hf), y.2 ef hf]
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => nomatch h
  theorem mETs : forall a b e1 e2, matchErasedTys ar a b e1 = some e2 -> BindExt e1 e2 /\ forall ef, BindExt e2 ef -> applyETys (BindMap ar ef) a = b
    | [], [], e1, e2, h => by cases h; exact And.intro (fun _ _ x => x) fun _ _ => rfl
    | a :: r1, b :: r2, e1, e2, h => by
      change (match matchErasedTy ar a b e1 with | none => none | some em => matchErasedTys ar r1 r2 em) = some e2 at h
      cases hm : matchErasedTy ar a b e1 <;> simp only [hm] at h <;> first | (cases h; done) | skip
      rename_i em; let x := mET a b e1 em hm; let y := mETs r1 r2 em e2 h
      exact And.intro (bindExt_trans x.1 y.1) fun ef hf => by dsimp only [applyETys]; rw [x.2 ef (bindExt_trans y.1 hf), y.2 ef hf]
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => nomatch h
  theorem mET : forall a b e1 e2, matchErasedTy ar a b e1 = some e2 -> BindExt e1 e2 /\ forall ef, BindExt e2 ef -> applyETy (BindMap ar ef) a = b
    | .tvar i, tgt, e1, e2, h => by
      cases hlt : Nat.blt i ar with
      | true =>
        rw [matchTvar_eq ar i tgt e1 hlt] at h
        cases hg : engAssocGet e1 i <;> simp only [hg] at h <;> first | (cases h; done) | skip
        . cases h; refine And.intro (fun k u hk => ?_) fun ef hf => ?_
          . dsimp only [engAssocGet]; cases hik : Nat.beq i k with
            | true => rw [Nat.eq_of_beq_eq_true hik, hk] at hg; exact nomatch hg
            | false => exact hk
          . simp only [applyETy, BindMap, hlt, ite_true, hf i tgt (by dsimp only [engAssocGet]; rw [Nat.beq_refl])]
        . rename_i prev; cases hb : beqErasedTy prev tgt <;> simp only [hb] at h <;> first | (cases h; done) | skip
          cases h; exact And.intro (fun _ _ x => x) fun ef hf => by
            simp only [applyETy, BindMap, hlt, ite_true, hf i prev hg]; exact beqErasedTy_eq _ _ hb
      | false =>
        match tgt, h with
        | .tvar j, h =>
          change (match Nat.blt i ar with | true => _ | false => match Nat.beq i j with | true => some e1 | false => none) = some e2 at h
          rw [hlt] at h; cases hb : Nat.beq i j <;> simp only [hb] at h <;> first | (cases h; done) | skip
          cases h; exact And.intro (fun _ _ x => x) fun _ _ => by have hij := Nat.eq_of_beq_eq_true hb; subst hij; simp only [applyETy, BindMap, hlt, Bool.false_eq_true, ite_false]
        | .prim .., h | .ref .., h | .rawPtr .., h | .adt .., h | .proj .., h
        | .dynTrait .., h | .fnPtr .., h | .opaqueRef .., h | .closureRef .., h =>
          dsimp only [matchErasedTy] at h; simp only [hlt] at h; exact nomatch h
    | .prim p1, .prim p2, e1, e2, h => by
      change (match beqErasedTy (.prim p1) (.prim p2) with | true => some e1 | false => none) = some e2 at h
      cases hb : beqErasedTy (.prim p1) (.prim p2) <;> simp only [hb] at h <;> first | (cases h; done) | skip
      cases h; exact And.intro (fun _ _ x => x) fun _ _ => beqErasedTy_eq _ _ hb
    | .ref m1 t1, .ref m2 t2, e1, e2, h => by
      cases m1 <;> cases m2 <;> try (dsimp only [matchErasedTy] at h; cases h)
      all_goals (let r := mET t1 t2 e1 e2 h; exact And.intro r.1 fun ef hf => congrArg _ (r.2 ef hf))
    | .rawPtr m1 t1, .rawPtr m2 t2, e1, e2, h => by
      cases m1 <;> cases m2 <;> try (dsimp only [matchErasedTy] at h; cases h)
      all_goals (let r := mET t1 t2 e1 e2 h; exact And.intro r.1 fun ef hf => congrArg _ (r.2 ef hf))
    | .adt i1 a1, .adt i2 a2, e1, e2, h => by
      change (match Nat.beq i1 i2 with | true => matchErasedArgs ar a1 a2 e1 | false => none) = some e2 at h
      cases hb : Nat.beq i1 i2 <;> simp only [hb] at h <;> first | (cases h; done) | skip
      let r := mEAs a1 a2 e1 e2 h; exact And.intro r.1 fun ef hf => by dsimp only [applyETy]; rw [Nat.eq_of_beq_eq_true hb, r.2 ef hf]
    | .opaqueRef i1 a1, .opaqueRef i2 a2, e1, e2, h => by
      change (match Nat.beq i1 i2 with | true => matchErasedArgs ar a1 a2 e1 | false => none) = some e2 at h
      cases hb : Nat.beq i1 i2 <;> simp only [hb] at h <;> first | (cases h; done) | skip
      let r := mEAs a1 a2 e1 e2 h; exact And.intro r.1 fun ef hf => by dsimp only [applyETy]; rw [Nat.eq_of_beq_eq_true hb, r.2 ef hf]
    | .closureRef i1 a1, .closureRef i2 a2, e1, e2, h => by
      change (match Nat.beq i1 i2 with | true => matchErasedArgs ar a1 a2 e1 | false => none) = some e2 at h
      cases hb : Nat.beq i1 i2 <;> simp only [hb] at h <;> first | (cases h; done) | skip
      let r := mEAs a1 a2 e1 e2 h; exact And.intro r.1 fun ef hf => by dsimp only [applyETy]; rw [Nat.eq_of_beq_eq_true hb, r.2 ef hf]
    | .proj s1 tr1 ta1 as1 ga1, .proj s2 tr2 ta2 as2 ga2, e1, e2, h => by
      change (match Nat.beq tr1 tr2 with | false => none | true => match Nat.beq as1 as2 with | false => none | true => match matchErasedTy ar s1 s2 e1 with | none => none | some ea => match matchErasedArgs ar ta1 ta2 ea with | none => none | some eb => matchErasedArgs ar ga1 ga2 eb) = some e2 at h
      cases ht : Nat.beq tr1 tr2 <;> simp only [ht] at h <;> first | (cases h; done) | skip; cases ha : Nat.beq as1 as2 <;> simp only [ha] at h <;> first | (cases h; done) | skip
      cases hs : matchErasedTy ar s1 s2 e1 <;> simp only [hs] at h <;> first | (cases h; done) | skip
      rename_i ea; cases hta : matchErasedArgs ar ta1 ta2 ea <;> simp only [hta] at h <;> first | (cases h; done) | skip
      rename_i eb; let rs := mET s1 s2 e1 ea hs; let rt := mEAs ta1 ta2 ea eb hta; let rg := mEAs ga1 ga2 eb e2 h
      exact And.intro (bindExt_trans rs.1 (bindExt_trans rt.1 rg.1)) fun ef hf => by
        dsimp only [applyETy]; rw [Nat.eq_of_beq_eq_true ht, Nat.eq_of_beq_eq_true ha, rs.2 ef (bindExt_trans rt.1 (bindExt_trans rg.1 hf)), rt.2 ef (bindExt_trans rg.1 hf), rg.2 ef hf]
    | .dynTrait tr1 ta1 ab1, .dynTrait tr2 ta2 ab2, e1, e2, h => by
      change (match Nat.beq tr1 tr2 with | false => none | true => match matchErasedArgs ar ta1 ta2 e1 with | none => none | some ea => matchErasedAbinds ar ab1 ab2 ea) = some e2 at h
      cases ht : Nat.beq tr1 tr2 <;> simp only [ht] at h <;> first | (cases h; done) | skip; cases hta : matchErasedArgs ar ta1 ta2 e1 <;> simp only [hta] at h <;> first | (cases h; done) | skip
      rename_i ea; let rt := mEAs ta1 ta2 e1 ea hta; let rb := mEAb ab1 ab2 ea e2 h
      exact And.intro (bindExt_trans rt.1 rb.1) fun ef hf => by dsimp only [applyETy]; rw [Nat.eq_of_beq_eq_true ht, rt.2 ef (bindExt_trans rb.1 hf), rb.2 ef hf]
    | .fnPtr ps1 r1, .fnPtr ps2 r2, e1, e2, h => by
      change (match matchErasedTys ar ps1 ps2 e1 with | none => none | some ea => matchErasedTy ar r1 r2 ea) = some e2 at h
      cases hp : matchErasedTys ar ps1 ps2 e1 <;> simp only [hp] at h <;> first | (cases h; done) | skip
      rename_i ea; let rp := mETs ps1 ps2 e1 ea hp; let rr := mET r1 r2 ea e2 h
      exact And.intro (bindExt_trans rp.1 rr.1) fun ef hf => by dsimp only [applyETy]; rw [rp.2 ef (bindExt_trans rr.1 hf), rr.2 ef hf]
    | .prim _, .ref .., _, _, h | .prim _, .rawPtr .., _, _, h | .prim _, .adt .., _, _, h | .prim _, .tvar _, _, _, h | .prim _, .proj .., _, _, h | .prim _, .dynTrait .., _, _, h | .prim _, .fnPtr .., _, _, h | .prim _, .opaqueRef .., _, _, h | .prim _, .closureRef .., _, _, h
    | .ref .., .prim _, _, _, h | .ref .., .rawPtr .., _, _, h | .ref .., .adt .., _, _, h | .ref .., .tvar _, _, _, h | .ref .., .proj .., _, _, h | .ref .., .dynTrait .., _, _, h | .ref .., .fnPtr .., _, _, h | .ref .., .opaqueRef .., _, _, h | .ref .., .closureRef .., _, _, h
    | .rawPtr .., .prim _, _, _, h | .rawPtr .., .ref .., _, _, h | .rawPtr .., .adt .., _, _, h | .rawPtr .., .tvar _, _, _, h | .rawPtr .., .proj .., _, _, h | .rawPtr .., .dynTrait .., _, _, h | .rawPtr .., .fnPtr .., _, _, h | .rawPtr .., .opaqueRef .., _, _, h | .rawPtr .., .closureRef .., _, _, h
    | .adt .., .prim _, _, _, h | .adt .., .ref .., _, _, h | .adt .., .rawPtr .., _, _, h | .adt .., .tvar _, _, _, h | .adt .., .proj .., _, _, h | .adt .., .dynTrait .., _, _, h | .adt .., .fnPtr .., _, _, h | .adt .., .opaqueRef .., _, _, h | .adt .., .closureRef .., _, _, h
    | .proj .., .prim _, _, _, h | .proj .., .ref .., _, _, h | .proj .., .rawPtr .., _, _, h | .proj .., .adt .., _, _, h | .proj .., .tvar _, _, _, h | .proj .., .dynTrait .., _, _, h | .proj .., .fnPtr .., _, _, h | .proj .., .opaqueRef .., _, _, h | .proj .., .closureRef .., _, _, h
    | .dynTrait .., .prim _, _, _, h | .dynTrait .., .ref .., _, _, h | .dynTrait .., .rawPtr .., _, _, h | .dynTrait .., .adt .., _, _, h | .dynTrait .., .tvar _, _, _, h | .dynTrait .., .proj .., _, _, h | .dynTrait .., .fnPtr .., _, _, h | .dynTrait .., .opaqueRef .., _, _, h | .dynTrait .., .closureRef .., _, _, h
    | .fnPtr .., .prim _, _, _, h | .fnPtr .., .ref .., _, _, h | .fnPtr .., .rawPtr .., _, _, h | .fnPtr .., .adt .., _, _, h | .fnPtr .., .tvar _, _, _, h | .fnPtr .., .proj .., _, _, h | .fnPtr .., .dynTrait .., _, _, h | .fnPtr .., .opaqueRef .., _, _, h | .fnPtr .., .closureRef .., _, _, h
    | .opaqueRef .., .prim _, _, _, h | .opaqueRef .., .ref .., _, _, h | .opaqueRef .., .rawPtr .., _, _, h | .opaqueRef .., .adt .., _, _, h | .opaqueRef .., .tvar _, _, _, h | .opaqueRef .., .proj .., _, _, h | .opaqueRef .., .dynTrait .., _, _, h | .opaqueRef .., .fnPtr .., _, _, h | .opaqueRef .., .closureRef .., _, _, h
    | .closureRef .., .prim _, _, _, h | .closureRef .., .ref .., _, _, h | .closureRef .., .rawPtr .., _, _, h | .closureRef .., .adt .., _, _, h | .closureRef .., .tvar _, _, _, h | .closureRef .., .proj .., _, _, h | .closureRef .., .dynTrait .., _, _, h | .closureRef .., .fnPtr .., _, _, h | .closureRef .., .opaqueRef .., _, _, h => nomatch h
end
end
theorem matchImplHeader_inst {im : ImplDef} {es : ErasedTy} {tr : TraitId} {ea : List ErasedArg}
    (h : matchImplHeader im es tr ea = true) :
    im.isNeg = false /\ im.traitId = tr /\
    exists sig : Nat -> ErasedTy, (forall k, im.arityTy <= k -> sig k = .tvar k) /\
      applyETy sig (eraseTy im.selfTy) = es /\ applyEArgs sig (eraseArgs im.targs) = ea := by
  dsimp only [matchImplHeader] at h
  cases hn : im.isNeg with
  | true => rw [hn] at h; exact nomatch h
  | false =>
    rw [hn] at h; cases ht : Nat.beq im.traitId tr with
    | false => rw [ht] at h; exact nomatch h
    | true =>
      rw [ht] at h; cases h1 : matchErasedTy im.arityTy (eraseTy im.selfTy) es [] with
      | none => simp only [h1] at h; exact nomatch h
      | some e1 =>
        simp only [h1] at h; cases h2 : matchErasedArgs im.arityTy (eraseArgs im.targs) ea e1 with
        | none => simp only [h2] at h; exact nomatch h
        | some e2 =>
          let r1 := mET im.arityTy _ _ _ _ h1
          let r2 := mEAs im.arityTy _ _ _ _ h2
          refine And.intro rfl (And.intro (Nat.eq_of_beq_eq_true ht) (Exists.intro (BindMap im.arityTy e2) (And.intro ?_ (And.intro (r1.2 e2 r2.1) (r2.2 e2 fun _ _ x => x)))))
          intro k hk; simp only [BindMap, blt_false_of_le hk, Bool.false_eq_true, ite_false]
theorem pairDisjoint_inst_false {d rem : Nat} {c : FailCode} {a1 a2 : Nat}
    {s1 s2 : Ty} {ta1 ta2 : List GenericArg} {es : ErasedTy} {ea : List ErasedArg}
    (hd : (engCheckPairDisjoint d c a1 a2 s1 ta1 s2 ta2 rem).val = .t)
    {sig1 sig2 : Nat -> ErasedTy}
    (hr1 : forall k, a1 <= k -> sig1 k = .tvar k) (hs1 : applyETy sig1 (eraseTy s1) = es) (ha1 : applyEArgs sig1 (eraseArgs ta1) = ea)
    (hr2 : forall k, a2 <= k -> sig2 k = .tvar k) (hs2 : applyETy sig2 (eraseTy s2) = es) (ha2 : applyEArgs sig2 (eraseArgs ta2) = ea) : False := by
  let mf := a1 + a2
  let tau : Nat -> ErasedTy := fun v => if Nat.blt v a1 then sig1 v else if Nat.blt v mf then sig2 (v - a1) else .tvar (v - mf)
  have h1l : forall i, i < a1 -> sig1 i = tau (0 + i) := fun i hi => by simp only [tau, Nat.zero_add, Nat.blt_eq.mpr hi, ite_true]
  have h1g : forall i, a1 <= i -> sig1 i = tau (mf + i) := fun i hi => by
    simp only [tau, blt_false_of_le (by omega : a1 <= mf + i), blt_false_of_le (by omega : mf <= mf + i), Bool.false_eq_true, ite_false, Nat.add_sub_cancel_left]; exact hr1 i hi
  have h2l : forall i, i < a2 -> sig2 i = tau (a1 + i) := fun i hi => by
    simp only [tau, blt_false_of_le (by omega : a1 <= a1 + i), Nat.blt_eq.mpr (by omega : a1 + i < mf), Bool.false_eq_true, ite_false, ite_true, Nat.add_sub_cancel_left]
  have h2g : forall i, a2 <= i -> sig2 i = tau (mf + i) := fun i hi => by
    simp only [tau, blt_false_of_le (by omega : a1 <= mf + i), blt_false_of_le (by omega : mf <= mf + i), Bool.false_eq_true, ite_false, Nat.add_sub_cancel_left]; exact hr2 i hi
  have hrig : RigidId mf tau := fun v hv => by
    simp only [tau, blt_false_of_le (by omega : a1 <= v), blt_false_of_le hv, Bool.false_eq_true, ite_false]
  have hbase : WorkSat tau [(engShiftETy a1 0 mf (eraseTy s1), engShiftETy a2 a1 mf (eraseTy s2))] := by
    intro q hq; cases hq with
    | head => rw [shiftET a1 0 mf sig1 tau h1l h1g, shiftET a2 a1 mf sig2 tau h2l h2g, hs1, hs2]
    | tail _ ht => exact nomatch ht
  have (.intro w (.intro hw hws)) := zipEArgs_sound [(engShiftETy a1 0 mf (eraseTy s1), engShiftETy a2 a1 mf (eraseTy s2))] (engShiftEArgs a1 0 mf (eraseArgs ta1)) (engShiftEArgs a2 a1 mf (eraseArgs ta2)) hbase (by rw [shiftEAs a1 0 mf sig1 tau h1l h1g, shiftEAs a2 a1 mf sig2 tau h2l h2g, ha1, ha2])
  dsimp only [engCheckPairDisjoint] at hd; rw [hw] at hd
  cases hu : engUnifyWork (a1 + a2) d rem w [] with | mk vu _ _ =>
  simp only [hu] at hd; cases vu with
  | t | unknown => exact nomatch hd
  | f => exact unifyWork_ne_f mf hrig d rem w [] (fun _ _ h => nomatch h) (fun _ _ => rfl) hws (by change (engUnifyWork (a1 + a2) d rem w []).val = .f; rw [hu])
theorem pairDisjoint_sound {d rem : Nat} {c : FailCode} {im1 im2 : ImplDef} {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg}
    (hd : (engCheckPairDisjoint d c im1.arityTy im2.arityTy im1.selfTy im1.targs im2.selfTy im2.targs rem).val = .t)
    (hm1 : matchImplHeader im1 es tr ea = true) (hm2 : matchImplHeader im2 es tr ea = true) : False := by
  have (.intro _ (.intro _ (.intro s1 (.intro hr1 (.intro hs1 ha1))))) := matchImplHeader_inst hm1
  have (.intro _ (.intro _ (.intro s2 (.intro hr2 (.intro hs2 ha2))))) := matchImplHeader_inst hm2
  exact pairDisjoint_inst_false hd hr1 hs1 ha1 hr2 hs2 ha2
private theorem cohInner_sound (core : EngCore) (d : Nat) (impls : Array ImplDef) (im1 : ImplDef) :
    forall cnt j rem, (engCheckCohInner core d impls im1 j rem cnt).val = .t ->
      forall k, j <= k -> k < j + cnt -> forall tr es ea,
        Not (matchImplHeader im1 es tr ea = true /\ matchImplHeader (impls.getD k engDImpl) es tr ea = true)
  | 0, _, _, _, _, h1, h2, _, _, _ => False.elim (Nat.not_lt_of_ge h1 h2)
  | cnt + 1, j, rem, h, k, hlo, hhi, tr, es, ea => by
    dsimp only [engCheckCohInner] at h; have (.intro hs hrest) := engKAnd_t h
    cases Nat.eq_or_lt_of_le hlo with
    | inr hlt => exact cohInner_sound core d impls im1 cnt (j + 1) _ hrest k hlt (by omega) tr es ea
    | inl heq =>
      subst heq; intro (.intro hm1 hm2)
      have (.intro hn1 (.intro ht1 _)) := matchImplHeader_inst hm1
      have (.intro hn2 (.intro ht2 _)) := matchImplHeader_inst hm2
      rw [hn1, hn2, ht1, ht2, Nat.beq_refl] at hs
      exact pairDisjoint_sound (engKAnd_t hs).1 hm1 hm2
private theorem cohOuter_sound (core : EngCore) (d : Nat) (impls : Array ImplDef) :
    forall cnt i rem, (engCheckCohOuter core d impls i rem cnt).val = .t ->
      forall a b, i <= a -> a < b -> b < i + cnt -> forall tr es ea,
        Not (matchImplHeader (impls.getD a engDImpl) es tr ea = true /\ matchImplHeader (impls.getD b engDImpl) es tr ea = true)
  | 0, _, _, _, _, _, h1, h2, h3, _, _, _ => False.elim (by omega)
  | cnt + 1, i, rem, h, a, b, ha, hab, hb, tr, es, ea => by
    dsimp only [engCheckCohOuter] at h; have (.intro hi hrest) := engKAnd_t h
    cases Nat.eq_or_lt_of_le ha with
    | inl heq => subst heq; exact cohInner_sound core d impls _ cnt (i + 1) rem hi b hab (by omega) tr es ea
    | inr hlt => exact cohOuter_sound core d impls cnt (i + 1) _ hrest a b hlt hab (by omega) tr es ea
theorem cohRes_sound {p : Prog} {core : EngCore} {d rem : Nat}
    (h : (engCheckCohOuter core d p.impls 0 rem p.impls.size).val = .t) :
    CoherentErased p (defaultTraitSystem p) := by
  refine coherentErased_of_prog (defaultTraitSystem p) fun i j hi hj hne tr es ea hboth => ?_
  have ho := cohOuter_sound core d p.impls p.impls.size 0 rem h
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt => exact ho i j (Nat.zero_le i) hlt (by omega) tr es ea hboth
  | inr hgt => exact ho j i (Nat.zero_le j) hgt (by omega) tr es ea (And.intro hboth.2 hboth.1)

end MiniRustTy
