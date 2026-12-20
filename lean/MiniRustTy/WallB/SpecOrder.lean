/-
  MiniRustTy.WallB.SpecOrder
  Two-tier erased specificity order (`SpecLt`), relative `AlwaysApplicable`
  (`SubstAlwaysApplicable`), transitive `SpecSafeTrait`, `SynthDyn`,
  `LatticeMeetOk`, `CoherentWallBProg`, and `wallB_erasure_lifting`.
  Imports ONLY Rules and WallB.SubstLift (zero Checker/Soundness imports).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.Rules
import MiniRustTy.WallB.SubstLift

namespace MiniRustTy

/- 1. Defaults, list quantifiers, and erased predicates (`[]` axioms) -/
def wbDefaultImpl : ImplDef :=
  { isNeg := false, isDefault := false, isMinSpec := false, isBuiltin := false,
    arityLt := 0, arityTy := 0, selfTy := .prim .unit, traitId := 0,
    targs := [], clauses := [], abinds := [] }

def implAt (P : Prog) (i : Nat) : ImplDef := P.impls.getD i wbDefaultImpl

def wbAll {a : Type} (f : a -> Bool) : List a -> Bool
  | [] => true | x :: r => wbAnd (f x) (wbAll f r)

def wbAny {a : Type} (f : a -> Bool) : List a -> Bool
  | [] => false | x :: r => wbOr (f x) (wbAny f r)

theorem wbAll_true {a : Type} {f : a -> Bool} :
    forall {xs : List a}, wbAll f xs = true -> forall x, List.Mem x xs -> f x = true
  | [], _, _, m => nomatch m
  | y :: _, h, x, m =>
    let .intro h1 h2 := wbAnd_true h
    match m with | .head _ => h1 | .tail _ mt => wbAll_true h2 x mt

theorem wbAll_of_forall {a : Type} {f : a -> Bool} :
    forall {xs : List a}, (forall x, List.Mem x xs -> f x = true) -> wbAll f xs = true
  | [], _ => rfl
  | y :: r, h => by
    dsimp only [wbAll]; rw [h y (List.Mem.head r)]
    exact wbAll_of_forall fun x mx => h x (List.Mem.tail y mx)

theorem wbAny_true {a : Type} {f : a -> Bool} :
    forall {xs : List a}, wbAny f xs = true -> exists x, List.Mem x xs /\ f x = true
  | [], h => nomatch h
  | y :: r, h => match wbOr_true h with
    | .inl h1 => Exists.intro y (And.intro (List.Mem.head r) h1)
    | .inr h2 => let .intro x hx := wbAny_true h2; Exists.intro x (And.intro (List.Mem.tail y hx.1) hx.2)

theorem wbAny_of_exists {a : Type} {f : a -> Bool} :
    forall {xs : List a} {x : a}, List.Mem x xs -> f x = true -> wbAny f xs = true
  | [], _, m, _ => nomatch m
  | y :: r, x, m, hx => by
    dsimp only [wbAny]
    cases m with
    | head => rw [hx]; rfl
    | tail _ mt => rw [wbAny_of_exists mt hx]; cases f y <;> rfl

inductive ErasedPred where
  | sized : ErasedTy -> ErasedPred
  | traitBound : ErasedTy -> TraitId -> List ErasedArg -> ErasedPred
  | other : ErasedPred

def erasePred : Pred -> ErasedPred
  | .sized t => .sized (eraseTy t)
  | .traitBound s (.mk (.mk 0 []) tr ta []) => .traitBound (eraseTy s) tr (eraseArgs ta)
  | .traitBound _ (.mk (.mk 0 []) _ _ (_ :: _))
  | .traitBound _ (.mk (.mk 0 (_ :: _)) _ _ _)
  | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _)
  | .outlivesLt .. | .outlivesTy .. | .projEq .. | .wf .. | .forAll .. | .impossible => .other

def erasePreds : List Pred -> List ErasedPred
  | [] => [] | p :: r => erasePred p :: erasePreds r

def beqErasedPred : ErasedPred -> ErasedPred -> Bool
  | .sized t1 => fun | .sized t2 => beqErasedTy t1 t2 | .traitBound .. | .other => false
  | .traitBound s1 tr1 a1 => fun
    | .traitBound s2 tr2 a2 => wbAnd (Nat.beq tr1 tr2) (wbAnd (beqErasedTy s1 s2) (beqErasedArgs a1 a2))
    | .sized _ | .other => false
  | .other => fun | .other => true | .sized _ | .traitBound .. => false

def wbApplyEPred (sig : Nat -> ErasedTy) : ErasedPred -> ErasedPred
  | .sized t => .sized (wbApplyETy sig t)
  | .traitBound s tr a => .traitBound (wbApplyETy sig s) tr (wbApplyEArgs sig a)
  | .other => .other

def wbEPredClosed (ar : Nat) : ErasedPred -> Bool
  | .sized t => wbETyClosed ar t
  | .traitBound s _ a => wbAnd (wbETyClosed ar s) (wbEArgsClosed ar a)
  | .other => true

def wbEPredsClosed (ar : Nat) : List Pred -> Bool
  | [] => true | p :: r => wbAnd (wbEPredClosed ar (erasePred p)) (wbEPredsClosed ar r)

def wbEPredIsSpec : ErasedPred -> Bool
  | .other => false | .sized _ | .traitBound .. => true

def wbEPredIn (ep : ErasedPred) : List ErasedPred -> Bool
  | [] => false | q :: r => wbOr (beqErasedPred ep q) (wbEPredIn ep r)

def wbEPredsSub (sig : Nat -> ErasedTy) (src dst : List Pred) : Bool :=
  wbAll (fun p => wbEPredIn (wbApplyEPred sig (erasePred p)) (erasePreds dst)) src

mutual
  def wbCollectEArgTvars : ErasedArg -> List Nat
    | .ty t => wbCollectETyTvars t | .const _ => []
  def wbCollectEArgsTvars : List ErasedArg -> List Nat
    | [] => [] | a :: r => wbCollectEArgTvars a ++ wbCollectEArgsTvars r
  def wbCollectEAbTvars : List (Prod TraitId (Prod AssocId ErasedTy)) -> List Nat
    | [] => [] | (_, (_, t)) :: r => wbCollectETyTvars t ++ wbCollectEAbTvars r
  def wbCollectETyTvars : ErasedTy -> List Nat
    | .prim _ => [] | .tvar v => [v]
    | .ref _ u | .rawPtr _ u => wbCollectETyTvars u
    | .adt _ a | .opaqueRef _ a | .closureRef _ a => wbCollectEArgsTvars a
    | .proj s _ ta _ ga => wbCollectETyTvars s ++ wbCollectEArgsTvars ta ++ wbCollectEArgsTvars ga
    | .dynTrait _ ta ab => wbCollectEArgsTvars ta ++ wbCollectEAbTvars ab
    | .fnPtr ps r => wbCollectETysTvars ps ++ wbCollectETyTvars r
  def wbCollectETysTvars : List ErasedTy -> List Nat
    | [] => [] | t :: r => wbCollectETyTvars t ++ wbCollectETysTvars r
end

def wbEPredTvars : ErasedPred -> List Nat
  | .sized t => wbCollectETyTvars t
  | .traitBound s _ a => wbCollectETyTvars s ++ wbCollectEArgsTvars a
  | .other => []

def wbHeaderTvars (im : ImplDef) : List Nat :=
  wbCollectETyTvars (eraseTy im.selfTy) ++ wbCollectEArgsTvars (eraseArgs im.targs)

def wbHeaderClosed (im : ImplDef) : Bool :=
  wbAnd (wbETyClosed im.arityTy (eraseTy im.selfTy))
    (wbAnd (wbEArgsClosed im.arityTy (eraseArgs im.targs)) (wbEPredsClosed im.arityTy im.clauses))

def wbHeaderCoversClauses (im : ImplDef) : Bool :=
  let hvs := wbHeaderTvars im
  wbAll (fun p => wbAll (fun v => memNat v hvs) (wbEPredTvars (erasePred p))) im.clauses

theorem beqErasedPred_eq : forall a b, beqErasedPred a b = true -> a = b
  | .sized t1, .sized t2, h => congrArg ErasedPred.sized (beqErasedTy_eq t1 t2 h)
  | .traitBound s1 tr1 a1, .traitBound s2 tr2 a2, h => by
    let .intro ht h2 := wbAnd_true h; let .intro hs ha := wbAnd_true h2
    rw [Nat.eq_of_beq_eq_true ht, beqErasedTy_eq s1 s2 hs, beqErasedArgs_eq a1 a2 ha]
  | .other, .other, _ => rfl
  | .sized _, .traitBound .., h | .sized _, .other, h
  | .traitBound .., .sized _, h | .traitBound .., .other, h
  | .other, .sized _, h | .other, .traitBound .., h => nomatch h

theorem beqErasedPred_refl : forall a, beqErasedPred a a = true
  | .sized t => beqErasedTy_refl t
  | .traitBound s tr a => by dsimp only [beqErasedPred]; rw [Nat.beq_refl tr, beqErasedTy_refl s, beqErasedArgs_refl a]; rfl
  | .other => rfl

theorem wbEPredIn_iff {ep : ErasedPred} :
    forall {xs : List ErasedPred}, wbEPredIn ep xs = true <-> List.Mem ep xs
  | [] => Iff.intro (fun h => nomatch h) (fun m => nomatch m)
  | q :: r => Iff.intro
    (fun h => match wbOr_true h with
      | .inl heq => by rw [beqErasedPred_eq ep q heq]; exact List.Mem.head r
      | .inr hr => List.Mem.tail q ((wbEPredIn_iff).mp hr))
    (fun m => by
      dsimp only [wbEPredIn]
      cases m with
      | head => rw [beqErasedPred_refl ep]; rfl
      | tail _ mt => rw [(wbEPredIn_iff).mpr mt]; cases beqErasedPred ep q <;> rfl)

theorem wbApplyEPred_id : forall p, wbApplyEPred ErasedTy.tvar p = p
  | .sized t => congrArg ErasedPred.sized (wbApplyETy_id t)
  | .traitBound s tr a => by dsimp only [wbApplyEPred]; rw [wbApplyETy_id s, wbApplyEArgs_id a]
  | .other => rfl

theorem wbApplyEPred_comp (s2 s1 : Nat -> ErasedTy) :
    forall p, wbApplyEPred s2 (wbApplyEPred s1 p) = wbApplyEPred (fun k => wbApplyETy s2 (s1 k)) p
  | .sized t => congrArg ErasedPred.sized (wbApplyETy_comp s2 s1 t)
  | .traitBound s tr a => by dsimp only [wbApplyEPred]; rw [wbApplyETy_comp s2 s1 s, wbApplyEArgs_comp s2 s1 a]
  | .other => rfl

theorem wbApplyEPred_agree (ar : Nat) (s1 s2 : Nat -> ErasedTy)
    (h : forall k, k < ar -> s1 k = s2 k) :
    forall p, wbEPredClosed ar p = true -> wbApplyEPred s1 p = wbApplyEPred s2 p
  | .sized t, hc => congrArg ErasedPred.sized (wbApplyETy_agree ar s1 s2 h t hc)
  | .traitBound s _ a, hc => by
    let .intro h1 h2 := wbAnd_true hc
    dsimp only [wbApplyEPred]; rw [wbApplyETy_agree ar s1 s2 h s h1, wbApplyEArgs_agree ar s1 s2 h a h2]
  | .other, _ => rfl

section
variable (s1 s2 : Nat -> ErasedTy)
mutual
  theorem wbApplyEArg_agree_tvars : forall a,
      (forall v, List.Mem v (wbCollectEArgTvars a) -> s1 v = s2 v) -> wbApplyEArg s1 a = wbApplyEArg s2 a
    | .const _, _ => rfl
    | .ty t, h => congrArg ErasedArg.ty (wbApplyETy_agree_tvars t h)
  theorem wbApplyEArgs_agree_tvars : forall xs,
      (forall v, List.Mem v (wbCollectEArgsTvars xs) -> s1 v = s2 v) -> wbApplyEArgs s1 xs = wbApplyEArgs s2 xs
    | [], _ => rfl
    | a :: r, h => by
      dsimp only [wbApplyEArgs]
      rw [wbApplyEArg_agree_tvars a (fun v m => h v (List.mem_append_left _ m)),
          wbApplyEArgs_agree_tvars r (fun v m => h v (List.mem_append_right _ m))]
  theorem wbApplyEAb_agree_tvars : forall xs,
      (forall v, List.Mem v (wbCollectEAbTvars xs) -> s1 v = s2 v) -> wbApplyEAb s1 xs = wbApplyEAb s2 xs
    | [], _ => rfl
    | (d, (a, t)) :: r, h => by
      dsimp only [wbApplyEAb]
      rw [wbApplyETy_agree_tvars t (fun v m => h v (List.mem_append_left _ m)),
          wbApplyEAb_agree_tvars r (fun v m => h v (List.mem_append_right _ m))]
  theorem wbApplyETy_agree_tvars : forall t,
      (forall v, List.Mem v (wbCollectETyTvars t) -> s1 v = s2 v) -> wbApplyETy s1 t = wbApplyETy s2 t
    | .prim _, _ => rfl
    | .tvar v, h => h v (List.Mem.head [])
    | .ref m u, h => congrArg (ErasedTy.ref m) (wbApplyETy_agree_tvars u h)
    | .rawPtr m u, h => congrArg (ErasedTy.rawPtr m) (wbApplyETy_agree_tvars u h)
    | .adt i a, h => congrArg (ErasedTy.adt i) (wbApplyEArgs_agree_tvars a h)
    | .opaqueRef i a, h => congrArg (ErasedTy.opaqueRef i) (wbApplyEArgs_agree_tvars a h)
    | .closureRef i a, h => congrArg (ErasedTy.closureRef i) (wbApplyEArgs_agree_tvars a h)
    | .proj s tr ta a ga, h => by
      dsimp only [wbApplyETy]
      rw [wbApplyETy_agree_tvars s (fun v m => h v (List.mem_append_left _ (List.mem_append_left _ m))),
          wbApplyEArgs_agree_tvars ta (fun v m => h v (List.mem_append_left _ (List.mem_append_right _ m))),
          wbApplyEArgs_agree_tvars ga (fun v m => h v (List.mem_append_right _ m))]
    | .dynTrait tr ta ab, h => by
      dsimp only [wbApplyETy]
      rw [wbApplyEArgs_agree_tvars ta (fun v m => h v (List.mem_append_left _ m)),
          wbApplyEAb_agree_tvars ab (fun v m => h v (List.mem_append_right _ m))]
    | .fnPtr ps r, h => by
      dsimp only [wbApplyETy]
      rw [wbApplyETys_agree_tvars ps (fun v m => h v (List.mem_append_left _ m)),
          wbApplyETy_agree_tvars r (fun v m => h v (List.mem_append_right _ m))]
  theorem wbApplyETys_agree_tvars : forall ts,
      (forall v, List.Mem v (wbCollectETysTvars ts) -> s1 v = s2 v) -> wbApplyETys s1 ts = wbApplyETys s2 ts
    | [], _ => rfl
    | t :: r, h => by
      dsimp only [wbApplyETys]
      rw [wbApplyETy_agree_tvars t (fun v m => h v (List.mem_append_left _ m)),
          wbApplyETys_agree_tvars r (fun v m => h v (List.mem_append_right _ m))]
end

mutual
  theorem wbApplyEArg_inj_tvars : forall a, wbApplyEArg s1 a = wbApplyEArg s2 a ->
      forall v, List.Mem v (wbCollectEArgTvars a) -> s1 v = s2 v
    | .const _, _, _, m => nomatch m
    | .ty t, h, v, m => by simp only [wbApplyEArg] at h; exact wbApplyETy_inj_tvars t (ErasedArg.ty.inj h) v m
  theorem wbApplyEArgs_inj_tvars : forall xs, wbApplyEArgs s1 xs = wbApplyEArgs s2 xs ->
      forall v, List.Mem v (wbCollectEArgsTvars xs) -> s1 v = s2 v
    | [], _, _, m => nomatch m
    | a :: r, h, v, m => by
      simp only [wbApplyEArgs] at h
      let .intro h1 h2 := List.cons.inj h
      cases List.mem_append.mp m with
      | inl m1 => exact wbApplyEArg_inj_tvars a h1 v m1
      | inr m2 => exact wbApplyEArgs_inj_tvars r h2 v m2
  theorem wbApplyEAb_inj_tvars : forall xs, wbApplyEAb s1 xs = wbApplyEAb s2 xs ->
      forall v, List.Mem v (wbCollectEAbTvars xs) -> s1 v = s2 v
    | [], _, _, m => nomatch m
    | (_, (_, t)) :: r, h, v, m => by
      simp only [wbApplyEAb] at h
      let .intro hp h2 := List.cons.inj h
      have h1 : wbApplyETy s1 t = wbApplyETy s2 t := congrArg (fun p => p.2.2) hp
      cases List.mem_append.mp m with
      | inl m1 => exact wbApplyETy_inj_tvars t h1 v m1
      | inr m2 => exact wbApplyEAb_inj_tvars r h2 v m2
  theorem wbApplyETy_inj_tvars : forall t, wbApplyETy s1 t = wbApplyETy s2 t ->
      forall v, List.Mem v (wbCollectETyTvars t) -> s1 v = s2 v
    | .prim _, _, _, m => nomatch m
    | .tvar _, h, _, m => by simp only [wbApplyETy] at h; cases m with | head => exact h | tail _ mt => exact nomatch mt
    | .ref _ u, h, v, m => by simp only [wbApplyETy] at h; exact wbApplyETy_inj_tvars u (ErasedTy.ref.inj h).2 v m
    | .rawPtr _ u, h, v, m => by simp only [wbApplyETy] at h; exact wbApplyETy_inj_tvars u (ErasedTy.rawPtr.inj h).2 v m
    | .adt _ a, h, v, m => by simp only [wbApplyETy] at h; exact wbApplyEArgs_inj_tvars a (ErasedTy.adt.inj h).2 v m
    | .opaqueRef _ a, h, v, m => by simp only [wbApplyETy] at h; exact wbApplyEArgs_inj_tvars a (ErasedTy.opaqueRef.inj h).2 v m
    | .closureRef _ a, h, v, m => by simp only [wbApplyETy] at h; exact wbApplyEArgs_inj_tvars a (ErasedTy.closureRef.inj h).2 v m
    | .proj s _ ta _ ga, h, v, m => by
      simp only [wbApplyETy] at h; let .intro hs (.intro _ (.intro hta (.intro _ hga))) := ErasedTy.proj.inj h
      cases List.mem_append.mp m with
      | inl m12 => cases List.mem_append.mp m12 with
        | inl m1 => exact wbApplyETy_inj_tvars s hs v m1
        | inr m2 => exact wbApplyEArgs_inj_tvars ta hta v m2
      | inr m3 => exact wbApplyEArgs_inj_tvars ga hga v m3
    | .dynTrait _ ta ab, h, v, m => by
      simp only [wbApplyETy] at h; let .intro _ (.intro hta hab) := ErasedTy.dynTrait.inj h
      cases List.mem_append.mp m with
      | inl m1 => exact wbApplyEArgs_inj_tvars ta hta v m1
      | inr m2 => exact wbApplyEAb_inj_tvars ab hab v m2
    | .fnPtr ps r, h, v, m => by
      simp only [wbApplyETy] at h; let .intro hps hr := ErasedTy.fnPtr.inj h
      cases List.mem_append.mp m with
      | inl m1 => exact wbApplyETys_inj_tvars ps hps v m1
      | inr m2 => exact wbApplyETy_inj_tvars r hr v m2
  theorem wbApplyETys_inj_tvars : forall ts, wbApplyETys s1 ts = wbApplyETys s2 ts ->
      forall v, List.Mem v (wbCollectETysTvars ts) -> s1 v = s2 v
    | [], _, _, m => nomatch m
    | t :: r, h, v, m => by
      simp only [wbApplyETys] at h; let .intro h1 h2 := List.cons.inj h
      cases List.mem_append.mp m with
      | inl m1 => exact wbApplyETy_inj_tvars t h1 v m1
      | inr m2 => exact wbApplyETys_inj_tvars r h2 v m2
end
end

theorem wbApplyEPred_agree_tvars {s1 s2 : Nat -> ErasedTy} :
    forall p, (forall v, List.Mem v (wbEPredTvars p) -> s1 v = s2 v) ->
      wbApplyEPred s1 p = wbApplyEPred s2 p
  | .sized t, h => congrArg ErasedPred.sized (wbApplyETy_agree_tvars s1 s2 t h)
  | .traitBound s _ a, h => by
    dsimp only [wbApplyEPred]
    rw [wbApplyETy_agree_tvars s1 s2 s (fun v m => h v (List.mem_append_left _ m)),
        wbApplyEArgs_agree_tvars s1 s2 a (fun v m => h v (List.mem_append_right _ m))]
  | .other, _ => rfl

/- 2. Erased header subsumption (`MatchHdr`), negative matching, and `SpecLt` -/
def MatchesHdrFn (gen spec : ImplDef) (sig : Nat -> ErasedTy) : Prop :=
  wbETyClosed gen.arityTy (eraseTy gen.selfTy) = true /\
  wbEArgsClosed gen.arityTy (eraseArgs gen.targs) = true /\
  (forall k, gen.arityTy <= k -> sig k = .tvar k) /\
  wbApplyETy sig (eraseTy gen.selfTy) = eraseTy spec.selfTy /\
  wbApplyEArgs sig (eraseArgs gen.targs) = eraseArgs spec.targs

def MatchHdr (gen spec : ImplDef) : Prop :=
  exists sig : Nat -> ErasedTy, MatchesHdrFn gen spec sig

def HdrEq (a b : ImplDef) : Prop := MatchHdr a b /\ MatchHdr b a
def HdrSpecLt (spec gen : ImplDef) : Prop := MatchHdr gen spec /\ Not (MatchHdr spec gen)

def matchHdrEnv (gen spec : ImplDef) : Option (List (Prod Nat ErasedTy)) :=
  match wbAnd (wbETyClosed gen.arityTy (eraseTy gen.selfTy)) (wbEArgsClosed gen.arityTy (eraseArgs gen.targs)) with
  | false => none
  | true =>
    match matchErasedTy gen.arityTy (eraseTy gen.selfTy) (eraseTy spec.selfTy) [] with
    | none => none
    | some e1 => matchErasedArgs gen.arityTy (eraseArgs gen.targs) (eraseArgs spec.targs) e1

def checkMatchHdr (gen spec : ImplDef) : Bool := wbOptSome (matchHdrEnv gen spec)

def matchNegImplHeader (im : ImplDef) (es : ErasedTy) (tr : TraitId) (ea : List ErasedArg) : Bool :=
  match im.isNeg with
  | false => false
  | true =>
    match Nat.beq im.traitId tr with
    | false => false
    | true =>
      match matchErasedTy im.arityTy (eraseTy im.selfTy) es [] with
      | none => false
      | some e1 => wbOptSome (matchErasedArgs im.arityTy (eraseArgs im.targs) ea e1)

theorem matchHdrEnv_sound {gen spec : ImplDef} {e : List (Prod Nat ErasedTy)}
    (h : matchHdrEnv gen spec = some e) :
    MatchesHdrFn gen spec (wbEnvLookup gen.arityTy e) := by
  dsimp only [matchHdrEnv] at h
  cases hc : wbAnd (wbETyClosed gen.arityTy (eraseTy gen.selfTy)) (wbEArgsClosed gen.arityTy (eraseArgs gen.targs)) with
  | false => simp only [hc] at h; exact nomatch h
  | true =>
    simp only [hc] at h; let .intro hc1 hc2 := wbAnd_true hc
    cases h1 : matchErasedTy gen.arityTy (eraseTy gen.selfTy) (eraseTy spec.selfTy) [] with
    | none => simp only [h1] at h; exact nomatch h
    | some e1 =>
      simp only [h1] at h
      let r1 := wbMET gen.arityTy (eraseTy gen.selfTy) (eraseTy spec.selfTy) [] e1 h1
      let r2 := wbMEAs gen.arityTy (eraseArgs gen.targs) (eraseArgs spec.targs) e1 e h
      exact And.intro hc1 (And.intro hc2
        (And.intro (fun k hk => by dsimp only [wbEnvLookup]; rw [wbBlt_false_of_le hk])
          (And.intro (r1.2 e r2.1) (r2.2 e (fun _ _ x => x)))))

theorem matchHdrEnv_complete {gen spec : ImplDef} {sig : Nat -> ErasedTy}
    (h : MatchesHdrFn gen spec sig) :
    exists e, matchHdrEnv gen spec = some e /\
      (forall v, List.Mem v (wbHeaderTvars gen) -> wbEnvLookup gen.arityTy e v = sig v) := by
  let .intro hc1 (.intro hc2 (.intro hr (.intro hs ha))) := h
  let .intro e1 h1 := wbMET_comp gen.arityTy sig hr (eraseTy gen.selfTy) [] (fun _ _ m => nomatch m)
  let .intro e2 h2 := wbMEAs_comp gen.arityTy sig hr (eraseArgs gen.targs) e1 h1.2
  have heq : matchHdrEnv gen spec = some e2 := by
    dsimp only [matchHdrEnv]; simp only [hc1, hc2, wbAnd, <- hs, <- ha, h1.1, h2.1]
  have hfn := matchHdrEnv_sound heq
  refine Exists.intro e2 (And.intro heq fun v mv => ?_)
  cases List.mem_append.mp mv with
  | inl m1 => exact wbApplyETy_inj_tvars (wbEnvLookup gen.arityTy e2) sig (eraseTy gen.selfTy) (hfn.2.2.2.1.trans hs.symm) v m1
  | inr m2 => exact wbApplyEArgs_inj_tvars (wbEnvLookup gen.arityTy e2) sig (eraseArgs gen.targs) (hfn.2.2.2.2.trans ha.symm) v m2

theorem checkMatchHdr_iff (gen spec : ImplDef) : checkMatchHdr gen spec = true <-> MatchHdr gen spec :=
  Iff.intro
    (fun h => let .intro e he := wbOptSome_eq _ h; Exists.intro _ (matchHdrEnv_sound he))
    (fun (.intro _ h) => let .intro e he := matchHdrEnv_complete h; by dsimp only [checkMatchHdr]; rw [he.1]; rfl)

theorem matchHdr_trans {a b c : ImplDef} (h1 : MatchHdr a b) (h2 : MatchHdr b c) : MatchHdr a c := by
  let .intro s1 (.intro hc1s (.intro hc1a (.intro _ (.intro hs1 ha1)))) := h1
  let .intro s2 (.intro hc2s (.intro hc2a (.intro _ (.intro hs2 ha2)))) := h2
  let s12 : Nat -> ErasedTy := fun k => match Nat.blt k a.arityTy with | true => wbApplyETy s2 (s1 k) | false => .tvar k
  refine Exists.intro s12 (And.intro hc1s (And.intro hc1a (And.intro (fun k hk => ?_) (And.intro ?_ ?_))))
  . dsimp only [s12]; rw [wbBlt_false_of_le hk]
  . rw [wbApplyETy_agree a.arityTy s12 (fun k => wbApplyETy s2 (s1 k)) (fun k hk => by dsimp only [s12]; rw [Nat.blt_eq.mpr hk]) _ hc1s,
        <- wbApplyETy_comp, hs1, hs2]
  . rw [wbApplyEArgs_agree a.arityTy s12 (fun k => wbApplyETy s2 (s1 k)) (fun k hk => by dsimp only [s12]; rw [Nat.blt_eq.mpr hk]) _ hc1a,
        <- wbApplyEArgs_comp, ha1, ha2]

theorem matchHdr_implHeader {gen spec : ImplDef} {es : ErasedTy} {tr : TraitId} {ea : List ErasedArg}
    (hn : gen.isNeg = false) (htr : gen.traitId = spec.traitId)
    (hm : MatchHdr gen spec) (hs : matchImplHeader spec es tr ea = true) :
    matchImplHeader gen es tr ea = true := by
  let .intro s1 (.intro hc1s (.intro hc1a (.intro _ (.intro hs1 ha1)))) := hm
  let .intro _ (.intro hstr (.intro s2 (.intro _ (.intro hs2 ha2)))) := wbMatchImplHeader_inst hs
  let s12 : Nat -> ErasedTy := fun k => match Nat.blt k gen.arityTy with | true => wbApplyETy s2 (s1 k) | false => .tvar k
  exact wbMatchImplHeader_of_inst hn (htr.trans hstr) s12
    (fun k hk => by dsimp only [s12]; rw [wbBlt_false_of_le hk])
    (by rw [wbApplyETy_agree gen.arityTy s12 (fun k => wbApplyETy s2 (s1 k)) (fun k hk => by dsimp only [s12]; rw [Nat.blt_eq.mpr hk]) _ hc1s,
            <- wbApplyETy_comp, hs1, hs2])
    (by rw [wbApplyEArgs_agree gen.arityTy s12 (fun k => wbApplyETy s2 (s1 k)) (fun k hk => by dsimp only [s12]; rw [Nat.blt_eq.mpr hk]) _ hc1a,
            <- wbApplyEArgs_comp, ha1, ha2])

/- 3. Two-tier specificity preorder `SpecLe` and strict partial order `SpecLt` -/
def ClauseSub (sig : Nat -> ErasedTy) (src dst : List Pred) : Prop :=
  forall p, List.Mem p src -> List.Mem (wbApplyEPred sig (erasePred p)) (erasePreds dst)

def SpecLe (spec gen : ImplDef) : Prop :=
  spec.isNeg = false /\ gen.isNeg = false /\ spec.traitId = gen.traitId /\
  wbEPredsClosed gen.arityTy gen.clauses = true /\
  exists sig : Nat -> ErasedTy, MatchesHdrFn gen spec sig /\
    (MatchHdr spec gen -> ClauseSub sig gen.clauses spec.clauses)

def SpecLtDef (spec gen : ImplDef) : Prop := SpecLe spec gen /\ Not (SpecLe gen spec)

def SpecLt (P : Prog) (i j : Nat) : Prop :=
  i < P.impls.size /\ j < P.impls.size /\ SpecLtDef (implAt P i) (implAt P j)

def checkSpecLe (spec gen : ImplDef) : Bool :=
  match wbAnd (wbAnd (wbNot spec.isNeg) (wbNot gen.isNeg))
          (wbAnd (Nat.beq spec.traitId gen.traitId) (wbEPredsClosed gen.arityTy gen.clauses)) with
  | false => false
  | true =>
    match matchHdrEnv gen spec with
    | none => false
    | some e =>
      match checkMatchHdr spec gen with
      | false => true
      | true => wbEPredsSub (wbEnvLookup gen.arityTy e) gen.clauses spec.clauses

def checkSpecLt (P : Prog) (i j : Nat) : Bool :=
  wbAnd (wbAnd (Nat.blt i P.impls.size) (Nat.blt j P.impls.size))
    (wbAnd (checkSpecLe (implAt P i) (implAt P j)) (wbNot (checkSpecLe (implAt P j) (implAt P i))))

theorem wbEPredsSub_iff (sig : Nat -> ErasedTy) (src dst : List Pred) :
    wbEPredsSub sig src dst = true <-> ClauseSub sig src dst :=
  Iff.intro
    (fun h p mp => wbEPredIn_iff.mp (wbAll_true h p mp))
    (fun h => wbAll_of_forall fun p mp => wbEPredIn_iff.mpr (h p mp))

theorem wbEPredsClosed_mem {ar : Nat} :
    forall {ps : List Pred}, wbEPredsClosed ar ps = true ->
      forall p, List.Mem p ps -> wbEPredClosed ar (erasePred p) = true
  | [], _, _, m => nomatch m
  | _ :: _, h, p, m =>
    let .intro h1 h2 := wbAnd_true h
    match m with | .head _ => h1 | .tail _ mt => wbEPredsClosed_mem h2 p mt

theorem erasePreds_mem {q : ErasedPred} :
    forall {ps : List Pred}, List.Mem q (erasePreds ps) -> exists p, List.Mem p ps /\ erasePred p = q
  | [], m => nomatch m
  | a :: r, m => by
    dsimp only [erasePreds] at m
    cases m with
    | head => exact Exists.intro a (And.intro (List.Mem.head r) rfl)
    | tail _ mt => let .intro p hp := erasePreds_mem mt; exact Exists.intro p (And.intro (List.Mem.tail a hp.1) hp.2)

theorem specLe_trans {a b c : ImplDef} (h1 : SpecLe a b) (h2 : SpecLe b c) : SpecLe a c := by
  let .intro haN (.intro hbN (.intro hab (.intro hbC (.intro s1 (.intro hm1 hcs1))))) := h1
  let .intro _ (.intro hcN (.intro hbc (.intro hcC (.intro s2 (.intro hm2 hcs2))))) := h2
  let .intro hc2s (.intro hc2a (.intro _ (.intro hs2 ha2))) := hm2
  let s12 : Nat -> ErasedTy := fun k => match Nat.blt k c.arityTy with | true => wbApplyETy s1 (s2 k) | false => .tvar k
  have hm12 : MatchesHdrFn c a s12 :=
    And.intro hc2s (And.intro hc2a (And.intro (fun k hk => by dsimp only [s12]; rw [wbBlt_false_of_le hk])
      (And.intro (by rw [wbApplyETy_agree c.arityTy s12 (fun k => wbApplyETy s1 (s2 k)) (fun k hk => by dsimp only [s12]; rw [Nat.blt_eq.mpr hk]) _ hc2s,
                         <- wbApplyETy_comp, hs2, hm1.2.2.2.1])
        (by rw [wbApplyEArgs_agree c.arityTy s12 (fun k => wbApplyETy s1 (s2 k)) (fun k hk => by dsimp only [s12]; rw [Nat.blt_eq.mpr hk]) _ hc2a,
                <- wbApplyEArgs_comp, ha2, hm1.2.2.2.2]))))
  refine And.intro haN (And.intro hcN (And.intro (hab.trans hbc) (And.intro hcC (Exists.intro s12 (And.intro hm12 fun hmac => ?_)))))
  have hmab : MatchHdr a b := matchHdr_trans hmac (Exists.intro s2 hm2)
  have hmbc : MatchHdr b c := matchHdr_trans (Exists.intro s1 hm1) hmac
  intro p mp
  have hcl := wbEPredsClosed_mem hcC p mp
  have hpb := hcs2 hmbc p mp
  let .intro q (.intro mq heq) := erasePreds_mem hpb
  have hqa := hcs1 hmab q mq
  rw [wbApplyEPred_agree c.arityTy s12 (fun k => wbApplyETy s1 (s2 k)) (fun k hk => by dsimp only [s12]; rw [Nat.blt_eq.mpr hk]) _ hcl,
      <- wbApplyEPred_comp, <- heq]
  exact hqa

theorem specLt_irrefl (P : Prog) (i : Nat) : Not (SpecLt P i i) :=
  fun h => h.2.2.2 h.2.2.1

theorem specLt_asym (P : Prog) {i j : Nat} (h : SpecLt P i j) : Not (SpecLt P j i) :=
  fun h2 => h.2.2.2 h2.2.2.1

theorem specLt_trans (P : Prog) {i j k : Nat} (h1 : SpecLt P i j) (h2 : SpecLt P j k) : SpecLt P i k :=
  And.intro h1.1 (And.intro h2.2.1 (And.intro (specLe_trans h1.2.2.1 h2.2.2.1)
    fun hki => h2.2.2.2 (specLe_trans hki h1.2.2.1)))

theorem checkSpecLe_sound {spec gen : ImplDef} (h : checkSpecLe spec gen = true) : SpecLe spec gen := by
  dsimp only [checkSpecLe] at h
  cases hb : wbAnd (wbAnd (wbNot spec.isNeg) (wbNot gen.isNeg))
      (wbAnd (Nat.beq spec.traitId gen.traitId) (wbEPredsClosed gen.arityTy gen.clauses)) with
  | false => simp only [hb] at h; exact nomatch h
  | true =>
    simp only [hb] at h
    let .intro hnn htc := wbAnd_true hb; let .intro hn1 hn2 := wbAnd_true hnn; let .intro htr hcl := wbAnd_true htc
    cases hm : matchHdrEnv gen spec with
    | none => simp only [hm] at h; exact nomatch h
    | some e =>
      simp only [hm] at h
      refine And.intro (wbNot_true hn1) (And.intro (wbNot_true hn2) (And.intro (Nat.eq_of_beq_eq_true htr)
        (And.intro hcl (Exists.intro (wbEnvLookup gen.arityTy e) (And.intro (matchHdrEnv_sound hm) fun hrev => ?_)))))
      have hrt : checkMatchHdr spec gen = true := (checkMatchHdr_iff spec gen).mpr hrev
      rw [hrt] at h; exact (wbEPredsSub_iff _ _ _).mp h

theorem checkSpecLe_complete {spec gen : ImplDef} (hcov : wbHeaderCoversClauses gen = true)
    (h : SpecLe spec gen) : checkSpecLe spec gen = true := by
  let .intro hn1 (.intro hn2 (.intro htr (.intro hcl (.intro sig (.intro hm hcs))))) := h
  let .intro e (.intro he hag) := matchHdrEnv_complete hm
  dsimp only [checkSpecLe]
  rw [hn1, hn2, htr, Nat.beq_refl, hcl]; dsimp only [wbNot, wbAnd]; rw [he]
  cases hrev : checkMatchHdr spec gen with
  | false => rfl
  | true =>
    have hsub := hcs ((checkMatchHdr_iff spec gen).mp hrev)
    exact (wbEPredsSub_iff _ _ _).mpr fun p mp => by
      have heqp : wbApplyEPred (wbEnvLookup gen.arityTy e) (erasePred p) = wbApplyEPred sig (erasePred p) :=
        wbApplyEPred_agree_tvars (erasePred p) fun v mv =>
          hag v (wbMemNat_mem v _ (wbAll_true (wbAll_true hcov p mp) v mv))
      rw [heqp]; exact hsub p mp

theorem checkSpecLt_iff {P : Prog} {i j : Nat}
    (hcovI : wbHeaderCoversClauses (implAt P i) = true)
    (hcovJ : wbHeaderCoversClauses (implAt P j) = true) :
    checkSpecLt P i j = true <-> SpecLt P i j := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . let .intro hsz hlt := wbAnd_true h; let .intro hi hj := wbAnd_true hsz; let .intro h1 h2 := wbAnd_true hlt
    refine And.intro (Nat.blt_eq.mp hi) (And.intro (Nat.blt_eq.mp hj)
      (And.intro (checkSpecLe_sound h1) fun hji => Bool.false_ne_true ((wbNot_true h2).symm.trans (checkSpecLe_complete hcovI hji))))
  . let .intro hi (.intro hj (.intro h1 h2)) := h
    dsimp only [checkSpecLt]; rw [Nat.blt_eq.mpr hi, Nat.blt_eq.mpr hj, checkSpecLe_complete hcovJ h1]
    have hnf : checkSpecLe (implAt P j) (implAt P i) = false := by
      cases hb : checkSpecLe (implAt P j) (implAt P i) with
      | false => rfl | true => exact False.elim (h2 (checkSpecLe_sound hb))
    rw [hnf]; rfl

/- 4. Relative `AlwaysApplicable`, transitive `SpecSafeTrait`, and `SpecEdgeOk` -/
def wbHeaderAlwaysApp (im : ImplDef) : Bool :=
  wbAnd (wbTyAlwaysApp im.arityLt im.arityTy 0 im.selfTy)
    (wbAnd (wbArgsAlwaysApp im.arityLt im.arityTy 0 im.targs)
      (wbAnd (wbNoDup (wbCollectFvarsTy im.selfTy ++ wbCollectFvarsArgs im.targs))
        (wbNoDup (wbCollectTvarsTy im.selfTy ++ wbCollectTvarsArgs im.targs))))

def SubstAlwaysApplicableWith (gen spec : ImplDef) (thL : List Lt) (thT : List Ty) : Prop :=
  thL.length = gen.arityLt /\ thT.length = gen.arityTy /\
  substItemTy thL thT gen.selfTy = spec.selfTy /\ substItemArgs thL thT gen.targs = spec.targs /\
  wbTyNoProj gen.selfTy = true /\ wbArgsNoProj gen.targs = true /\
  wbTyNoGuards gen.selfTy = true /\ wbArgsNoGuards gen.targs = true /\
  wbTyNoProj spec.selfTy = true /\ wbArgsNoProj spec.targs = true /\
  let usedL := wbDedup (wbCollectFvarsTy gen.selfTy ++ wbCollectFvarsArgs gen.targs)
  let usedT := wbDedup (wbCollectTvarsTy gen.selfTy ++ wbCollectTvarsArgs gen.targs)
  (forall k, List.Mem k usedL -> wbLtIsParam spec.arityLt (listGet thL k (.fvar k)) = true) /\
  (forall v, List.Mem v usedT -> wbTyAlwaysApp spec.arityLt spec.arityTy 0 (listGet thT v (.tvar v)) = true) /\
  wbNoDup (wbCollectFvarsLts (wbSelectLtAt thL usedL) ++ wbCollectFvarsTys (wbSelectTyAt thT usedT)) = true /\
  wbNoDup (wbCollectTvarsTys (wbSelectTyAt thT usedT)) = true

def SubstAlwaysApplicable (gen spec : ImplDef) : Prop :=
  exists thL thT, SubstAlwaysApplicableWith gen spec thL thT

def SkeletonCompatHeader (P : Prog) (i : Nat) (S : Ty) (gargs : List GenericArg) : Prop :=
  wbSkelTy (implAt P i).selfTy S /\ wbSkelArgs (implAt P i).targs gargs

def HeaderMatchesNonErased (P : Prog) (i : Nat) (S : Ty) (gargs : List GenericArg) : Prop :=
  let im := implAt P i
  exists rhL rhT, rhL.length = im.arityLt /\ rhT.length = im.arityTy /\
    substItemTy rhL rhT im.selfTy = S /\ substItemArgs rhL rhT im.targs = gargs

def wbLtNoStatic : Lt -> Bool | .static | .fnBody => false | .fvar _ | .bvar _ => true

mutual
  def wbArgNoStatic : GenericArg -> Bool | .lt l => wbLtNoStatic l | .ty t => wbTyNoStatic t | .const _ => true
  def wbArgsNoStatic : List GenericArg -> Bool | [] => true | a :: r => wbAnd (wbArgNoStatic a) (wbArgsNoStatic r)
  def wbAbNoStatic : List AssocBinding -> Bool | [] => true | .mk _ _ u :: r => wbAnd (wbTyNoStatic u) (wbAbNoStatic r)
  def wbTyNoStatic : Ty -> Bool
    | .prim _ | .tvar _ => true | .ref l _ u => wbAnd (wbLtNoStatic l) (wbTyNoStatic u)
    | .rawPtr _ u => wbTyNoStatic u
    | .adt _ xs | .opaqueRef _ xs | .closureRef _ xs => wbArgsNoStatic xs
    | .proj s _ ta _ ga => wbAnd (wbTyNoStatic s) (wbAnd (wbArgsNoStatic ta) (wbArgsNoStatic ga))
    | .dynTrait (.mk _ _ ta ab) l => wbAnd (wbLtNoStatic l) (wbAnd (wbArgsNoStatic ta) (wbAbNoStatic ab))
    | .fnPtr _ ps r => wbAnd (wbTysNoStatic ps) (wbTyNoStatic r)
  def wbTysNoStatic : List Ty -> Bool | [] => true | t :: r => wbAnd (wbTyNoStatic t) (wbTysNoStatic r)
end

def wbArgsNoLt : List GenericArg -> Bool
  | [] => true
  | .lt _ :: _ => false
  | .ty _ :: r => wbArgsNoLt r
  | .const _ :: r => wbArgsNoLt r

mutual
  def wbExtractRefWfArg : GenericArg -> List Pred
    | .ty t => wbExtractRefWfTy t | .lt _ | .const _ => []
  def wbExtractRefWfArgs : List GenericArg -> List Pred
    | [] => [] | a :: r => wbExtractRefWfArg a ++ wbExtractRefWfArgs r
  def wbExtractRefWfTy : Ty -> List Pred
    | .ref l _ u => .outlivesTy u l :: wbExtractRefWfTy u
    | .rawPtr _ u => wbExtractRefWfTy u
    | .adt _ xs => wbExtractRefWfArgs xs
    | .prim _ | .tvar _ | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => []
end

def wbExtractRefWfTys : List Ty -> List Pred
  | [] => [] | t :: r => wbExtractRefWfTy t ++ wbExtractRefWfTys r

def wbTyHasFreeParam (arT : Nat) (t : Ty) : Bool :=
  wbAny (fun v => Nat.blt v arT) (wbCollectTvarsTy t)

def wbPredHasFreeParam (arT : Nat) : Pred -> Bool
  | .sized t => wbTyHasFreeParam arT t
  | .traitBound s (.mk (.mk 0 []) _ _ []) => wbTyHasFreeParam arT s
  | .traitBound _ (.mk (.mk 0 []) _ _ (_ :: _))
  | .traitBound _ (.mk (.mk 0 (_ :: _)) _ _ _)
  | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _)
  | .outlivesLt .. | .outlivesTy .. | .projEq .. | .wf .. | .forAll .. | .impossible => false

def wbPredInList (p : Pred) (xs : List Pred) : Bool := wbAny (beqPred p) xs

def wbImplClauseOk (selfOk : Pred -> Bool) (im : ImplDef) : Bool :=
  let refWfs := wbExtractRefWfTys (im.selfTy :: argsTys im.targs)
  wbAll (fun c => wbOr (selfOk c) (wbPredInList c refWfs)) im.clauses

def wbSpecSafeSup (okTr : TraitId -> Bool) : PolyTraitRef -> Bool
  | .mk bd sid sargs abs =>
    match bd with
    | .mk 0 [] =>
      match abs with
      | [] => wbAnd (wbArgsNoProj sargs) (wbAnd (wbArgsNoStatic sargs) (wbAnd (wbArgsNoLt sargs) (okTr sid)))
      | _ :: _ => false
    | .mk 0 (_ :: _) | .mk (_ + 1) _ => false

def wbSpecSafePredWith (okTr : TraitId -> Bool) : Pred -> Bool
  | .sized t => wbAnd (wbTyNoProj t) (wbTyNoStatic t)
  | .traitBound s ptr =>
    match ptr with
    | .mk bd tr ta abs =>
      match bd with
      | .mk 0 [] =>
        match abs with
        | [] =>
          wbAnd (wbTyNoProj s) (wbAnd (wbArgsNoProj ta) (wbAnd (wbTyNoStatic s)
            (wbAnd (wbArgsNoStatic ta) (wbAnd (wbArgsNoLt ta) (okTr tr)))))
        | _ :: _ => false
      | .mk 0 (_ :: _) | .mk (_ + 1) _ => false
  | .outlivesLt .. | .outlivesTy .. | .projEq .. | .wf .. | .forAll .. | .impossible => false

def wbSpecSafeAssoc (okP : Pred -> Bool) (ad : AssocDef) : Bool :=
  wbAnd (Nat.beq ad.arityLt 0) (wbAnd (wbAll okP ad.gatClauses) (wbAll okP ad.itemBounds))

def wbSpecSafeImpl (trId : TraitId) (okP : Pred -> Bool) (im : ImplDef) : Bool :=
  match wbAnd (wbNot im.isNeg) (Nat.beq im.traitId trId) with
  | false => true
  | true => wbAnd (wbHeaderAlwaysApp im) (wbImplClauseOk okP im)

def wbSpecSafeTrait (P : Prog) (seen : List TraitId) : Nat -> TraitId -> Bool
  | 0, _ => false
  | fuel + 1, trId =>
    match memNat trId seen with
    | true => true
    | false =>
      match arrGet? P.traits trId with
      | none => false
      | some td =>
        let okTr := wbSpecSafeTrait P (trId :: seen) fuel
        let okP := wbSpecSafePredWith okTr
        wbAnd (Nat.beq td.arityLt 0) (wbAnd (wbAll okP td.clauses)
          (wbAnd (wbAll (wbSpecSafeSup okTr) td.supers)
            (wbAnd (wbAll (wbSpecSafeAssoc okP) td.assocs)
              (wbAll (wbSpecSafeImpl trId okP) P.impls.toList))))

def wbSpecSafePred (P : Prog) (seen : List TraitId) (fuel : Nat) (q : Pred) : Bool :=
  match fuel with | 0 => false | f + 1 => wbSpecSafePredWith (wbSpecSafeTrait P seen f) q

def wbParamSpecSafePred (P : Prog) (arT : Nat) (q : Pred) : Bool :=
  wbAnd (wbPredHasFreeParam arT q) (wbSpecSafePred P [] (P.traits.size + 2) q)

def wbIsUniversalImpl (trId : TraitId) (im : ImplDef) : Bool :=
  match wbAnd (wbNot im.isNeg) (Nat.beq im.traitId trId) with
  | false => false
  | true =>
    match im.selfTy with
    | .tvar _ => match im.clauses with | [] => true | _ :: _ => false
    | .prim _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false

def wbNonUniversalTrait (P : Prog) (trId : TraitId) : Bool :=
  wbNot (wbAny (wbIsUniversalImpl trId) P.impls.toList)

def wbNonUniversalPred (P : Prog) : Pred -> Bool
  | .sized _ => true
  | .traitBound _ (.mk (.mk 0 []) tr _ []) => wbNonUniversalTrait P tr
  | .traitBound _ (.mk (.mk 0 []) _ _ (_ :: _))
  | .traitBound _ (.mk (.mk 0 (_ :: _)) _ _ _)
  | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _)
  | .outlivesLt .. | .outlivesTy .. | .projEq .. | .wf .. | .forAll .. | .impossible => false

def wbImplFlagsOk (im : ImplDef) : Bool :=
  let badNeg := wbOr (wbAnd im.isNeg im.isDefault)
    (wbOr (wbAnd im.isNeg im.isMinSpec) (wbAnd im.isNeg (wbNot im.abinds.isEmpty)))
  let badBui := wbOr (wbAnd im.isBuiltin im.isDefault) (wbAnd im.isBuiltin im.isNeg)
  wbAnd (wbNot badNeg) (wbNot badBui)

def wbFindAssocBind (aid : AssocId) : List ImplAssocBind -> Option ImplAssocBind
  | [] => none | ab :: r => match Nat.beq ab.assoc aid with | true => some ab | false => wbFindAssocBind aid r

def wbAssocOverrideOk (gen spec : ImplDef) (thL : List Lt) (thT : List Ty) : Bool :=
  wbAll (fun sab =>
    match wbFindAssocBind sab.assoc gen.abinds with
    | none => true
    | some gab => match gab.isDefault with
      | true => true
      | false => beqTy sab.rhs (substItemTy thL thT gab.rhs)) spec.abinds

def wbExtraClausesOk (P : Prog) (gen spec : ImplDef) (thL : List Lt) (thT : List Ty) : Bool :=
  let inh := gen.clauses.map (substItemPred thL thT)
  let refWfs := wbExtractRefWfTys (spec.selfTy :: argsTys spec.targs)
  let eqHdr := wbAnd (checkMatchHdr gen spec) (checkMatchHdr spec gen)
  wbAll (fun q =>
    wbOr (wbOr (wbPredInList q inh) (wbPredInList q refWfs))
      (wbAnd (wbParamSpecSafePred P spec.arityTy q) (match eqHdr with | true => wbNonUniversalPred P q | false => true)))
    spec.clauses

def wbNoImpossible (cs : List Pred) : Bool :=
  wbAll (fun c => match c with
    | .impossible => false
    | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .forAll .. => true) cs

def SpecEdgeOk (P : Prog) (specIdx genIdx : Nat) : Prop :=
  let spec := implAt P specIdx; let gen := implAt P genIdx
  gen.isDefault = true /\
  wbNoImpossible spec.clauses = true /\
  exists thL thT, SubstAlwaysApplicableWith gen spec thL thT /\
    wbAssocOverrideOk gen spec thL thT = true /\
    wbExtraClausesOk P gen spec thL thT = true

/- 5. Synthetic `dyn` collection, `LatticeMeetOk`, and `CoherentWallBProg` -/
mutual
  def wbCollectDynArg : GenericArg -> List (Prod TraitId (Prod (List GenericArg) (List AssocBinding)))
    | .ty t => wbCollectDynTy t | .lt _ | .const _ => []
  def wbCollectDynArgs : List GenericArg -> List (Prod TraitId (Prod (List GenericArg) (List AssocBinding)))
    | [] => [] | a :: r => wbCollectDynArg a ++ wbCollectDynArgs r
  def wbCollectDynAb : List AssocBinding -> List (Prod TraitId (Prod (List GenericArg) (List AssocBinding)))
    | [] => [] | .mk _ _ u :: r => wbCollectDynTy u ++ wbCollectDynAb r
  def wbCollectDynBinder : Binder -> List (Prod TraitId (Prod (List GenericArg) (List AssocBinding)))
    | .mk _ gs => wbCollectDynPreds gs
  def wbCollectDynTy : Ty -> List (Prod TraitId (Prod (List GenericArg) (List AssocBinding)))
    | .prim _ | .tvar _ => [] | .ref _ _ u | .rawPtr _ u => wbCollectDynTy u
    | .adt _ a | .opaqueRef _ a | .closureRef _ a => wbCollectDynArgs a
    | .proj s _ ta _ ga => wbCollectDynTy s ++ wbCollectDynArgs ta ++ wbCollectDynArgs ga
    | .dynTrait (.mk bd tr ta ab) _ => (tr, (ta, ab)) :: wbCollectDynBinder bd ++ wbCollectDynArgs ta ++ wbCollectDynAb ab
    | .fnPtr bd ps r => wbCollectDynBinder bd ++ wbCollectDynTys ps ++ wbCollectDynTy r
  def wbCollectDynTys : List Ty -> List (Prod TraitId (Prod (List GenericArg) (List AssocBinding)))
    | [] => [] | t :: r => wbCollectDynTy t ++ wbCollectDynTys r
  def wbCollectDynPred : Pred -> List (Prod TraitId (Prod (List GenericArg) (List AssocBinding)))
    | .outlivesLt .. | .impossible => [] | .outlivesTy t _ | .wf t | .sized t => wbCollectDynTy t
    | .traitBound s (.mk bd _ ta ab) => wbCollectDynTy s ++ wbCollectDynBinder bd ++ wbCollectDynArgs ta ++ wbCollectDynAb ab
    | .projEq s _ ta _ ga r => wbCollectDynTy s ++ wbCollectDynArgs ta ++ wbCollectDynArgs ga ++ wbCollectDynTy r
    | .forAll bd p => wbCollectDynBinder bd ++ wbCollectDynPred p
  def wbCollectDynPreds : List Pred -> List (Prod TraitId (Prod (List GenericArg) (List AssocBinding)))
    | [] => [] | p :: r => wbCollectDynPred p ++ wbCollectDynPreds r
end

def wbCollectDynStmt : Stmt -> List (Prod TraitId (Prod (List GenericArg) (List AssocBinding)))
  | .letVar _ t _ | .subCoerce _ _ t | .castPtr _ _ t | .dynAnyDowncast _ _ t => wbCollectDynTy t
  | .construct _ _ a _ | .readConst _ _ a | .call _ _ a _ => wbCollectDynArgs a
  | .projectField _ _ _ (some t) => wbCollectDynTy t
  | .projectField _ _ _ none | .borrow .. | .readLocal .. | .writeField .. | .dropLocal _ | .ret _ => []

def wbCollectDynOb : Obligation -> List (Prod TraitId (Prod (List GenericArg) (List AssocBinding)))
  | .outlivesTy _ t _ | .wf _ t => wbCollectDynTy t
  | .traitBound _ s _ a | .selectImpl _ s _ a => wbCollectDynTy s ++ wbCollectDynArgs a
  | .normalize _ s _ a _ ga exp =>
    wbCollectDynTy s ++ wbCollectDynArgs a ++ wbCollectDynArgs ga ++ (match exp with | some u => wbCollectDynTy u | none => [])
  | .subTy _ t1 t2 => wbCollectDynTy t1 ++ wbCollectDynTy t2
  | .outlivesLt .. | .checkDrop _ | .checkCoherence _ | .checkFn _ => []

def collectDynTraits (P : Prog) : List (Prod TraitId (Prod (List GenericArg) (List AssocBinding))) :=
  let fromA := P.adts.toList.foldr (fun a acc => wbCollectDynTys a.fields ++ wbCollectDynTys a.phantom ++ wbCollectDynPreds a.clauses ++ acc) []
  let fromT := P.traits.toList.foldr (fun t acc => wbCollectDynPreds t.clauses ++ acc) []
  let fromI := P.impls.toList.foldr (fun im acc => wbCollectDynTy im.selfTy ++ wbCollectDynArgs im.targs ++ wbCollectDynPreds im.clauses ++ acc) []
  let fromF := P.fns.toList.foldr (fun f acc => wbCollectDynTys f.params ++ wbCollectDynTy f.ret ++ wbCollectDynPreds f.clauses ++ f.body.foldr (fun s r => wbCollectDynStmt s ++ r) acc) []
  let fromO := P.obligations.foldr (fun ob acc => wbCollectDynOb ob ++ acc) []
  fromA ++ fromT ++ fromI ++ fromF ++ fromO

def wbMaxNatList : List Nat -> Nat | [] => 0 | x :: r => Nat.max (x + 1) (wbMaxNatList r)

def wbHasSizedSelf (im : ImplDef) : Bool := wbAny (beqPred (.sized im.selfTy)) im.clauses

def synthDynImpl (trId : TraitId) (ta : List GenericArg) (ab : List AssocBinding)
    (supId : TraitId) (supArgs : List GenericArg) : ImplDef :=
  let sTy := Ty.dynTrait (.mk .empty trId ta ab) .static
  let arT := wbMaxNatList (wbCollectTvarsTy sTy ++ wbCollectTvarsArgs supArgs)
  ImplDef.mk false false false true 0 arT sTy supId supArgs [] []

def ImplFlagHygiene (P : Prog) : Prop :=
  forall i, i < P.impls.size ->
    wbImplFlagsOk (implAt P i) = true /\
    wbHeaderClosed (implAt P i) = true /\
    wbHeaderCoversClauses (implAt P i) = true

def PosNegDisjoint (P : Prog) : Prop :=
  forall i j tr es ea, i < P.impls.size -> j < P.impls.size ->
    (implAt P j).isNeg = true ->
    Not (matchImplHeader (implAt P i) es tr ea = true /\ matchNegImplHeader (implAt P j) es tr ea = true)

def BuiltinDisjoint (P : Prog) : Prop :=
  forall i j tr es ea, i < P.impls.size -> j < P.impls.size -> Not (i = j) ->
    (implAt P i).isBuiltin = true ->
    Not (matchImplHeader (implAt P i) es tr ea = true /\
      (matchImplHeader (implAt P j) es tr ea = true \/ matchNegImplHeader (implAt P j) es tr ea = true))

def SynthDynDisjoint (P : Prog) : Prop :=
  forall dt sup j es ea,
    List.Mem dt (collectDynTraits P) ->
    List.Mem sup (collectSuperTraits P (P.traits.size + 1) dt.1 dt.2.1) ->
    j < P.impls.size -> (implAt P j).isBuiltin = false -> wbHasSizedSelf (implAt P j) = false ->
    let sd := synthDynImpl dt.1 dt.2.1 dt.2.2 sup.1 sup.2
    Not (matchImplHeader sd es sup.1 ea = true /\
      (matchImplHeader (implAt P j) es sup.1 ea = true \/ matchNegImplHeader (implAt P j) es sup.1 ea = true))

def MeetClausesCovered (imI imJ imM : ImplDef) (es : ErasedTy) (ea : List ErasedArg) : Prop :=
  forall sigM, (forall k, imM.arityTy <= k -> sigM k = .tvar k) ->
    wbApplyETy sigM (eraseTy imM.selfTy) = es -> wbApplyEArgs sigM (eraseArgs imM.targs) = ea ->
    forall q, List.Mem q imM.clauses -> wbEPredIsSpec (erasePred q) = true ->
      (exists sigI ci, (forall k, imI.arityTy <= k -> sigI k = .tvar k) /\
        wbApplyETy sigI (eraseTy imI.selfTy) = es /\ wbApplyEArgs sigI (eraseArgs imI.targs) = ea /\
        List.Mem ci imI.clauses /\ wbApplyEPred sigM (erasePred q) = wbApplyEPred sigI (erasePred ci)) \/
      (exists sigJ cj, (forall k, imJ.arityTy <= k -> sigJ k = .tvar k) /\
        wbApplyETy sigJ (eraseTy imJ.selfTy) = es /\ wbApplyEArgs sigJ (eraseArgs imJ.targs) = ea /\
        List.Mem cj imJ.clauses /\ wbApplyEPred sigM (erasePred q) = wbApplyEPred sigJ (erasePred cj))

def LatticeMeetOk (P : Prog) : Prop :=
  forall i j tr es ea, i < P.impls.size -> j < P.impls.size -> Not (i = j) ->
    matchImplHeader (implAt P i) es tr ea = true -> matchImplHeader (implAt P j) es tr ea = true ->
    (SpecLt P i j /\ SpecEdgeOk P i j) \/
    (SpecLt P j i /\ SpecEdgeOk P j i) \/
    (Not (SpecLt P i j) /\ Not (SpecLt P j i) /\
      (implAt P i).isDefault = true /\ (implAt P j).isDefault = true /\
      exists m, m < P.impls.size /\ SpecLt P m i /\ SpecLt P m j /\
        SpecEdgeOk P m i /\ SpecEdgeOk P m j /\
        matchImplHeader (implAt P m) es tr ea = true /\
        MeetClausesCovered (implAt P i) (implAt P j) (implAt P m) es ea)

def CoherentWallBProg (P : Prog) : Prop :=
  ImplFlagHygiene P /\ PosNegDisjoint P /\ BuiltinDisjoint P /\ SynthDynDisjoint P /\ LatticeMeetOk P

/- 6. Headline Theorem: Exact Non-Erased Lifting (`wallB_erasure_lifting`) -/
theorem wallB_erasure_lifting {P : Prog} {i j : Nat}
    (hCoh : CoherentWallBProg P) (hlt : SpecLt P i j)
    {S : Ty} {gargs : List GenericArg}
    (hGenNonErased : HeaderMatchesNonErased P j S gargs)
    (hSpecErased : matchImplHeader (implAt P i) (eraseTy S) (implAt P j).traitId (eraseArgs gargs) = true)
    (hSkel : SkeletonCompatHeader P i S gargs) :
    HeaderMatchesNonErased P i S gargs := by
  have hne : Not (i = j) := fun heq => specLt_irrefl P i (by subst heq; exact hlt)
  let .intro sSpec hSpec := hlt.2.2.1.2.2.2.2
  have hGenErased : matchImplHeader (implAt P j) (eraseTy S) (implAt P j).traitId (eraseArgs gargs) = true :=
    matchHdr_implHeader hlt.2.2.1.2.1 hlt.2.2.1.2.2.1.symm (Exists.intro sSpec hSpec.1) hSpecErased
  have hedge : SpecEdgeOk P i j := by
    cases hCoh.2.2.2.2 i j (implAt P j).traitId (eraseTy S) (eraseArgs gargs) hlt.1 hlt.2.1 hne hSpecErased hGenErased with
    | inl h1 => exact h1.2
    | inr h23 => cases h23 with
      | inl h2 => exact False.elim (specLt_asym P hlt h2.1)
      | inr h3 => exact False.elim (h3.1 hlt)
  let .intro _ (.intro _ (.intro thL (.intro thT (.intro hApp (.intro _ _))))) := hedge
  let .intro rhL (.intro rhT (.intro _ (.intro _ (.intro hRhoS hRhoA)))) := hGenNonErased
  exact wbLiftFromSubst (implAt P j) (implAt P i)
    hApp.2.2.1 hApp.2.2.2.1 hApp.2.2.2.2.1 hApp.2.2.2.2.2.1 hApp.2.2.2.2.2.2.1 hApp.2.2.2.2.2.2.2.1
    hApp.2.2.2.2.2.2.2.2.2.2.1 hApp.2.2.2.2.2.2.2.2.2.2.2.1
    hApp.2.2.2.2.2.2.2.2.2.2.2.2.1 hApp.2.2.2.2.2.2.2.2.2.2.2.2.2
    hRhoS hRhoA hSkel.1 hSkel.2

end MiniRustTy
