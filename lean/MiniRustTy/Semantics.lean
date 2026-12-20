/-
  MiniRustTy.Semantics
  Kripke semantic model over bottom-free posets (Pos_top): valuations,
  non-lattice downward-closed type ideals, rank-stratified predicate
  satisfaction, erased operational semantics (Step for all 13 Stmt forms),
  and StoreWf / ValWf over an abstract TraitSystem.
  Pure core Lean v4.34.0 (pure ASCII, LF-only, zero sorry, zero Mathlib).
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.TraitSystem

namespace MiniRustTy

universe u

/-! 1. Valuations over a bottom-free poset M -/

/-- Semantic valuation over `M` with non-lattice ideal generators for `tvar`.
    Lifetime-sensitive semantic hooks take `ev : Lt -> M.Carrier` so `withFvars`
    and `withBvars` stay coherent with locally-nameless binder opening. -/
structure Val (M : Poset) where
  lt             : LtId -> M.Carrier
  fnBody         : M.Carrier
  tyGens         : TyVarId -> List M.Carrier
  bvars          : List M.Carrier
  projAt         : (Lt -> M.Carrier) -> (Lt -> M.Carrier) -> Ty -> TraitId -> List GenericArg -> AssocId -> List GenericArg -> M.Carrier -> Prop :=
    fun _ _ _ _ _ _ _ _ => True
  projAt_down    : forall evS evA s tr ta a ga c d, projAt evS evA s tr ta a ga c -> M.ge c d -> projAt evS evA s tr ta a ga d
  traitAt        : (Lt -> M.Carrier) -> (Lt -> M.Carrier) -> Ty -> TraitId -> List GenericArg -> Prop :=
    fun _ _ _ _ _ => True
  sizedAt        : (Lt -> M.Carrier) -> Ty -> Prop := fun _ _ => True
  closureAt      : (Lt -> M.Carrier) -> ClosId -> List GenericArg -> M.Carrier -> Prop :=
    fun _ _ _ _ => True
  closureAt_down : forall ev cid args c d,
      closureAt ev cid args c -> M.ge c d -> closureAt ev cid args d
  adtClausesAt   : (Lt -> M.Carrier) -> AdtId -> List GenericArg -> Prop :=
    fun _ _ _ => True

def evalLt {M : Poset} (rho : Val M) : Lt -> M.Carrier
  | .static => M.top | .fnBody => rho.fnBody | .fvar id => rho.lt id | .bvar idx => listGet rho.bvars idx M.top

def Val.projIdeal {M : Poset} (rho : Val M) : Ty -> M.Carrier -> Prop
  | .proj s tr ta a ga => fun c => rho.projAt (evalLt rho) (evalLt rho) s tr ta a ga c
  | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => fun _ => True
theorem Val.projIdeal_down {M : Poset} (rho : Val M) : forall (t : Ty) (c d : M.Carrier),
    rho.projIdeal t c -> M.ge c d -> rho.projIdeal t d := by
  intro t c d h hcd
  cases t with
  | proj s tr ta a ga => exact rho.projAt_down (evalLt rho) (evalLt rho) s tr ta a ga c d h hcd
  | prim _ | ref _ _ _ | rawPtr _ _ | adt _ _ | tvar _ | dynTrait _ _ | fnPtr _ _ _ | opaqueRef _ _ | closureRef _ _ => trivial
def Val.traitSat {M : Poset} (rho : Val M) (s : Ty) (tr : TraitId) (args : List GenericArg) : Prop :=
  rho.traitAt (evalLt rho) (evalLt rho) s tr args
def Val.sizedSat {M : Poset} (rho : Val M) (t : Ty) : Prop :=
  rho.sizedAt (evalLt rho) t
def Val.closureIdeal {M : Poset} (rho : Val M) (cid : ClosId) (args : List GenericArg) (c : M.Carrier) : Prop :=
  rho.closureAt (evalLt rho) cid args c
theorem Val.closureIdeal_down {M : Poset} (rho : Val M) (cid : ClosId) (args : List GenericArg) (c d : M.Carrier)
    (h : rho.closureIdeal cid args c) (hcd : M.ge c d) : rho.closureIdeal cid args d :=
  rho.closureAt_down (evalLt rho) cid args c d h hcd
def Val.adtClausesSat {M : Poset} (rho : Val M) (id : AdtId) (args : List GenericArg) : Prop :=
  rho.adtClausesAt (evalLt rho) id args

def overrideLt {M : Poset} (base : LtId -> M.Carrier) : List (Prod LtId M.Carrier) -> LtId -> M.Carrier
  | [] => base
  | (k, v) :: rest => fun x => match Nat.beq x k with | true => v | false => overrideLt base rest x

def Val.withFvars {M : Poset} (rho : Val M) (bs : List (Prod LtId M.Carrier)) : Val M := { rho with lt := overrideLt rho.lt bs }
def Val.withBvars {M : Poset} (rho : Val M) (vs : List M.Carrier) : Val M := { rho with bvars := vs ++ rho.bvars }
def Val.trivial (M : Poset) : Val M :=
  { lt := fun _ => M.top, fnBody := M.top, tyGens := fun _ => [M.top], bvars := []
    projAt_down := fun _ _ _ _ _ _ _ _ _ _ _ => True.intro
    closureAt_down := fun _ _ _ _ _ _ _ => True.intro }

/-! 2. Downward-closed non-lattice type ideals -/

def repTop (M : Poset) : Nat -> List M.Carrier
  | 0 => [] | n + 1 => M.top :: repTop M n

section
variable (P : Prog) (M : Poset)
mutual
  def semArgIdealAux : GenericArg -> Val M -> M.Carrier -> Prop
    | .lt l => fun rho c => M.ge (evalLt rho l) c
    | .ty t => fun rho c => semTyIdealAux t rho c
    | .const _ => fun _ _ => True
  def semArgsIdealAux : List GenericArg -> Val M -> M.Carrier -> Prop
    | [] => fun _ _ => True
    | a :: r => fun rho c => semArgIdealAux a rho c /\ semArgsIdealAux r rho c
  def semCapArgsAux (uL uT : List Nat) : List GenericArg -> Nat -> Nat -> Val M -> M.Carrier -> Prop
    | [] => fun _ _ _ _ => True
    | .lt l :: r => fun li ti rho c =>
      (memNat li uL = true -> M.ge (evalLt rho l) c) /\ semCapArgsAux uL uT r (li + 1) ti rho c
    | .ty t :: r => fun li ti rho c =>
      (memNat ti uT = true -> semTyIdealAux t rho c) /\ semCapArgsAux uL uT r li (ti + 1) rho c
    | .const _ :: r => fun li ti rho c => semCapArgsAux uL uT r li ti rho c
  def semTysIdealAux : List Ty -> Val M -> M.Carrier -> Prop
    | [] => fun _ _ => True
    | t :: r => fun rho c => semTyIdealAux t rho c /\ semTysIdealAux r rho c
  def semTyIdealAux : Ty -> Val M -> M.Carrier -> Prop
    | .prim _ => fun _ _ => True
    | .ref l _ t => fun rho c => M.ge (evalLt rho l) c /\ semTyIdealAux t rho c
    | .rawPtr _ t => fun rho c => semTyIdealAux t rho c
    | .adt _ args => fun rho c => semArgsIdealAux args rho c
    | .tvar k => fun rho c => M.inIdeal (rho.tyGens k) c
    | .proj s tr ta a ga => fun rho c => rho.projIdeal (.proj s tr ta a ga) c
    | .dynTrait _ l => fun rho c => M.ge (evalLt rho l) c
    | .fnPtr (.mk arity _) ps r => fun rho c =>
      let rho' := rho.withBvars (repTop M arity)
      semTysIdealAux ps rho' c /\ semTyIdealAux r rho' c
    | .opaqueRef id args => fun rho c =>
      match Nat.blt id P.opaques.size with
      | true => let od := P.opaques.getD id default; semCapArgsAux od.useLt od.useTy args 0 0 rho c
      | false => semArgsIdealAux args rho c
    | .closureRef id args => fun rho c => rho.closureIdeal id args c
end

mutual
  private theorem semArgIdealAux_down : forall a rho {c d},
      semArgIdealAux P M a rho c -> M.ge c d -> semArgIdealAux P M a rho d
    | .lt l, rho, c, d, h, hcd => M.trans (evalLt rho l) c d h hcd
    | .ty t, rho, _, _, h, hcd => semTyIdealAux_down t rho h hcd
    | .const _, _, _, _, _, _ => trivial
  private theorem semArgsIdealAux_down : forall xs rho {c d},
      semArgsIdealAux P M xs rho c -> M.ge c d -> semArgsIdealAux P M xs rho d
    | [], _, _, _, _, _ => trivial
    | a :: r, rho, _, _, h, hcd =>
      And.intro (semArgIdealAux_down a rho h.1 hcd) (semArgsIdealAux_down r rho h.2 hcd)
  private theorem semCapArgsAux_down (uL uT : List Nat) : forall xs li ti rho {c d},
      semCapArgsAux P M uL uT xs li ti rho c -> M.ge c d -> semCapArgsAux P M uL uT xs li ti rho d
    | [], _, _, _, _, _, _, _ => trivial
    | .lt l :: r, li, ti, rho, c, d, h, hcd =>
      And.intro (fun hm => M.trans (evalLt rho l) c d (h.1 hm) hcd)
        (semCapArgsAux_down uL uT r (li + 1) ti rho h.2 hcd)
    | .ty t :: r, li, ti, rho, _, _, h, hcd =>
      And.intro (fun hm => semTyIdealAux_down t rho (h.1 hm) hcd)
        (semCapArgsAux_down uL uT r li (ti + 1) rho h.2 hcd)
    | .const _ :: r, li, ti, rho, _, _, h, hcd => semCapArgsAux_down uL uT r li ti rho h hcd
  private theorem semTysIdealAux_down : forall ts rho {c d},
      semTysIdealAux P M ts rho c -> M.ge c d -> semTysIdealAux P M ts rho d
    | [], _, _, _, _, _ => trivial
    | t :: r, rho, _, _, h, hcd =>
      And.intro (semTyIdealAux_down t rho h.1 hcd) (semTysIdealAux_down r rho h.2 hcd)
  private theorem semTyIdealAux_down : forall t rho {c d},
      semTyIdealAux P M t rho c -> M.ge c d -> semTyIdealAux P M t rho d
    | .prim _, _, _, _, _, _ => trivial
    | .ref l _ t, rho, c, d, h, hcd =>
      And.intro (M.trans (evalLt rho l) c d h.1 hcd) (semTyIdealAux_down t rho h.2 hcd)
    | .rawPtr _ t, rho, _, _, h, hcd => semTyIdealAux_down t rho h hcd
    | .adt _ args, rho, _, _, h, hcd => semArgsIdealAux_down args rho h hcd
    | .tvar _, _, _, _, h, hcd => M.inIdeal_downward h hcd
    | .proj s tr ta a ga, rho, c, d, h, hcd => rho.projIdeal_down (.proj s tr ta a ga) c d h hcd
    | .dynTrait _ l, rho, c, d, h, hcd => M.trans (evalLt rho l) c d h hcd
    | .fnPtr (.mk a _) ps r, rho, _, _, h, hcd =>
      And.intro (semTysIdealAux_down ps (rho.withBvars (repTop M a)) h.1 hcd)
        (semTyIdealAux_down r (rho.withBvars (repTop M a)) h.2 hcd)
    | .opaqueRef id args, rho, _, _, h, hcd => by
      dsimp only [semTyIdealAux] at h; dsimp only [semTyIdealAux]
      cases hb : Nat.blt id P.opaques.size with
      | true =>
        rw [hb] at h
        exact semCapArgsAux_down (P.opaques.getD id default).useLt (P.opaques.getD id default).useTy
          args 0 0 rho h hcd
      | false => rw [hb] at h; exact semArgsIdealAux_down args rho h hcd
    | .closureRef id args, rho, c, d, h, hcd => rho.closureIdeal_down id args c d h hcd
end
end

/-- Concrete downward-closed ideal `c in Ideal_rho(t)` modeling `t : c`. -/
def semTyIdeal (P : Prog) (M : Poset) (rho : Val M) (t : Ty) (c : M.Carrier) : Prop :=
  semTyIdealAux P M t rho c

def semArgsIdeal (P : Prog) (M : Poset) (rho : Val M) (args : List GenericArg) (c : M.Carrier) : Prop :=
  semArgsIdealAux P M args rho c

theorem semTyIdeal_down {P : Prog} {M : Poset} {rho : Val M} {t : Ty} {c d : M.Carrier}
    (h : semTyIdeal P M rho t c) (hcd : M.ge c d) : semTyIdeal P M rho t d :=
  semTyIdealAux_down P M t rho h hcd

/-! 3. Context satisfaction, freshness, and frame containment -/

def dropChainSat (M : Poset) (rho : Val M) : List LtId -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => M.ge (rho.lt a) (rho.lt b) /\ dropChainSat M rho (b :: rest)

structure SatCtx (M : Poset) (G : Ctx) (rho : Val M) : Prop where
  frame     : forall t, List.Mem t G.frameTys -> M.inIdeal (rho.tyGens t) rho.fnBody
  loc       : forall l, List.Mem l G.localLts -> M.ge rho.fnBody (rho.lt l)
  drop      : forall d, List.Mem d G.dropLts -> M.ge rho.fnBody (rho.lt d)
  dropChain : dropChainSat M rho G.dropLts

theorem frame_containment_sound {M : Poset} {G : Ctx} {rho : Val M} {t : TyVarId} {loc : LtId}
    (hCtx : SatCtx M G rho) (ht : List.Mem t G.frameTys) (hl : List.Mem loc G.localLts) :
    M.inIdeal (rho.tyGens t) (rho.lt loc) :=
  M.inIdeal_downward (hCtx.frame t ht) (hCtx.loc loc hl)

def CtxFresh (G : Ctx) : Prop :=
  (forall l, List.Mem l G.freeLts -> l < G.nextFresh) /\
  (forall l, List.Mem l G.localLts -> l < G.nextFresh) /\
  (forall l, List.Mem l G.dropLts -> l < G.nextFresh)

def ltNoBvar : Lt -> Prop
  | .static => True | .fnBody => True | .fvar _ => True | .bvar _ => False

def ltClosed (n k : Nat) : Lt -> Prop
  | .static => True | .fnBody => True | .fvar i => i < n | .bvar idx => idx < k

section
variable (n : Nat)
mutual
  def argClosed : GenericArg -> Nat -> Prop
    | .lt l, k => ltClosed n k l | .ty t, k => tyClosed t k | .const _, _ => True
  def argsClosed : List GenericArg -> Nat -> Prop
    | [], _ => True | a :: r, k => argClosed a k /\ argsClosed r k
  def abindsClosed : List AssocBinding -> Nat -> Prop
    | [], _ => True | .mk _ _ t :: r, k => tyClosed t k /\ abindsClosed r k
  def tysClosed : List Ty -> Nat -> Prop
    | [], _ => True | t :: r, k => tyClosed t k /\ tysClosed r k
  def predsClosed : List Pred -> Nat -> Prop
    | [], _ => True | p :: r, k => predClosed p k /\ predsClosed r k
  def tyClosed : Ty -> Nat -> Prop
    | .prim _, _ => True
    | .ref l _ t, k => ltClosed n k l /\ tyClosed t k
    | .rawPtr _ t, k => tyClosed t k
    | .adt _ args, k => argsClosed args k
    | .tvar _, _ => True
    | .proj s _ ta _ ga, k => tyClosed s k /\ argsClosed ta k /\ argsClosed ga k
    | .dynTrait (.mk (.mk a gs) _ ta abs) l, k =>
      ltClosed n k l /\ predsClosed gs (k + a) /\
      argsClosed ta (k + a) /\ abindsClosed abs (k + a)
    | .fnPtr (.mk a gs) ps r, k =>
      predsClosed gs (k + a) /\ tysClosed ps (k + a) /\ tyClosed r (k + a)
    | .opaqueRef _ args, k => argsClosed args k
    | .closureRef _ args, k => argsClosed args k
  def predClosed : Pred -> Nat -> Prop
    | .outlivesLt a b, k => ltClosed n k a /\ ltClosed n k b
    | .outlivesTy t l, k => tyClosed t k /\ ltClosed n k l
    | .traitBound s (.mk (.mk a gs) _ ta abs), k =>
      tyClosed s k /\ predsClosed gs (k + a) /\
      argsClosed ta (k + a) /\ abindsClosed abs (k + a)
    | .projEq s _ ta _ ga r, k =>
      tyClosed s k /\ argsClosed ta k /\ argsClosed ga k /\ tyClosed r k
    | .wf t, k => tyClosed t k
    | .sized t, k => tyClosed t k
    | .forAll (.mk a gs) body, k => predsClosed gs (k + a) /\ predClosed body (k + a)
    | .impossible, _ => True
end
end

def LtOpenAgree {M : Poset} (n k : Nat) (us : List Lt) (ev1 ev2 : Lt -> M.Carrier) : Prop :=
  ev1 .static = ev2 .static /\
  ev1 .fnBody = ev2 .fnBody /\
  (forall i, i < n -> ev1 (.fvar i) = ev2 (.fvar i)) /\
  (forall idx, idx < k -> ev1 (.bvar idx) = ev2 (.bvar idx)) /\
  (forall j, j < us.length -> ev1 (listGet us j .static) = ev2 (.bvar (k + j)))

def ValExt {M : Poset} (rho : Val M) : Prop :=
  forall n kS kA usS usA (lt1 lt2 : LtId -> M.Carrier) (bv1S bv2S bv1A bv2A : List M.Carrier),
    (forall j, j < usS.length -> ltNoBvar (listGet usS j .static)) ->
    (forall j, j < usA.length -> ltNoBvar (listGet usA j .static)) ->
    LtOpenAgree n kS usS (evalLt { rho with lt := lt1, bvars := bv1S })
                         (evalLt { rho with lt := lt2, bvars := bv2S }) ->
    LtOpenAgree n kA usA (evalLt { rho with lt := lt1, bvars := bv1A })
                         (evalLt { rho with lt := lt2, bvars := bv2A }) ->
    let e1S := evalLt { rho with lt := lt1, bvars := bv1S }
    let e2S := evalLt { rho with lt := lt2, bvars := bv2S }
    let e1A := evalLt { rho with lt := lt1, bvars := bv1A }
    let e2A := evalLt { rho with lt := lt2, bvars := bv2A }
    (forall s tr ta a ga c, tyClosed n s (kS + usS.length) ->
      argsClosed n ta (kA + usA.length) -> argsClosed n ga (kA + usA.length) ->
      (rho.projAt e1S e1A (openLtAtTy kS usS s) tr (openLtAtArgs kA usA ta) a (openLtAtArgs kA usA ga) c <->
       rho.projAt e2S e2A s tr ta a ga c)) /\
    (forall s tr args, tyClosed n s (kS + usS.length) -> argsClosed n args (kA + usA.length) ->
      (rho.traitAt e1S e1A (openLtAtTy kS usS s) tr (openLtAtArgs kA usA args) <-> rho.traitAt e2S e2A s tr args)) /\
    (forall t, tyClosed n t (kA + usA.length) ->
      (rho.sizedAt e1A (openLtAtTy kA usA t) <-> rho.sizedAt e2A t)) /\
    (forall cid args c, argsClosed n args (kA + usA.length) ->
      (rho.closureAt e1A cid (openLtAtArgs kA usA args) c <-> rho.closureAt e2A cid args c)) /\
    (forall aid args, argsClosed n args (kA + usA.length) ->
      (rho.adtClausesAt e1A aid (openLtAtArgs kA usA args) <-> rho.adtClausesAt e2A aid args))

/-! 4. Structurally recursive WF, predicate, Delta, and program satisfaction -/

section
variable (P : Prog) (M : Poset)
mutual
  def satWfArg : GenericArg -> Val M -> Prop
    | .ty t => satWfTy t | .lt _ | .const _ => fun _ => True
  def satWfArgs : List GenericArg -> Val M -> Prop
    | [] => fun _ => True | a :: r => fun rho => satWfArg a rho /\ satWfArgs r rho
  def satWfABinds : List AssocBinding -> Val M -> Prop
    | [] => fun _ => True | .mk _ _ t :: r => fun rho => satWfTy t rho /\ satWfABinds r rho
  def satWfTys : List Ty -> Val M -> Prop
    | [] => fun _ => True | t :: r => fun rho => satWfTy t rho /\ satWfTys r rho
  def satPreds : List Pred -> Val M -> Prop
    | [] => fun _ => True | p :: r => fun rho => satPredAux p rho /\ satPreds r rho
  def satABindsEq (s : Ty) (tr : TraitId) (ta : List GenericArg) :
      List AssocBinding -> (Lt -> M.Carrier) -> Val M -> Prop
    | [] => fun _ _ => True
    | .mk _ aid rhs :: r => fun evS rho =>
      (forall c, rho.projAt evS (evalLt rho) s tr ta aid [] c <-> semTyIdeal P M rho rhs c) /\
      satABindsEq s tr ta r evS rho
  def satWfTy : Ty -> Val M -> Prop
    | .prim _ | .tvar _ => fun _ => True
    | .ref l _ t => fun rho => satWfTy t rho /\ semTyIdeal P M rho t (evalLt rho l)
    | .rawPtr _ t => satWfTy t
    | .adt id args => fun rho =>
      id < P.adts.size /\ satWfArgs args rho /\ rho.adtClausesSat id args
    | .proj s tr ta a ga => fun rho =>
      tr < P.traits.size /\ a < (P.traits.getD tr default).assocs.length /\
      satWfTy s rho /\ satWfArgs ta rho /\ satWfArgs ga rho /\ rho.traitSat s tr ta
    | .dynTrait (.mk (.mk arity gs) tr ta abs) _ => fun rho =>
      tr < P.traits.size /\ forall vs : List M.Carrier, vs.length = arity ->
        satPreds gs (rho.withBvars vs) ->
        satWfArgs ta (rho.withBvars vs) /\ satWfABinds abs (rho.withBvars vs)
    | .fnPtr (.mk arity gs) ps r => fun rho =>
      forall vs : List M.Carrier, vs.length = arity ->
        satPreds gs (rho.withBvars vs) ->
        satWfTys ps (rho.withBvars vs) /\ satWfTy r (rho.withBvars vs)
    | .opaqueRef id args => fun rho => id < P.opaques.size /\ satWfArgs args rho
    | .closureRef id args => fun rho => id < P.closures.size /\ satWfArgs args rho
  def satPredAux : Pred -> Val M -> Prop
    | .outlivesLt a b => fun rho => M.ge (evalLt rho a) (evalLt rho b)
    | .outlivesTy t l => fun rho => semTyIdeal P M rho t (evalLt rho l)
    | .impossible => fun _ => False
    | .projEq s tr ta a ga rhs => fun rho =>
      forall c, semTyIdeal P M rho (.proj s tr ta a ga) c <-> semTyIdeal P M rho rhs c
    | .sized t => fun rho => rho.sizedSat t
    | .traitBound s (.mk (.mk arity gs) tr ta abs) => fun rho =>
      forall vs : List M.Carrier, vs.length = arity ->
        satPreds gs (rho.withBvars vs) ->
        let rho' := rho.withBvars vs
        rho.traitAt (evalLt rho) (evalLt rho') s tr ta /\ satABindsEq s tr ta abs (evalLt rho) rho'
    | .wf t => satWfTy t
    | .forAll (.mk arity gs) body => fun rho =>
      forall vs : List M.Carrier, vs.length = arity ->
        satPreds gs (rho.withBvars vs) -> satPredAux body (rho.withBvars vs)
end
end

def SatWf (P : Prog) (_ts : TraitSystem P) (M : Poset) (rho : Val M) (t : Ty) : Prop :=
  satWfTy P M t rho

def SatPred (P : Prog) (_ts : TraitSystem P) (M : Poset) (rho : Val M) (p : Pred) : Prop :=
  satPredAux P M p rho

/-- Assumption satisfaction skipping `.impossible` (supports `no_ex_falso`). -/
def SatDelta (P : Prog) (ts : TraitSystem P) (M : Poset) (rho : Val M) (D : Delta) : Prop :=
  forall p, List.Mem p D -> Not (p = .impossible) -> SatPred P ts M rho p

/-- Syntactic associated-type equality reachable from a trait's clauses or
    unguarded supertraits (mirrors `Rules.superAssocEqs`). -/
inductive SuperAssocOf (P : Prog) : TraitId -> List GenericArg -> TraitId -> AssocId -> Ty -> Prop where
  | clauseProj {tr ta qtr ta0 aid rhs} :
      tr < P.traits.size ->
      List.Mem (.projEq (.tvar (P.traits.getD tr default).arityTy) qtr ta0 aid [] rhs) (P.traits.getD tr default).clauses ->
      SuperAssocOf P tr ta qtr aid (substItemTy (splitArgs ta).1 (splitArgs ta).2.1 rhs)
  | clauseBind {tr ta tr0 ta0 sab qtr aid rhs} :
      tr < P.traits.size ->
      List.Mem (.traitBound (.tvar (P.traits.getD tr default).arityTy) (.mk (.mk 0 []) tr0 ta0 sab)) (P.traits.getD tr default).clauses ->
      List.Mem (.mk qtr aid rhs) sab ->
      SuperAssocOf P tr ta qtr aid (substItemTy (splitArgs ta).1 (splitArgs ta).2.1 rhs)
  | superBind {tr ta sid sargs sab qtr aid rhs} :
      tr < P.traits.size ->
      List.Mem (.mk (.mk 0 []) sid sargs sab) (P.traits.getD tr default).supers ->
      List.Mem (.mk qtr aid rhs) sab ->
      SuperAssocOf P tr ta qtr aid (substItemTy (splitArgs ta).1 (splitArgs ta).2.1 rhs)
  | superStep {tr ta sid sargs sab qtr aid u} :
      tr < P.traits.size ->
      List.Mem (.mk (.mk 0 []) sid sargs sab) (P.traits.getD tr default).supers ->
      SuperAssocOf P sid (substItemArgs (splitArgs ta).1 (splitArgs ta).2.1 sargs) qtr aid u ->
      SuperAssocOf P tr ta qtr aid u

/-- Syntactic lifetime-scope closure of program declarations and `TraitSystem.assocOf`. -/
structure ProgClosed (P : Prog) (ts : TraitSystem P) : Prop where
  adt_clauses : forall n id args c, id < P.adts.size -> argsClosed n args 0 ->
    List.Mem c (P.adts.getD id default).clauses ->
    predClosed n (substItemPred (splitArgs args).1 (splitArgs args).2.1 c) 0
  adt_fields : forall n id args f, id < P.adts.size -> argsClosed n args 0 ->
    List.Mem f (P.adts.getD id default).fields ->
    tyClosed n (substItemTy (splitArgs args).1 (splitArgs args).2.1 f) 0
  trait_supers : forall n s tr args sup, tr < P.traits.size ->
    tyClosed n s 0 -> argsClosed n args 0 ->
    List.Mem sup (P.traits.getD tr default).supers ->
    predClosed n (.traitBound s (substItemPTR (splitArgs args).1 ((splitArgs args).2.1 ++ [s]) sup)) 0
  opaque_bounds : forall n id args pt, id < P.opaques.size -> argsClosed n args 0 ->
    List.Mem pt (P.opaques.getD id default).bounds ->
    predClosed n (.traitBound (.opaqueRef id args) (substItemPTR (splitArgs args).1 (splitArgs args).2.1 pt)) 0
  closure_parts : forall n cid args u, cid < P.closures.size -> argsClosed n args 0 ->
    List.Mem u ((P.closures.getD cid default).captures ++
      (P.closures.getD cid default).sigParams ++ [(P.closures.getD cid default).sigRet]) ->
    tyClosed n (substItemTy (splitArgs args).1 (splitArgs args).2.1 u) 0
  assoc_rhs : forall G D s tr args id aid gargs rhs,
    CtxFresh G -> tyClosed G.nextFresh s 0 -> argsClosed G.nextFresh args 0 ->
    argsClosed G.nextFresh gargs 0 ->
    ts.resolve G D .soundness s tr args = some id -> ts.assocOf id aid gargs = some rhs ->
    tyClosed G.nextFresh rhs 0
  assoc_item_bounds : forall n s tr args ad ib, tr < P.traits.size ->
    tyClosed n s 0 -> argsClosed n args 0 ->
    List.Mem ad (P.traits.getD tr default).assocs ->
    ad.arityLt = 0 -> ad.arityTy = 0 -> List.Mem ib ad.itemBounds ->
    predClosed n (substItemPred (splitArgs args).1 ((splitArgs args).2.1 ++ [s]) ib) 0
  impl_clauses : forall n s targs imIdx imLts imTys cl, imIdx < P.impls.size ->
    tyClosed n s 0 -> argsClosed n targs 0 ->
    imLts.length = (P.impls.getD imIdx default).arityLt ->
    imTys.length = (P.impls.getD imIdx default).arityTy ->
    (forall l, List.Mem l imLts -> ltClosed n 0 l) ->
    substItemTy imLts imTys (P.impls.getD imIdx default).selfTy = s ->
    substItemArgs imLts imTys (P.impls.getD imIdx default).targs = targs ->
    List.Mem cl (P.impls.getD imIdx default).clauses ->
    predClosed n (substItemPred imLts imTys cl) 0
  impl_assoc_rhs : forall n s targs gargs imIdx imLts imTys iab, imIdx < P.impls.size ->
    tyClosed n s 0 -> argsClosed n targs 0 -> argsClosed n gargs 0 ->
    imLts.length = (P.impls.getD imIdx default).arityLt ->
    imTys.length = (P.impls.getD imIdx default).arityTy ->
    (forall l, List.Mem l imLts -> ltClosed n 0 l) ->
    substItemTy imLts imTys (P.impls.getD imIdx default).selfTy = s ->
    substItemArgs imLts imTys (P.impls.getD imIdx default).targs = targs ->
    List.Mem iab (P.impls.getD imIdx default).abinds ->
    tyClosed n (substItemTy (imLts ++ (splitArgs gargs).1) (imTys ++ (splitArgs gargs).2.1) iab.rhs) 0
  super_assoc_closed : forall n tr ta qtr aid u,
    argsClosed n ta 0 -> SuperAssocOf P tr ta qtr aid u -> tyClosed n u 0

/-- Kripke semantic closure of `rho` under `P`'s impls, assoc bindings, supertraits,
    opaques, closures, ADTs, `Sized`, and locally-nameless extensionality. -/
structure SatProg (P : Prog) (ts : TraitSystem P) (M : Poset) (rho : Val M) : Prop where
  ext : ValExt rho
  impl_sound : forall lt' bv' G D b s tr args id,
    ts.resolve G D b s tr args = some id ->
    ({ rho with lt := lt', bvars := bv' }).traitSat s tr args
  assoc_sound : forall lt' bv' G D b s tr args id aid gargs rhs,
    ts.resolve G D b s tr args = some id -> ts.assocOf id aid gargs = some rhs ->
    let r1 := { rho with lt := lt', bvars := bv' }
    forall c, r1.projIdeal (.proj s tr args aid gargs) c <-> semTyIdeal P M r1 rhs c
  proj_components : forall lt' bv' s tr ta a ga c,
    let r1 := { rho with lt := lt', bvars := bv' }
    semTyIdeal P M r1 s c -> semArgsIdeal P M r1 ta c -> semArgsIdeal P M r1 ga c ->
    r1.projIdeal (.proj s tr ta a ga) c
  proj_norm_congr : forall lt' bv' s s' tr ta a ga,
    let r1 := { rho with lt := lt', bvars := bv' }
    (forall c, semTyIdeal P M r1 s c <-> semTyIdeal P M r1 s' c) ->
    forall c, r1.projIdeal (.proj s tr ta a ga) c <-> r1.projIdeal (.proj s' tr ta a ga) c
  super_sound : forall lt' bv' s tr args ptr,
    let r1 := { rho with lt := lt', bvars := bv' }
    tr < P.traits.size -> List.Mem ptr (P.traits.getD tr default).supers -> r1.traitSat s tr args ->
    let sp := splitArgs args
    SatPred P ts M r1 (.traitBound s (substItemPTR sp.1 (sp.2.1 ++ [s]) ptr))
  assoc_item_bounds_sound : forall lt' bv' s tr args ad ib,
    let r1 := { rho with lt := lt', bvars := bv' }
    tr < P.traits.size -> List.Mem ad (P.traits.getD tr default).assocs ->
    ad.arityLt = 0 -> ad.arityTy = 0 -> List.Mem ib ad.itemBounds -> r1.traitSat s tr args ->
    let sp := splitArgs args
    SatPred P ts M r1 (substItemPred sp.1 (sp.2.1 ++ [s]) ib)
  impl_assoc_sound : forall lt' bv' G D b s tr targs id imIdx imLts imTys iab gargs u0,
    let r1 := { rho with lt := lt', bvars := bv' }
    ts.resolve G D b s tr targs = some id ->
    ts.assocOf id iab.assoc gargs = some u0 ->
    imIdx < P.impls.size ->
    (P.impls.getD imIdx default).isNeg = false ->
    (P.impls.getD imIdx default).traitId = tr ->
    imLts.length = (P.impls.getD imIdx default).arityLt ->
    imTys.length = (P.impls.getD imIdx default).arityTy ->
    substItemTy imLts imTys (P.impls.getD imIdx default).selfTy = s ->
    substItemArgs imLts imTys (P.impls.getD imIdx default).targs = targs ->
    List.Mem iab (P.impls.getD imIdx default).abinds ->
    (forall cl, List.Mem cl (P.impls.getD imIdx default).clauses ->
      SatPred P ts M r1 (substItemPred imLts imTys cl)) ->
    forall c, r1.projIdeal (.proj s tr targs iab.assoc gargs) c <->
      semTyIdeal P M r1 (substItemTy (imLts ++ (splitArgs gargs).1) (imTys ++ (splitArgs gargs).2.1) iab.rhs) c
  dyn_self_sound : forall lt' bv' tr ta ab lObj,
    ({ rho with lt := lt', bvars := bv' }).traitSat (.dynTrait (.mk (.mk 0 []) tr ta ab) lObj) tr ta
  dyn_assoc_sound : forall lt' bv' tr ta ab lObj qtr aid u,
    let r1 := { rho with lt := lt', bvars := bv' }
    List.Mem (.mk qtr aid u) ab ->
    forall c, r1.projIdeal (.proj (.dynTrait (.mk (.mk 0 []) tr ta ab) lObj) tr ta aid []) c <-> semTyIdeal P M r1 u c
  dyn_super_assoc_sound : forall lt' bv' tr ta ab lObj qtr aid u,
    let r1 := { rho with lt := lt', bvars := bv' }
    SuperAssocOf P tr ta qtr aid u ->
    forall c, r1.projIdeal (.proj (.dynTrait (.mk (.mk 0 []) tr ta ab) lObj) tr ta aid []) c <-> semTyIdeal P M r1 u c
  opaque_outlives : forall lt' bv' id args ol,
    let r1 := { rho with lt := lt', bvars := bv' }
    id < P.opaques.size -> List.Mem ol (P.opaques.getD id default).outlives ->
    semTyIdeal P M r1 (.opaqueRef id args) (evalLt r1 (substItemLt (splitArgs args).1 ol))
  opaque_bounds : forall lt' bv' id args pt,
    let r1 := { rho with lt := lt', bvars := bv' }
    id < P.opaques.size -> List.Mem pt (P.opaques.getD id default).bounds ->
    let sp := splitArgs args
    SatPred P ts M r1 (.traitBound (.opaqueRef id args) (substItemPTR sp.1 sp.2.1 pt))
  closure_ideal : forall lt' bv' cid args c,
    let r1 := { rho with lt := lt', bvars := bv' }
    cid < P.closures.size ->
    (forall u, List.Mem u ((P.closures.getD cid default).captures ++
      (P.closures.getD cid default).sigParams ++ [(P.closures.getD cid default).sigRet]) ->
      semTyIdeal P M r1 (substItemTy (splitArgs args).1 (splitArgs args).2.1 u) c) ->
    r1.closureIdeal cid args c
  adt_clauses_sound : forall lt' bv' id args,
    let r1 := { rho with lt := lt', bvars := bv' }
    id < P.adts.size ->
    (forall q, List.Mem q (P.adts.getD id default).clauses ->
      SatPred P ts M r1 (substItemPred (splitArgs args).1 (splitArgs args).2.1 q)) ->
    r1.adtClausesSat id args
  sized_closed : forall lt' bv',
    let r1 := { rho with lt := lt', bvars := bv' }
    r1.sizedSat (.prim .i32) /\ r1.sizedSat (.prim .bool) /\ r1.sizedSat (.prim .unit) /\
    (forall l m t, r1.sizedSat (.ref l m t)) /\
    (forall m t, r1.sizedSat (.rawPtr m t)) /\
    (forall bd ps r, r1.sizedSat (.fnPtr bd ps r)) /\
    (forall id args, id < P.adts.size ->
      (forall f, List.Mem f (P.adts.getD id default).fields ->
        r1.sizedSat (substItemTy (splitArgs args).1 (splitArgs args).2.1 f)) ->
      r1.sizedSat (.adt id args)) /\
    (forall cid args, cid < P.closures.size ->
      (forall u, List.Mem u (P.closures.getD cid default).captures ->
        r1.sizedSat (substItemTy (splitArgs args).1 (splitArgs args).2.1 u)) ->
      r1.sizedSat (.closureRef cid args))

/-! 5. Erased operational semantics and store well-formedness -/

abbrev Addr := Nat
abbrev VTable := Prod TraitId (Prod (List ErasedArg) (List ErasedAbind))
abbrev PinTag := Prod TraitId (Prod Ty (List GenericArg))

inductive RVal where
  | prim (p : Prim)
  | ref (addr : Addr) (m : Mut) (inner : ErasedTy)
  | ptr (addr : Addr) (m : Mut) (inner : ErasedTy)
  | adt (id : AdtId) (args : List ErasedArg) (fields : List (Prod FieldId RVal))
  | dyn (addr : Addr) (traitId : TraitId) (targs : List ErasedArg) (abinds : List ErasedAbind)
  | fnPtr (params : List ErasedTy) (ret : ErasedTy)
  | opaque (id : OpaqId) (args : List ErasedArg)
  | closure (id : ClosId) (args : List ErasedArg)
  | tvar (id : TyVarId)
  | proj (selfTy : ErasedTy) (traitId : TraitId) (targs : List ErasedArg)
         (assoc : AssocId) (gargs : List ErasedArg)
  deriving Repr

def RVal.erasedTy : RVal -> ErasedTy
  | .prim p => .prim p | .ref _ m t => .ref m t | .ptr _ m t => .rawPtr m t
  | .adt id args _ => .adt id args | .dyn _ tr ta ab => .dynTrait tr ta ab
  | .fnPtr ps r => .fnPtr ps r | .opaque id args => .opaqueRef id args
  | .closure id args => .closureRef id args | .tvar id => .tvar id
  | .proj s tr ta a ga => .proj s tr ta a ga

structure Store (M : Poset) where
  alive    : Addr -> Bool
  allocReg : Addr -> M.Carrier
  heap     : Addr -> Option RVal
  locals   : List (Prod LocalId RVal)
  vtables  : Addr -> Option VTable
  pinImpl  : Addr -> Option PinTag
  nextAddr : Addr := 0

inductive StuckReason where
  | danglingRead | illFormedDrop | vtableMismatch | pinDerefMismatch
  | typeMismatch | unboundLocal | unboundItem
  deriving DecidableEq, Repr, BEq

inductive StepResult (M : Poset) where
  | stepped (st' : Store M) | halted (v : Option RVal) | stuck (reason : StuckReason)

def lookupAssoc {a : Type u} (k : Nat) : List (Prod Nat a) -> Option a
  | [] => none
  | (x, v) :: r => match Nat.beq x k with | true => some v | false => lookupAssoc k r

def removeAssoc {a : Type u} (k : Nat) : List (Prod Nat a) -> List (Prod Nat a)
  | [] => []
  | (x, v) :: r => match Nat.beq x k with | true => removeAssoc k r | false => (x, v) :: removeAssoc k r

def updFn {a : Type u} (k : Addr) (v : a) (f : Addr -> a) (x : Addr) : a :=
  match Nat.beq x k with | true => v | false => f x

def Store.setLocal {M : Poset} (st : Store M) (x : LocalId) (v : RVal) : Store M := { st with locals := (x, v) :: st.locals }
def Store.removeLocal {M : Poset} (st : Store M) (x : LocalId) : Store M := { st with locals := removeAssoc x st.locals }

def allocCell {M : Poset} (st : Store M) (reg : M.Carrier) (hv : Option RVal) (vt : Option VTable) :
    Prod (Store M) Addr :=
  let a := st.nextAddr
  ({ st with alive := updFn a true st.alive, allocReg := updFn a reg st.allocReg
             heap := updFn a hv st.heap, vtables := updFn a vt st.vtables
             pinImpl := updFn a none st.pinImpl, nextAddr := Nat.succ a }, a)

def allocDefault {M : Poset} (st : Store M) : ErasedTy -> Prod (Store M) RVal
  | .prim p => (st, .prim p)
  | .ref m t => let r := allocCell st M.top none none; (r.1, .ref r.2 m t)
  | .rawPtr m t => (st, .ptr 0 m t)
  | .adt id args => (st, .adt id args [])
  | .tvar id => (st, .tvar id)
  | .proj s tr ta a ga => (st, .proj s tr ta a ga)
  | .dynTrait tr ta ab => let r := allocCell st M.top none (some (tr, (ta, ab))); (r.1, .dyn r.2 tr ta ab)
  | .fnPtr ps r => (st, .fnPtr ps r)
  | .opaqueRef id args => (st, .opaque id args)
  | .closureRef id args => (st, .closure id args)

def allocLet {M : Poset} (st : Store M) (dst : LocalId) (et : ErasedTy) : StepResult M :=
  let r := allocDefault st et; .stepped (r.1.setLocal dst r.2)

def isLiveVal {M : Poset} (st : Store M) : RVal -> Bool
  | .ref a _ _ | .dyn a _ _ _ => st.alive a
  | .prim _ | .ptr _ _ _ | .adt _ _ _ | .fnPtr _ _ | .opaque _ _ | .closure _ _ | .tvar _ | .proj _ _ _ _ _ => true

def erasedArgsTys : List ErasedArg -> List ErasedTy
  | [] => [] | .ty t :: r => t :: erasedArgsTys r | .const _ :: r => erasedArgsTys r

mutual
  def substErasedArg (tys : List ErasedTy) : ErasedArg -> ErasedArg
    | .ty t => .ty (substErasedTy tys t) | .const c => .const c
  def substErasedArgs (tys : List ErasedTy) : List ErasedArg -> List ErasedArg
    | [] => [] | a :: r => substErasedArg tys a :: substErasedArgs tys r
  def substErasedAbinds (tys : List ErasedTy) : List ErasedAbind -> List ErasedAbind
    | [] => [] | (d, (a, t)) :: r => (d, (a, substErasedTy tys t)) :: substErasedAbinds tys r
  def substErasedTys (tys : List ErasedTy) : List ErasedTy -> List ErasedTy
    | [] => [] | t :: r => substErasedTy tys t :: substErasedTys tys r
  def substErasedTy (tys : List ErasedTy) : ErasedTy -> ErasedTy
    | .prim p => .prim p | .ref m t => .ref m (substErasedTy tys t)
    | .rawPtr m t => .rawPtr m (substErasedTy tys t) | .adt id a => .adt id (substErasedArgs tys a)
    | .tvar id => listGet tys id (.tvar id)
    | .proj s tr ta a ga => .proj (substErasedTy tys s) tr (substErasedArgs tys ta) a (substErasedArgs tys ga)
    | .dynTrait tr ta ab => .dynTrait tr (substErasedArgs tys ta) (substErasedAbinds tys ab)
    | .fnPtr ps r => .fnPtr (substErasedTys tys ps) (substErasedTy tys r)
    | .opaqueRef id a => .opaqueRef id (substErasedArgs tys a)
    | .closureRef id a => .closureRef id (substErasedArgs tys a)
end

def listGetSem {a : Type u} : List a -> Nat -> Option a
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => listGetSem xs n

def superEdgesAux (ts : Array TraitDef) (i : Nat) : Nat -> List (Prod Nat Nat)
  | 0 => []
  | rem + 1 =>
    let cur := if h : i < ts.size then (ts[i]'h).supers.map fun s => (i + 1, s.traitId + 1) else []
    cur ++ superEdgesAux ts (i + 1) rem

def reachRelax (acc : List Nat) (changed : Bool) : List (Prod Nat Nat) -> Prod (List Nat) Bool
  | [] => (acc, changed)
  | (a, b) :: r =>
    if memNat a acc then
      if memNat b acc then reachRelax acc changed r else reachRelax (b :: acc) true r
    else reachRelax acc changed r

def reachClose (E : List (Prod Nat Nat)) : Nat -> List Nat -> List Nat
  | 0, acc => acc
  | fuel + 1, acc => match reachRelax acc false E with | (acc', false) => acc' | (acc', true) => reachClose E fuel acc'

def decSuper (P : Prog) (sub sup : TraitId) : Bool :=
  let cl := reachClose (superEdgesAux P.traits 0 P.traits.size) (P.traits.size + 1) [sub + 1]
  memNat (sup + 1) cl || memNat 0 cl

def mutEqSem : Mut -> Mut -> Bool
  | .imm, .imm | .mut, .mut => true | .imm, .mut | .mut, .imm => false

def erasedCompat (P : Prog) (dir : Nat) : ErasedTy -> ErasedTy -> Bool
  | .prim p1 => fun | .prim p2 => beqErasedTy (.prim p1) (.prim p2) | .proj .. => true | _ => false
  | .tvar i1 => fun | .tvar i2 => Nat.beq i1 i2 | .proj .. => true | _ => false
  | .ref m1 u1 => fun
    | .ref m2 u2 => mutEqSem m1 m2 && match m1 with | .imm => erasedCompat P dir u1 u2 | .mut => erasedCompat P 2 u1 u2
    | .proj .. => true | _ => false
  | .rawPtr m1 u1 => fun
    | .rawPtr m2 u2 => mutEqSem m1 m2 && match m1 with | .imm => erasedCompat P dir u1 u2 | .mut => erasedCompat P 2 u1 u2
    | .proj .. => true | _ => false
  | .adt i1 _ => fun | .adt i2 _ => Nat.beq i1 i2 | .proj .. => true | _ => false
  | .dynTrait t1 _ _ => fun
    | .dynTrait t2 _ _ => match dir with | 0 => decSuper P t1 t2 | 1 => decSuper P t2 t1 | _ => decSuper P t1 t2 && decSuper P t2 t1
    | .proj .. => true | _ => false
  | .fnPtr ps1 _ => fun | .fnPtr ps2 _ => Nat.beq ps1.length ps2.length | .proj .. => true | _ => false
  | .opaqueRef i1 _ => fun | .opaqueRef i2 _ => Nat.beq i1 i2 | .proj .. => true | _ => false
  | .closureRef i1 _ => fun | .closureRef i2 _ => Nat.beq i1 i2 | .proj .. => true | _ => false
  | .proj .. => fun _ => true

def checkPinCompat {P : Prog} {M : Poset} (ts : TraitSystem P) (st : Store M)
    (a : Addr) (vEt targetEt : ErasedTy) : Bool :=
  match st.pinImpl a with
  | none => true
  | some (tr, (origTy, targs)) =>
    (ts.resolve Ctx.empty [] .soundness origTy tr targs).isSome && erasedCompat P 0 vEt targetEt

def lookupAdtFields (ls : List (Prod LocalId RVal)) (fields : List (Prod FieldId LocalId))
    (fi : Nat) : Nat -> Option (List (Prod FieldId RVal))
  | 0 => some []
  | rem + 1 =>
    match lookupAssoc fi fields with
    | none => none
    | some lid => match lookupAssoc lid ls, lookupAdtFields ls fields (fi + 1) rem with
      | some v, some fvs => some ((fi, v) :: fvs) | _, _ => none

def allBound (ls : List (Prod LocalId RVal)) : List LocalId -> Bool
  | [] => true
  | lid :: r => match lookupAssoc lid ls with | none => false | some _ => allBound ls r

def withLocal {M : Poset} (st : Store M) (x : LocalId) (k : RVal -> StepResult M) : StepResult M :=
  match lookupAssoc x st.locals with | none => .stuck .unboundLocal | some v => k v

def rvalDepthList : List (Prod FieldId RVal) -> Nat
  | [] => 0
  | (_, v) :: r =>
    let dv := match v with
      | .adt _ _ [] => 0
      | .adt _ _ fvs@(_ :: _) => 1 + rvalDepthList fvs
      | _ => 0
    Nat.max dv (rvalDepthList r)

def rvalDepth : RVal -> Nat
  | .adt _ _ [] => 0
  | .adt _ _ fvs@(_ :: _) => 1 + rvalDepthList fvs
  | _ => 0

mutual
  def retagRValAux {M : Poset} (P : Prog) (ts : TraitSystem P) (st : Store M) :
      Nat -> RVal -> ErasedTy -> Except StuckReason (Prod (Store M) RVal)
    | _, .proj .., et => .ok (allocDefault st et)
    | _, v, .proj s tr ta a ga =>
      if !(isLiveVal st v) then .error .danglingRead
      else .ok (allocDefault st (.proj s tr ta a ga))
    | _, .prim p1, .prim p2 =>
      if beqErasedTy (.prim p1) (.prim p2) then .ok (st, .prim p2) else .error .typeMismatch
    | _, .tvar i1, .tvar i2 =>
      if Nat.beq i1 i2 then .ok (st, .tvar i2) else .error .typeMismatch
    | _, .ref a m1 u1, .ref m2 u2 =>
      if !(st.alive a) then .error .danglingRead
      else if !(checkPinCompat ts st a (.ref m1 u1) (.ref m2 u2)) then .error .pinDerefMismatch
      else if erasedCompat P 0 (.ref m1 u1) (.ref m2 u2) then .ok (st, .ref a m2 u2)
      else .error .typeMismatch
    | _, .ptr a m1 u1, .rawPtr m2 u2 =>
      if erasedCompat P 0 (.rawPtr m1 u1) (.rawPtr m2 u2) then .ok (st, .ptr a m2 u2)
      else .error .typeMismatch
    | _, .adt i1 _ [], .adt i2 a2 =>
      if Nat.beq i1 i2 then .ok (st, .adt i2 a2 []) else .error .typeMismatch
    | 0, .adt _ _ (_ :: _), .adt _ _ => .error .typeMismatch
    | d + 1, .adt i1 a1 fvs, .adt i2 a2 =>
      if !(Nat.beq i1 i2) then .error .typeMismatch
      else
        let ad := P.adts.getD i2 default
        match retagFieldsAux P ts st d ad.fields (erasedArgsTys a1) fvs with
        | .error e => .error e
        | .ok (st1, fvs1) =>
          match retagFieldsAux P ts st1 d ad.fields (erasedArgsTys a2) fvs1 with
          | .error e => .error e
          | .ok (st2, fvs2) => .ok (st2, .adt i2 a2 fvs2)
    | _, .dyn a t1 _ _, .dynTrait t2 a2 ab2 =>
      if !(st.alive a) then .error .danglingRead
      else match st.vtables a with
        | some (t0, _) =>
          if Nat.beq t0 t1 && decSuper P t0 t2 then
            let r := allocCell st (st.allocReg a) (st.heap a) (some (t2, (a2, ab2)))
            .ok (r.1, .dyn r.2 t2 a2 ab2)
          else .error .vtableMismatch
        | none => .error .vtableMismatch
    | _, .fnPtr ps1 _, .fnPtr ps2 r2 =>
      if Nat.beq ps1.length ps2.length then .ok (st, .fnPtr ps2 r2) else .error .typeMismatch
    | _, .opaque i1 _, .opaqueRef i2 a2 =>
      if Nat.beq i1 i2 then .ok (st, .opaque i2 a2) else .error .typeMismatch
    | _, .closure i1 _, .closureRef i2 a2 =>
      if Nat.beq i1 i2 then .ok (st, .closure i2 a2) else .error .typeMismatch
    | _, _, _ => .error .typeMismatch

  def retagFieldsAux {M : Poset} (P : Prog) (ts : TraitSystem P) (st : Store M) (d : Nat)
      (fieldTys : List Ty) (etys : List ErasedTy) :
      List (Prod FieldId RVal) -> Except StuckReason (Prod (Store M) (List (Prod FieldId RVal)))
    | [] => .ok (st, [])
    | (fi, fv) :: rest =>
      match listGetSem fieldTys fi with
      | none =>
        match retagFieldsAux P ts st d fieldTys etys rest with
        | .error e => .error e | .ok (st', r') => .ok (st', (fi, fv) :: r')
      | some raw =>
        match retagRValAux P ts st d fv (substErasedTy etys (eraseTy raw)) with
        | .error e => .error e
        | .ok (st1, fv') =>
          match retagFieldsAux P ts st1 d fieldTys etys rest with
          | .error e => .error e | .ok (st2, r') => .ok (st2, (fi, fv') :: r')
end

def retagRVal {M : Poset} (P : Prog) (ts : TraitSystem P) (st : Store M)
    (v : RVal) (et : ErasedTy) : Except StuckReason (Prod (Store M) RVal) :=
  retagRValAux P ts st (rvalDepth v) v et

def stepSubCoerce {P : Prog} {M : Poset} (ts : TraitSystem P) (st : Store M)
    (dst : LocalId) (v : RVal) (targetTy : Ty) : StepResult M :=
  match retagRVal P ts st v (eraseTy targetTy) with
  | .ok (st', v') => .stepped (st'.setLocal dst v')
  | .error e => .stuck e

def stepReadField {M : Poset} (P : Prog) (ts : TraitSystem P) (st : Store M)
    (dst : LocalId) (aid : AdtId) (eargs : List ErasedArg) (fvs : List (Prod FieldId RVal))
    (fid : FieldId) (tyOpt : Option Ty) : StepResult M :=
  match lookupAssoc fid fvs with
  | some fv => match tyOpt with
    | none => .stepped (st.setLocal dst fv)
    | some ty => stepSubCoerce ts st dst fv ty
  | none => match tyOpt with
    | some ty => allocLet st dst (eraseTy ty)
    | none =>
      if !(Nat.blt aid P.adts.size) then .stuck .typeMismatch
      else match listGetSem (P.adts.getD aid default).fields fid with
        | some raw => allocLet st dst (substErasedTy (erasedArgsTys eargs) (eraseTy raw))
        | none => .stuck .typeMismatch

/-- Small-step operational semantics on erased runtime values (all 13 `Stmt` forms). -/
def Step {M : Poset} (P : Prog) (ts : TraitSystem P) (st : Store M) : Stmt -> StepResult M
  | .letVar dst ty none => allocLet st dst (eraseTy ty)
  | .letVar dst ty (some src) => withLocal st src fun v => stepSubCoerce ts st dst v ty
  | .borrow dst m src _ => withLocal st src fun v =>
    let r := allocCell st M.top (some v) none; .stepped (r.1.setLocal dst (.ref r.2 m v.erasedTy))
  | .construct dst aid args fields =>
    if !(Nat.blt aid P.adts.size) then .stuck .unboundItem
    else match lookupAdtFields st.locals fields 0 (P.adts.getD aid default).fields.length with
      | none => .stuck .unboundLocal | some fvs => .stepped (st.setLocal dst (.adt aid (eraseArgs args) fvs))
  | .readLocal dst src fOpt => withLocal st src fun v =>
    if !(isLiveVal st v) then .stuck .danglingRead
    else match fOpt, v with
      | none, _ => .stepped (st.setLocal dst v)
      | some fid, .adt aid eargs fvs => stepReadField P ts st dst aid eargs fvs fid none
      | some _, _ => .stuck .typeMismatch
  | .projectField dst src fid tyOpt => withLocal st src fun v =>
    match v with
    | .adt aid eargs fvs => stepReadField P ts st dst aid eargs fvs fid tyOpt
    | .ref a _ _ =>
      if !(st.alive a) then .stuck .danglingRead
      else match st.heap a with
        | some (.adt aid eargs fvs) => stepReadField P ts st dst aid eargs fvs fid tyOpt
        | _ => match tyOpt with | some ty => allocLet st dst (eraseTy ty) | none => .stuck .typeMismatch
    | _ => .stuck .typeMismatch
  | .readConst dst cid args =>
    if !(Nat.blt cid P.consts.size) then .stuck .unboundItem
    else let sp := splitArgs args; allocLet st dst (eraseTy (substItemTy sp.1 sp.2.1 (P.consts.getD cid default).ty))
  | .writeField target fid val => withLocal st target fun tv => withLocal st val fun vv =>
    match tv with
    | .adt aid args fvs => .stepped (st.setLocal target (.adt aid args ((fid, vv) :: removeAssoc fid fvs)))
    | _ => .stuck .typeMismatch
  | .subCoerce dst src targetTy => withLocal st src fun v => stepSubCoerce ts st dst v targetTy
  | .castPtr dst src targetTy => withLocal st src fun v =>
    match v, eraseTy targetTy with
    | .ptr a _ _, .rawPtr m2 inner2 => .stepped (st.setLocal dst (.ptr a m2 inner2))
    | _, _ => .stuck .typeMismatch
  | .call dstOpt callee args callArgs =>
    if !(Nat.blt callee P.fns.size) then .stuck .unboundItem
    else if !(allBound st.locals callArgs) then .stuck .unboundLocal
    else match dstOpt with
      | none => .stepped st
      | some dst => let sp := splitArgs args; allocLet st dst (eraseTy (substItemTy sp.1 sp.2.1 (P.fns.getD callee default).ret))
  | .dynAnyDowncast dst src targetTy => withLocal st src fun v =>
    match v with
    | .dyn a _ _ _ => if !(st.alive a) then .stuck .danglingRead else allocLet st dst (eraseTy targetTy)
    | _ => .stuck .typeMismatch
  | .dropLocal src => withLocal st src fun v =>
    match v with
    | .adt aid _ _ => if Nat.blt aid P.adts.size then .stepped (st.removeLocal src) else .stuck .illFormedDrop
    | .ref a _ _ => if st.alive a then .stepped (st.removeLocal src) else .stuck .illFormedDrop
    | _ => .stepped (st.removeLocal src)
  | .ret none => .halted none
  | .ret (some src) => withLocal st src fun v => .halted (some v)

/-! Well-formedness of an erased runtime value against a `LocalState` (structurally recursive on `v`). -/
mutual
  def argHeadsOk (P : Prog) : GenericArg -> Prop
    | .ty t => tyHeadsOk P t | .lt _ | .const _ => True
  def argsHeadsOk (P : Prog) : List GenericArg -> Prop
    | [] => True | a :: r => argHeadsOk P a /\ argsHeadsOk P r
  def abindsHeadsOk (P : Prog) : List AssocBinding -> Prop
    | [] => True | .mk _ _ t :: r => tyHeadsOk P t /\ abindsHeadsOk P r
  def tysHeadsOk (P : Prog) : List Ty -> Prop
    | [] => True | t :: r => tyHeadsOk P t /\ tysHeadsOk P r
  def tyHeadsOk (P : Prog) : Ty -> Prop
    | .prim _ | .tvar _ => True
    | .ref _ _ u | .rawPtr _ u => tyHeadsOk P u
    | .adt id gs => id < P.adts.size /\ argsHeadsOk P gs
    | .proj s tr ta _ ga => tr < P.traits.size /\ tyHeadsOk P s /\ argsHeadsOk P ta /\ argsHeadsOk P ga
    | .dynTrait (.mk _ tr ta ab) _ => tr < P.traits.size /\ argsHeadsOk P ta /\ abindsHeadsOk P ab
    | .fnPtr _ ps r => tysHeadsOk P ps /\ tyHeadsOk P r
    | .opaqueRef id gs => id < P.opaques.size /\ argsHeadsOk P gs
    | .closureRef id gs => id < P.closures.size /\ argsHeadsOk P gs
end

section
variable (P : Prog) (ts : TraitSystem P) (M : Poset) (rho : Val M) (now : M.Carrier) (st : Store M)
mutual
  def ValWf : RVal -> Ty -> Prop
    | .ref a m1 u1, .ref l m2 u2 =>
      .ref m1 u1 = eraseTy (.ref l m2 u2) /\ tyHeadsOk P (.ref l m2 u2) /\
      st.alive a = true /\ M.ge (st.allocReg a) (evalLt rho l) /\ M.ge (st.allocReg a) now /\
      (forall tr origTy targs, st.pinImpl a = some (tr, (origTy, targs)) ->
        Exists fun id : ts.ImplId =>
          ts.resolve Ctx.empty [] .soundness origTy tr targs = some id /\
          (eraseTy origTy = eraseTy (.ref l m2 u2) ->
            forall id2, ts.resolve Ctx.empty [] .soundness (.ref l m2 u2) tr targs = some id2 ->
              id = id2 /\ forall aid gargs, ts.assocOf id aid gargs = ts.assocOf id2 aid gargs))
    | .dyn a tr ta ab, .dynTrait ptr l =>
      .dynTrait tr ta ab = eraseTy (.dynTrait ptr l) /\ tyHeadsOk P (.dynTrait ptr l) /\
      st.alive a = true /\ M.ge (st.allocReg a) (evalLt rho l) /\
      st.vtables a = some (tr, (ta, ab))
    | .adt aid eargs fvs, .adt aid2 args =>
      .adt aid eargs = eraseTy (.adt aid2 args) /\ tyHeadsOk P (.adt aid2 args) /\
      PlainFieldsWf (P.adts.getD aid default).fields args fvs
    | v, t => v.erasedTy = eraseTy t /\ tyHeadsOk P t

  def PlainFieldsWf (fieldTys : List Ty) (args : List GenericArg) : List (Prod FieldId RVal) -> Prop
    | [] => True
    | (fi, fv) :: rest =>
      (forall raw, listGetSem fieldTys fi = some raw ->
        ValWf fv (substItemTy (splitArgs args).1 (splitArgs args).2.1 raw)) /\
      PlainFieldsWf fieldTys args rest

  def SlotFieldsWf (fieldTys : List Ty) (args : List GenericArg)
      (slots : List (Prod FieldId LocalState)) : List (Prod FieldId RVal) -> Prop
    | [] => True
    | (fi, fv) :: rest =>
      (forall raw, listGetSem fieldTys fi = some raw ->
        match lookupAssoc fi slots with
        | some fst => LocalStateWfAux fv fst
        | none => ValWf fv (substItemTy (splitArgs args).1 (splitArgs args).2.1 raw)) /\
      SlotFieldsWf fieldTys args slots rest

  def LocalStateWfAux : RVal -> LocalState -> Prop
    | v, .plain t => ValWf v t
    | .adt aid' eargs fvs, .adtState aid args slots =>
      aid' = aid /\ eargs = eraseArgs args /\ tyHeadsOk P (.adt aid args) /\
      (forall fi fst, lookupAssoc fi slots = some fst ->
        Exists fun raw => listGetSem (P.adts.getD aid default).fields fi = some raw) /\
      (forall fi raw fst, listGetSem (P.adts.getD aid default).fields fi = some raw ->
        lookupAssoc fi slots = some fst -> lookupAssoc fi fvs = none ->
        fst = .plain (substItemTy (splitArgs args).1 (splitArgs args).2.1 raw)) /\
      SlotFieldsWf (P.adts.getD aid default).fields args slots fvs
    | _, .adtState _ _ _ => False
end
end

def LocalStateWf (P : Prog) (ts : TraitSystem P) (M : Poset) (rho : Val M) (now : M.Carrier)
    (st : Store M) (lst : LocalState) (v : RVal) : Prop :=
  LocalStateWfAux P ts M rho now st v lst

/-- Store well-formedness against flow-sensitive local environment `L`. -/
def StoreWf (P : Prog) (ts : TraitSystem P) (M : Poset) (rho : Val M) (now : M.Carrier)
    (st : Store M) (L : LocalEnv) : Prop :=
  (forall x lst, lookupAssoc x L = some lst ->
    Exists fun v => lookupAssoc x st.locals = some v /\ LocalStateWf P ts M rho now st lst v) /\
  (forall a, st.alive a = true -> a < st.nextAddr)

end MiniRustTy
