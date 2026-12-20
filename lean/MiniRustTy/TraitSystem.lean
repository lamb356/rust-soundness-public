/-
  MiniRustTy.TraitSystem
  Minimal 5-field TraitSystem plug-in seam (Wall A / Wall B boundary),
  erased-header program coherence CoherentErasedProg, zero-axiom erased-header
  matching helper resolveImplIdx, and computable defaultTraitSystem.
  Pure core Lean v4.34.0 (zero Mathlib).
-/
import MiniRustTy.Syntax
import MiniRustTy.Subst

namespace MiniRustTy

/-- Minimal 5-field trait-resolution interface parameterized by program `P`. -/
structure TraitSystem (P : Prog) where
  ImplId         : Type
  resolve        : Ctx -> Delta -> Bias -> Ty -> TraitId -> List GenericArg -> Option ImplId
  assocOf        : ImplId -> AssocId -> List GenericArg -> Option Ty
  erasureCompat  : forall G D b t1 t2 tr args id1 id2,
                     eraseTy t1 = eraseTy t2 ->
                     resolve G D b t1 tr args = some id1 ->
                     resolve G D b t2 tr args = some id2 ->
                     id1 = id2
  anchorCoherent : forall G D t1 t2 tr args id1 id2 aid gargs,
                     resolve G D .soundness t1 tr args = some id1 ->
                     resolve G D .soundness t2 tr args = some id2 ->
                     id1 = id2 ->
                     assocOf id1 aid gargs = assocOf id2 aid gargs

/-! Zero-axiom erased-header pattern matching (quantifying `tvar 0 .. arityTy - 1`). -/

private abbrev TyBind := Prod TyVarId ErasedTy
private abbrev BindOpt := Option (List TyBind)

private def lookupBind (k : TyVarId) : List TyBind -> Option ErasedTy
  | [] => none
  | (i, t) :: rest =>
    match Nat.beq i k with
    | true => some t
    | false => lookupBind k rest

private def bindOptAnd (o : BindOpt) (k : List TyBind -> BindOpt) : BindOpt :=
  match o with
  | none => none
  | some env => k env

private def guardBool (b : Bool) (env : List TyBind) : BindOpt :=
  match b with
  | true => some env
  | false => none

private def eqMut : Mut -> Mut -> Bool
  | .imm => fun | .imm => true | .mut => false
  | .mut => fun | .imm => false | .mut => true

section
variable (arityTy : Nat)
mutual
  def matchErasedArg : ErasedArg -> ErasedArg -> List TyBind -> BindOpt
    | .ty a => fun | .ty b => matchErasedTy a b | .const _ => fun _ => none
    | .const a => fun
      | .const b => guardBool (beqErasedArg (.const a) (.const b))
      | .ty _ => fun _ => none

  def matchErasedArgs : List ErasedArg -> List ErasedArg -> List TyBind -> BindOpt
    | [] => fun | [] => some | _ :: _ => fun _ => none
    | a :: as_ => fun
      | b :: bs => fun env => bindOptAnd (matchErasedArg a b env) (matchErasedArgs as_ bs)
      | [] => fun _ => none

  def matchErasedAbinds : List ErasedAbind -> List ErasedAbind -> List TyBind -> BindOpt
    | [] => fun | [] => some | _ :: _ => fun _ => none
    | (d1, (a1, t1)) :: r1 => fun
      | (d2, (a2, t2)) :: r2 => fun env =>
        match Nat.beq d1 d2 with
        | false => none
        | true =>
          match Nat.beq a1 a2 with
          | false => none
          | true => bindOptAnd (matchErasedTy t1 t2 env) (matchErasedAbinds r1 r2)
      | [] => fun _ => none

  def matchErasedTy : ErasedTy -> ErasedTy -> List TyBind -> BindOpt
    | .tvar i => fun tgt env =>
      match Nat.blt i arityTy with
      | true =>
        match lookupBind i env with
        | none => some ((i, tgt) :: env)
        | some prev => guardBool (beqErasedTy prev tgt) env
      | false =>
        match tgt with
        | .tvar j => guardBool (Nat.beq i j) env
        | .prim .. | .ref .. | .rawPtr .. | .adt .. | .proj ..
        | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
    | .prim p1 => fun
      | .prim p2 => guardBool (beqErasedTy (.prim p1) (.prim p2))
      | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj ..
      | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => fun _ => none
    | .ref m1 t1 => fun
      | .ref m2 t2 => fun env =>
        match eqMut m1 m2 with | true => matchErasedTy t1 t2 env | false => none
      | .prim .. | .rawPtr .. | .adt .. | .tvar .. | .proj ..
      | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => fun _ => none
    | .rawPtr m1 t1 => fun
      | .rawPtr m2 t2 => fun env =>
        match eqMut m1 m2 with | true => matchErasedTy t1 t2 env | false => none
      | .prim .. | .ref .. | .adt .. | .tvar .. | .proj ..
      | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => fun _ => none
    | .adt i1 a1 => fun
      | .adt i2 a2 => fun env =>
        match Nat.beq i1 i2 with | true => matchErasedArgs a1 a2 env | false => none
      | .prim .. | .ref .. | .rawPtr .. | .tvar .. | .proj ..
      | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => fun _ => none
    | .proj s1 tr1 ta1 as1 ga1 => fun
      | .proj s2 tr2 ta2 as2 ga2 => fun env =>
        match Nat.beq tr1 tr2 with
        | false => none
        | true =>
          match Nat.beq as1 as2 with
          | false => none
          | true =>
            bindOptAnd (matchErasedTy s1 s2 env) fun e1 =>
              bindOptAnd (matchErasedArgs ta1 ta2 e1) (matchErasedArgs ga1 ga2)
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar ..
      | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => fun _ => none
    | .dynTrait tr1 ta1 ab1 => fun
      | .dynTrait tr2 ta2 ab2 => fun env =>
        match Nat.beq tr1 tr2 with
        | false => none
        | true => bindOptAnd (matchErasedArgs ta1 ta2 env) (matchErasedAbinds ab1 ab2)
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar ..
      | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => fun _ => none
    | .fnPtr ps1 r1 => fun
      | .fnPtr ps2 r2 => fun env =>
        bindOptAnd (matchErasedTys ps1 ps2 env) (matchErasedTy r1 r2)
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar ..
      | .proj .. | .dynTrait .. | .opaqueRef .. | .closureRef .. => fun _ => none
    | .opaqueRef i1 a1 => fun
      | .opaqueRef i2 a2 => fun env =>
        match Nat.beq i1 i2 with | true => matchErasedArgs a1 a2 env | false => none
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar ..
      | .proj .. | .dynTrait .. | .fnPtr .. | .closureRef .. => fun _ => none
    | .closureRef i1 a1 => fun
      | .closureRef i2 a2 => fun env =>
        match Nat.beq i1 i2 with | true => matchErasedArgs a1 a2 env | false => none
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar ..
      | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. => fun _ => none

  def matchErasedTys : List ErasedTy -> List ErasedTy -> List TyBind -> BindOpt
    | [] => fun | [] => some | _ :: _ => fun _ => none
    | a :: as_ => fun
      | b :: bs => fun env => bindOptAnd (matchErasedTy a b env) (matchErasedTys as_ bs)
      | [] => fun _ => none
end
end

/-- True iff `imp` is a positive impl whose erased header matches `(eself, tr, eargs)`. -/
def matchImplHeader (imp : ImplDef) (eself : ErasedTy) (tr : TraitId)
    (eargs : List ErasedArg) : Bool :=
  match imp.isNeg with
  | true => false
  | false =>
    match Nat.beq imp.traitId tr with
    | false => false
    | true =>
      match matchErasedTy imp.arityTy (eraseTy imp.selfTy) eself [] with
      | none => false
      | some env =>
        match matchErasedArgs imp.arityTy (eraseArgs imp.targs) eargs env with
        | none => false
        | some _ => true

private inductive MatchState where
  | zero
  | one (idx : Nat)
  | many

private def defaultImpl : ImplDef :=
  { isNeg := true, isDefault := false, isMinSpec := false, isBuiltin := false
    arityLt := 0, arityTy := 0, selfTy := .prim .unit, traitId := 0
    targs := [], clauses := [], abinds := [] }

private def scanImpls (impls : Array ImplDef) (eself : ErasedTy) (tr : TraitId)
    (eargs : List ErasedArg) : Nat -> Nat -> MatchState -> MatchState
  | 0, _, st => st
  | rem + 1, idx, st =>
    match matchImplHeader (impls.getD idx defaultImpl) eself tr eargs with
    | false => scanImpls impls eself tr eargs rem (Nat.succ idx) st
    | true =>
      match st with
      | .zero => scanImpls impls eself tr eargs rem (Nat.succ idx) (.one idx)
      | .one _ => .many
      | .many => .many

/-- Return the unique matching positive impl index for an already-erased query. -/
def resolveImplIdxErased (impls : Array ImplDef) (eself : ErasedTy) (tr : TraitId)
    (eargs : List ErasedArg) : Option Nat :=
  match scanImpls impls eself tr eargs impls.size 0 .zero with
  | .zero => none
  | .one idx => some idx
  | .many => none

/-- Return the unique matching positive impl index by erased header (`[]` axioms). -/
def resolveImplIdx (P : Prog) (selfTy : Ty) (tr : TraitId) (args : List GenericArg) : Option Nat :=
  resolveImplIdxErased P.impls (eraseTy selfTy) tr (eraseArgs args)

private def findAssocBind (aid : AssocId) : List ImplAssocBind -> Option ImplAssocBind
  | [] => none
  | b :: rest =>
    match Nat.beq b.assoc aid with
    | true => some b
    | false => findAssocBind aid rest

private def shiftLtLookup (off : Nat) (lts : List Lt) (i : LtId) : Lt :=
  match Nat.blt i off with
  | true => .fvar i
  | false => listGet lts (Nat.sub i off) (.fvar i)

private def shiftTyLookup (off : Nat) (tys : List Ty) (i : TyVarId) : Ty :=
  match Nat.blt i off with
  | true => .tvar i
  | false => listGet tys (Nat.sub i off) (.tvar i)

/-- Substitute GAT parameters at `(imp.arityLt + i, imp.arityTy + i)` in an impl assoc RHS. -/
def substGatTy (offLt offTy : Nat) (gargs : List GenericArg) (rhs : Ty) : Ty :=
  match gargs with
  | [] => rhs
  | _ :: _ =>
    let s := splitArgs gargs
    mapAstTy (fun _ _ => 0) (fun _ => substFvarLt (shiftLtLookup offLt s.1))
      (shiftTyLookup offTy s.2.1) rhs 0

/-- Look up an associated type RHS on impl `id` with optional GAT instantiation. -/
def defaultAssocOf (P : Prog) (id : Nat) (aid : AssocId) (gargs : List GenericArg) : Option Ty :=
  match Nat.blt id P.impls.size with
  | false => none
  | true =>
    let imp := P.impls.getD id defaultImpl
    match findAssocBind aid imp.abinds with
    | none => none
    | some b => some (substGatTy imp.arityLt imp.arityTy gargs b.rhs)

/-- Erasure invariance of `resolveImplIdx` in both `selfTy` and `args`. -/
theorem resolveImplIdx_erasure (P : Prog) {t1 t2 : Ty} {tr : TraitId}
    {a1 a2 : List GenericArg} (ht : eraseTy t1 = eraseTy t2) (ha : eraseArgs a1 = eraseArgs a2) :
    resolveImplIdx P t1 tr a1 = resolveImplIdx P t2 tr a2 :=
  Eq.trans (congrArg (fun e => resolveImplIdxErased P.impls e tr (eraseArgs a1)) ht)
    (congrArg (fun a => resolveImplIdxErased P.impls (eraseTy t2) tr a) ha)

/-- Erased-header coherence: no two distinct positive impls share an erased instantiation. -/
def CoherentErasedProg (P : Prog) : Prop :=
  forall (i j : Nat),
    i < P.impls.size ->
    j < P.impls.size ->
    Not (i = j) ->
    forall (tr : TraitId) (eself : ErasedTy) (eargs : List ErasedArg),
      Not (matchImplHeader (P.impls.getD i defaultImpl) eself tr eargs = true /\
           matchImplHeader (P.impls.getD j defaultImpl) eself tr eargs = true)

private theorem scanImpls_one_spec (impls : Array ImplDef) (eself : ErasedTy)
    (tr : TraitId) (eargs : List ErasedArg) :
    forall (rem idx : Nat) (st : MatchState) (k : Nat),
      (forall r, st = .one r ->
        r < idx /\ matchImplHeader (impls.getD r defaultImpl) eself tr eargs = true) ->
      scanImpls impls eself tr eargs rem idx st = .one k ->
      k < idx + rem /\ matchImplHeader (impls.getD k defaultImpl) eself tr eargs = true
  | 0, _, .zero, _, _, h => MatchState.noConfusion h
  | 0, _, .many, _, _, h => MatchState.noConfusion h
  | 0, _, .one r, _, hone, h => match MatchState.one.inj h with | rfl => hone r rfl
  | rem + 1, idx, st, k, hone, h => by
    dsimp only [scanImpls] at h
    have hadd : Nat.succ idx + rem = idx + (rem + 1) := Nat.succ_add idx rem
    cases hm : matchImplHeader (impls.getD idx defaultImpl) eself tr eargs with
    | false =>
      rw [hm] at h
      have res := scanImpls_one_spec impls eself tr eargs rem (Nat.succ idx) st k
        (fun r hr => And.intro (Nat.lt_succ_of_lt (hone r hr).1) (hone r hr).2) h
      exact And.intro (Eq.subst (motive := fun t => k < t) hadd res.1) res.2
    | true =>
      rw [hm] at h
      cases st with
      | many => exact MatchState.noConfusion h
      | one _ => exact MatchState.noConfusion h
      | zero =>
        have res := scanImpls_one_spec impls eself tr eargs rem (Nat.succ idx) (.one idx) k
          (fun _ hr => match MatchState.one.inj hr with | rfl => And.intro (Nat.lt_succ_self idx) hm) h
        exact And.intro (Eq.subst (motive := fun t => k < t) hadd res.1) res.2

/-- Any index returned by `resolveImplIdx` is in bounds and matches the erased header. -/
theorem resolveImplIdx_spec {P : Prog} {t : Ty} {tr : TraitId} {args : List GenericArg} {k : Nat}
    (h : resolveImplIdx P t tr args = some k) :
    k < P.impls.size /\
    matchImplHeader (P.impls.getD k defaultImpl) (eraseTy t) tr (eraseArgs args) = true := by
  dsimp only [resolveImplIdx, resolveImplIdxErased] at h
  cases hs : scanImpls P.impls (eraseTy t) tr (eraseArgs args) P.impls.size 0 .zero with
  | zero => rw [hs] at h; exact nomatch h
  | many => rw [hs] at h; exact nomatch h
  | one r =>
    rw [hs] at h
    have hrk : r = k := Option.some.inj h
    subst hrk
    have res := scanImpls_one_spec P.impls (eraseTy t) tr (eraseArgs args) P.impls.size 0 .zero r
      (fun _ hc => MatchState.noConfusion hc) hs
    exact And.intro (Eq.subst (motive := fun s => r < s) (Nat.zero_add P.impls.size) res.1) res.2

private theorem scanImpls_no_match (impls : Array ImplDef) (eself : ErasedTy)
    (tr : TraitId) (eargs : List ErasedArg) :
    forall (rem idx : Nat) (st : MatchState),
      (forall m, idx <= m -> m < idx + rem ->
        matchImplHeader (impls.getD m defaultImpl) eself tr eargs = false) ->
      scanImpls impls eself tr eargs rem idx st = st
  | 0, _, _, _ => rfl
  | rem + 1, idx, st, hnone => by
    have hcur := hnone idx (Nat.le_refl idx) (Nat.lt_succ_of_le (Nat.le_add_right idx rem))
    dsimp only [scanImpls]
    rw [hcur]
    exact scanImpls_no_match impls eself tr eargs rem (Nat.succ idx) st fun m hlo hhi =>
      hnone m (Nat.le_of_succ_le hlo) (Eq.subst (motive := fun s => m < s) (Nat.succ_add idx rem) hhi)

private theorem scanImpls_hit_unique (impls : Array ImplDef) (eself : ErasedTy)
    (tr : TraitId) (eargs : List ErasedArg) (target : Nat) :
    forall (rem idx : Nat),
      idx <= target -> target < idx + rem ->
      matchImplHeader (impls.getD target defaultImpl) eself tr eargs = true ->
      (forall m, idx <= m -> m < idx + rem -> Not (m = target) ->
        matchImplHeader (impls.getD m defaultImpl) eself tr eargs = false) ->
      scanImpls impls eself tr eargs rem idx .zero = .one target
  | 0, idx, hlo, hhi, _, _ => False.elim (Nat.not_lt_of_ge hlo hhi)
  | rem + 1, idx, hlo, hhi, hhit, hother => by
    have hadd : Nat.succ idx + rem = idx + (rem + 1) := Nat.succ_add idx rem
    dsimp only [scanImpls]
    cases Nat.eq_or_lt_of_le hlo with
    | inl heq =>
      subst heq
      rw [hhit]
      exact scanImpls_no_match impls eself tr eargs rem (Nat.succ idx) (.one idx) fun m h1 h2 =>
        hother m (Nat.le_of_succ_le h1) (Eq.subst (motive := fun s => m < s) hadd h2)
          (fun hm => Nat.not_lt_of_ge h1 (Eq.subst (motive := fun s => s < Nat.succ idx) hm.symm (Nat.lt_succ_self idx)))
    | inr hlt =>
      have hcur := hother idx (Nat.le_refl idx) (Nat.lt_trans hlt hhi) (Nat.ne_of_lt hlt)
      rw [hcur]
      exact scanImpls_hit_unique impls eself tr eargs target rem (Nat.succ idx) hlt
        (Eq.subst (motive := fun s => target < s) hadd.symm hhi) hhit
        fun m h1 h2 hne =>
          hother m (Nat.le_of_succ_le h1) (Eq.subst (motive := fun s => m < s) hadd h2) hne

/-- Under `CoherentErasedProg P`, any matching in-bounds positive impl resolves uniquely. -/
theorem resolveImplIdx_of_coherent {P : Prog} (hcoh : CoherentErasedProg P)
    {i : Nat} (hi : i < P.impls.size) {t : Ty} {tr : TraitId} {args : List GenericArg}
    (hm : matchImplHeader (P.impls.getD i defaultImpl) (eraseTy t) tr (eraseArgs args) = true) :
    resolveImplIdx P t tr args = some i := by
  dsimp only [resolveImplIdx, resolveImplIdxErased]
  have hscan := scanImpls_hit_unique P.impls (eraseTy t) tr (eraseArgs args) i P.impls.size 0
    (Nat.zero_le i) (Eq.subst (motive := fun s => i < s) (Nat.zero_add P.impls.size).symm hi) hm
    fun m _ hmhi hne => by
      have hmlt : m < P.impls.size := Eq.subst (motive := fun s => m < s) (Nat.zero_add P.impls.size) hmhi
      cases hmv : matchImplHeader (P.impls.getD m defaultImpl) (eraseTy t) tr (eraseArgs args) with
      | false => rfl
      | true => exact False.elim (hcoh m i hmlt hi hne tr (eraseTy t) (eraseArgs args) (And.intro hmv hm))
  rw [hscan]

/-- Computable default `TraitSystem P` returning the unique erased-header match. -/
def defaultTraitSystem (P : Prog) : TraitSystem P where
  ImplId := Nat
  resolve := fun _ _ _ selfTy tr args => resolveImplIdx P selfTy tr args
  assocOf := defaultAssocOf P
  erasureCompat := fun _ _ _ _ _ tr args _ _ her h1 h2 =>
    Option.some.inj (Eq.trans h1.symm
      (Eq.trans (resolveImplIdx_erasure P (tr := tr) (a1 := args) (a2 := args) her rfl) h2))
  anchorCoherent := fun _ _ _ _ _ _ _ _ aid gargs _ _ hid =>
    congrArg (fun id => defaultAssocOf P id aid gargs) hid

end MiniRustTy
