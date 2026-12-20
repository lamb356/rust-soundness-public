/-
  MiniRustTy.Rules
  Rank-stratified Wall A typing, entailment, subtyping, normalization,
  impl-anchor, flow-sensitive drop (SlotOk), statement, and program validity.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, complete).
  Mandatory soundness guards:
  (a) SubTy on Ty.proj refl requires HasWf on BOTH operands (V101-BUG-02).
  (b) ValidFn requires HasWf on every f.params type and f.ret (k09d).
  (c) Norm-Impl-WF / Norm-ProjEq-WF require HasWf before normalizing.
  (d) Pred.impossible in Delta never grants ex falso and is never entailed.
  (e) Entails uses NatReach (initial-poset chase / outlivesLt closure),
      outlivesTy via ideal components, OpaqueDef.bounds/outlives, and
      guard-checked forAll / HRTB traitBound instantiation (no Lt.empty).
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.Variance
import MiniRustTy.TraitSystem

namespace MiniRustTy

/- 1. Safe lookup, list, and substitution helpers -/
def arrGet? {a : Type} (arr : Array a) (i : Nat) : Option a := if h : i < arr.size then some (arr[i]'h) else none
def listGetOpt {a : Type} : List a -> Nat -> Option a
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => listGetOpt xs n
def assocLookup {a : Type} : List (Prod Nat a) -> Nat -> Option a
  | [], _ => none | (k, v) :: r, x => if Nat.beq k x then some v else assocLookup r x
def assocSet {a : Type} : List (Prod Nat a) -> Nat -> a -> List (Prod Nat a)
  | [], x, v => [(x, v)] | (k, c) :: r, x, v => if Nat.beq k x then (k, v) :: r else (k, c) :: assocSet r x v
def assocUpdate {a : Type} : List (Prod Nat a) -> Nat -> a -> List (Prod Nat a)
  | [], _, _ => [] | (k, c) :: r, x, v => if Nat.beq k x then (k, v) :: r else (k, c) :: assocUpdate r x v
def listAll {a : Type} (p : a -> Prop) (xs : List a) : Prop := forall x, List.Mem x xs -> p x
def listAll2 {a b : Type} (r : a -> b -> Prop) : List a -> List b -> Prop
  | [], [] => True | x :: xs, y :: ys => r x y /\ listAll2 r xs ys | _, _ => False
def argsLts (args : List GenericArg) : List Lt := (splitArgs args).1
def argsTys (args : List GenericArg) : List Ty := (splitArgs args).2.1
def fvars (ids : List LtId) : List Lt := ids.map Lt.fvar
def ltReplicate : Nat -> Lt -> List Lt
  | 0, _ => [] | n + 1, l => l :: ltReplicate n l
def selectByIdx {a : Type} : List Nat -> List a -> List a
  | [], _ => [] | i :: r, xs => match listGetOpt xs i with | some x => x :: selectByIdx r xs | none => selectByIdx r xs
def instLt (args : List GenericArg) (l : Lt) : Lt := substItemLt (argsLts args) l
def instTy (args : List GenericArg) (t : Ty) : Ty := substItemTy (argsLts args) (argsTys args) t
def instArgs (args xs : List GenericArg) : List GenericArg := substItemArgs (argsLts args) (argsTys args) xs
def instPred (args : List GenericArg) (p : Pred) : Pred := substItemPred (argsLts args) (argsTys args) p
def instPTR (args : List GenericArg) (ptr : PolyTraitRef) : PolyTraitRef := substItemPTR (argsLts args) (argsTys args) ptr

/- Trait/GAT substitutions: Self = tvar arityTy; GAT appends after. -/
def traitSubstTys (s : Ty) (targs : List GenericArg) : List Ty := argsTys targs ++ [s]
def gatSubstLts (targs gargs : List GenericArg) : List Lt := argsLts targs ++ argsLts gargs
def gatSubstTys (s : Ty) (targs gargs : List GenericArg) : List Ty := argsTys targs ++ [s] ++ argsTys gargs
def itemSelfArgs (nLt nTy : Nat) : List GenericArg :=
  ((rangeList 0 nLt).map fun i => GenericArg.lt (.fvar i)) ++
  ((rangeList 0 nTy).map fun i => GenericArg.ty (.tvar i))
def frameDelta (nLt : Nat) (clauses : List Pred) : Delta :=
  clauses ++ ((rangeList 0 nLt).map fun i => Pred.outlivesLt (.fvar i) .fnBody)
def openEnv (G : Ctx) (D : Delta) (b : Binder) : Prod Ctx (Prod Delta (List Lt)) :=
  let op := G.openBinder b.arity; let ls := fvars op.2; (op.1, (D ++ openLtPreds ls b.guards, ls))

/- 2. Lifetime encoding, Pos_top chase closure, and supertrait closure -/
def ltToNat : Lt -> Option Nat
  | .static => some 0 | .fnBody => some 1 | .fvar id => some (id + 2) | .bvar _ => none
def dropChainEdges : List LtId -> List (Prod Nat Nat)
  | a :: b :: rest => (a + 2, b + 2) :: dropChainEdges (b :: rest) | _ => []
mutual
  def decomposeOutlivesTy (l : Lt) : Ty -> List Pred
    | .ref r _ inner => .outlivesLt r l :: decomposeOutlivesTy l inner
    | .rawPtr _ inner => decomposeOutlivesTy l inner
    | .adt _ args => decomposeOutlivesArgs l args
    | .dynTrait _ lObj => [.outlivesLt lObj l]
    | t => [.outlivesTy t l]
  def decomposeOutlivesArgs (l : Lt) : List GenericArg -> List Pred
    | [] => []
    | .lt r :: rest => .outlivesLt r l :: decomposeOutlivesArgs l rest
    | .ty t :: rest => decomposeOutlivesTy l t ++ decomposeOutlivesArgs l rest
    | .const _ :: rest => decomposeOutlivesArgs l rest
end
def outlivesPredEdges : List Pred -> List (Prod Nat Nat)
  | [] => []
  | .outlivesLt a b :: r => match ltToNat a, ltToNat b with | some u, some v => (u, v) :: outlivesPredEdges r | _, _ => outlivesPredEdges r
  | _ :: r => outlivesPredEdges r
def deltaLtEdges : Delta -> List (Prod Nat Nat)
  | [] => []
  | .outlivesLt a b :: r => match ltToNat a, ltToNat b with | some u, some v => (u, v) :: deltaLtEdges r | _, _ => deltaLtEdges r
  | .outlivesTy t l :: r => outlivesPredEdges (decomposeOutlivesTy l t) ++ deltaLtEdges r
  | _ :: r => deltaLtEdges r
def ltEdges (G : Ctx) (D : Delta) : List (Prod Nat Nat) :=
  (G.localLts.map fun l => (1, l + 2)) ++ (G.dropLts.map fun d => (1, d + 2)) ++
  dropChainEdges G.dropLts ++ deltaLtEdges D
def LtWf (G : Ctx) : Lt -> Prop
  | .static | .fnBody => True | .fvar id => List.Mem id G.freeLts | .bvar _ => False
def DropLtWf (G : Ctx) : Lt -> Prop
  | .static => True | .fvar id => List.Mem id G.freeLts | .fnBody | .bvar _ => False
def ArgWf (wfTy : Ty -> Prop) (G : Ctx) : GenericArg -> Prop
  | .lt l => LtWf G l | .ty t => wfTy t | .const _ => True
def argsMatchArity (nLt nTy : Nat) (args : List GenericArg) : Prop := (argsLts args).length = nLt /\ (argsTys args).length = nTy
def argsOk (wfTy : Ty -> Prop) (G : Ctx) (nLt nTy : Nat) (args : List GenericArg) : Prop := argsMatchArity nLt nTy args /\ listAll (ArgWf wfTy G) args
def LtGe (G : Ctx) (D : Delta) (a b : Lt) : Prop :=
  match ltToNat a, ltToNat b with | some u, some v => NatReach (ltEdges G D) u v | _, _ => False
def LtGt (G : Ctx) (D : Delta) (a b : Lt) : Prop :=
  match ltToNat a, ltToNat b with | some u, some v => NatReach (ltEdges G D) u v /\ Not (NatReach (ltEdges G D) v u) | _, _ => False
def ltInIdeal (G : Ctx) (D : Delta) (rs : List Lt) (c : Lt) : Prop := listAll (fun r => LtGe G D r c) rs
def traitSuperEdgesAux (ts : Array TraitDef) (i : Nat) : Nat -> List (Prod Nat Nat)
  | 0 => []
  | rem + 1 =>
    let cur := match arrGet? ts i with
      | none => [] | some td => td.supers.map fun s => (i + 1, s.traitId + 1)
    cur ++ traitSuperEdgesAux ts (i + 1) rem

/-- All supertrait edges `(sub + 1, sup + 1)` across `P.traits`. -/
def traitSuperEdges (P : Prog) : List (Prod Nat Nat) :=
  traitSuperEdgesAux P.traits 0 P.traits.size

/-- Reflexive-transitive supertrait relation (shifted by +1 so 0 = top never triggers). -/
def isSupertrait (P : Prog) (sub sup : TraitId) : Prop :=
  NatReach (traitSuperEdgesAux P.traits 0 P.traits.size) (sub + 1) (sup + 1)
def clauseProjEqs (selfIdx : Nat) (ta : List GenericArg) (cs : List Pred) : List AssocBinding :=
  cs.foldr (fun q acc => match q with
    | .projEq (.tvar k) qtr _ aid [] rhs =>
      if Nat.beq k selfIdx then .mk qtr aid (substItemTy (argsLts ta) (argsTys ta) rhs) :: acc else acc
    | .traitBound (.tvar k) (.mk (.mk 0 []) _ _ sab) =>
      if Nat.beq k selfIdx then substItemABinds (argsLts ta) (argsTys ta) sab ++ acc else acc
    | _ => acc) []
def superAssocEqs (P : Prog) : Nat -> TraitId -> List GenericArg -> List AssocBinding
  | 0, _, _ => []
  | fuel + 1, trId, targs =>
    match arrGet? P.traits trId with
    | none => []
    | some td =>
      clauseProjEqs td.arityTy targs td.clauses ++
      td.supers.foldr (fun sup acc => match sup with
        | .mk (.mk 0 []) sid sargs sab =>
          substItemABinds (argsLts targs) (argsTys targs) sab ++
          superAssocEqs P fuel sid (instArgs targs sargs) ++ acc
        | _ => acc) []
def assocItemBoundPreds (P : Prog) (s : Ty) (tr : TraitId) (targs : List GenericArg) : List Pred :=
  match arrGet? P.traits tr with
  | none => []
  | some td =>
    td.assocs.foldr (fun ad acc =>
      if Nat.beq ad.arityLt 0 && Nat.beq ad.arityTy 0 then
        substItemPreds (argsLts targs) (traitSubstTys s targs) ad.itemBounds ++ acc
      else acc) []
mutual
  def extractRefWfTy : Ty -> List Pred
    | .ref l _ inner => .outlivesTy inner l :: extractRefWfTy inner
    | .rawPtr _ inner => extractRefWfTy inner
    | .adt _ args => extractRefWfArgs args
    | _ => []
  def extractRefWfArgs : List GenericArg -> List Pred
    | [] => []
    | .ty t :: rest => extractRefWfTy t ++ extractRefWfArgs rest
    | _ :: rest => extractRefWfArgs rest
end
def extractRefWfTys (tys : List Ty) : List Pred :=
  tys.foldr (fun t acc => extractRefWfTy t ++ acc) []
def extractRefWfPred : Pred -> List Pred
  | .traitBound s ptr =>
    if Nat.beq ptr.binder.arity 0 then
      extractRefWfTys (s :: argsTys ptr.args ++ ptr.assocBindings.map AssocBinding.ty)
    else []
  | .outlivesTy t _ => extractRefWfTy t
  | .projEq s _ ta _ ga rhs => extractRefWfTys (s :: rhs :: argsTys ta ++ argsTys ga)
  | .wf t => extractRefWfTy t
  | .sized t => extractRefWfTy t
  | .outlivesLt _ _ | .forAll _ _ | .impossible => []
mutual
  def impliedFnBoundsTy (P : Prog) (fuel : Nat) : Ty -> List Pred
    | .ref l _ inner => .outlivesTy inner l :: impliedFnBoundsTy P fuel inner
    | .rawPtr _ inner => impliedFnBoundsTy P fuel inner
    | .adt id args =>
      impliedFnBoundsArgs P fuel args ++
      match fuel with
      | 0 => []
      | f + 1 => match arrGet? P.adts id with
        | none => []
        | some a => a.fields.foldr (fun ft acc => impliedFnBoundsTy P f (instTy args ft) ++ acc) []
    | _ => []
  def impliedFnBoundsArgs (P : Prog) (fuel : Nat) : List GenericArg -> List Pred
    | [] => []
    | .ty t :: rest => impliedFnBoundsTy P fuel t ++ impliedFnBoundsArgs P fuel rest
    | _ :: rest => impliedFnBoundsArgs P fuel rest
end
def impliedFnBounds (P : Prog) (tys : List Ty) : List Pred :=
  tys.foldr (fun t acc => impliedFnBoundsTy P (P.adts.size + 1) t ++ acc) []
def findImplAssoc (aid : AssocId) : List ImplAssocBind -> Option ImplAssocBind
  | [] => none | ab :: rest => if Nat.beq ab.assoc aid then some ab else findImplAssoc aid rest
def hasMatchingAssoc (eqTy : Ty -> Ty -> Prop) (pool : List AssocBinding)
    (qtr : TraitId) (aid : AssocId) (u2 : Ty) : Prop :=
  exists u1, List.Mem (.mk qtr aid u1) pool /\ eqTy u1 u2

/- 3. Rank-stratified Rules bundle (zero strict-positivity issues) -/

structure Rules where
  hasWf   : Ctx -> Delta -> Ty -> Prop
  entails : Ctx -> Delta -> Bias -> Pred -> Prop
  subTy   : Ctx -> Delta -> Polarity -> Ty -> Ty -> Prop
  norm    : Ctx -> Delta -> Ty -> Ty -> Prop
def Rules.empty : Rules :=
  { hasWf := fun _ _ _ => False, entails := fun _ _ _ _ => False,
    subTy := fun _ _ _ _ _ => False, norm := fun _ _ _ _ => False }
def eqTyOf (prev : Rules) (G : Ctx) (D : Delta) (p : Polarity) (u v : Ty) : Prop :=
  prev.subTy G D p u v /\ prev.subTy G D p.flip v u
def subLtByVar (G : Ctx) (D : Delta) (v : Variance) (a b : Lt) : Prop :=
  match v with
  | .bivar => True | .cov => LtGe G D a b | .contra => LtGe G D b a
  | .inv => LtGe G D a b /\ LtGe G D b a
def subTyByVar (prev : Rules) (G : Ctx) (D : Delta) (p : Polarity)
    (v : Variance) (a b : Ty) : Prop :=
  match v with
  | .bivar => True | .cov => prev.subTy G D p a b | .contra => prev.subTy G D p.flip b a
  | .inv => eqTyOf prev G D p a b
def subAdtArgs (prev : Rules) (G : Ctx) (D : Delta) (p : Polarity)
    (vtbl : AdtVarTable) (aid li ti : Nat) : List GenericArg -> List GenericArg -> Prop
  | [], [] => True
  | .lt a :: r1, .lt b :: r2 =>
    subLtByVar G D (adtLtVariance vtbl aid li) a b /\ subAdtArgs prev G D p vtbl aid (li + 1) ti r1 r2
  | .ty a :: r1, .ty b :: r2 =>
    subTyByVar prev G D p (adtTyVariance vtbl aid ti) a b /\ subAdtArgs prev G D p vtbl aid li (ti + 1) r1 r2
  | .const a :: r1, .const b :: r2 => a = b /\ subAdtArgs prev G D p vtbl aid li ti r1 r2
  | _, _ => False
def subArgsInv (prev : Rules) (G : Ctx) (D : Delta) (p : Polarity) :
    List GenericArg -> List GenericArg -> Prop
  | [], [] => True
  | .lt a :: r1, .lt b :: r2 => subLtByVar G D .inv a b /\ subArgsInv prev G D p r1 r2
  | .ty a :: r1, .ty b :: r2 => eqTyOf prev G D p a b /\ subArgsInv prev G D p r1 r2
  | .const a :: r1, .const b :: r2 => a = b /\ subArgsInv prev G D p r1 r2
  | _, _ => False
def collectSuperTraits (P : Prog) : Nat -> TraitId -> List GenericArg -> List (Prod TraitId (List GenericArg))
  | 0, trId, ta => [(trId, ta)]
  | fuel + 1, trId, ta =>
    (trId, ta) :: match arrGet? P.traits trId with
      | none => []
      | some td => td.supers.foldr (fun sup acc => match sup with
        | .mk (.mk 0 []) sid sargs _ => collectSuperTraits P fuel sid (instArgs ta sargs) ++ acc
        | _ => acc) []
def dynAssocItemBoundsOk (P : Prog) (prev : Rules) (G : Ctx) (D : Delta)
    (selfDyn : Ty) (qtr : TraitId) (qta : List GenericArg) (aid : AssocId) (rhs : Ty) : Prop :=
  match arrGet? P.traits qtr with
  | none => True
  | some qtd => match listGetOpt qtd.assocs aid with
    | none => True
    | some ad =>
      if Nat.beq ad.arityLt 0 && Nat.beq ad.arityTy 0 then
        listAll (fun ib => prev.entails G D .soundness
          (replaceProjPred selfDyn qtr qta aid rhs (substItemPred (argsLts qta) (traitSubstTys selfDyn qta) ib))) ad.itemBounds
      else True
def dynClauseOk (P : Prog) (prev : Rules) (G : Ctx) (D : Delta)
    (selfDyn : Ty) (selfIdx : Nat) (supArgs : List GenericArg) (c : Pred) : Prop :=
  match c with
  | .projEq (.tvar k) qtr qta aid [] rhs =>
    if Nat.beq k selfIdx then
      let rhsI := substItemTy (argsLts supArgs) (traitSubstTys selfDyn supArgs) rhs
      let qtaI := substItemArgs (argsLts supArgs) (traitSubstTys selfDyn supArgs) qta
      prev.hasWf G D rhsI /\ dynAssocItemBoundsOk P prev G D selfDyn qtr qtaI aid rhsI
    else
      let cInst := substItemPred (argsLts supArgs) (traitSubstTys selfDyn supArgs) c
      prev.entails G (D ++ extractRefWfPred cInst) .soundness cInst
  | _ =>
    let cInst := substItemPred (argsLts supArgs) (traitSubstTys selfDyn supArgs) c
    match cInst with
    | .forAll cbd cbody =>
      let oe2 := openEnv G D cbd
      let cbody' := openLtPred oe2.2.2 cbody
      prev.entails oe2.1 (oe2.2.1 ++ extractRefWfPred cbody') .soundness cbody'
    | _ => prev.entails G (D ++ extractRefWfPred cInst) .soundness cInst
def findSuperArgs (qtr : TraitId) : List (Prod TraitId (List GenericArg)) -> List GenericArg
  | [] => []
  | (sid, sargs) :: r => if Nat.beq sid qtr then sargs else findSuperArgs qtr r
def dynVtableOk (P : Prog) (prev : Rules) (G : Ctx) (D : Delta)
    (bd : Binder) (trId : TraitId) (targs : List GenericArg) (abinds : List AssocBinding) (l : Lt) : Prop :=
  let oe := openEnv G D bd
  let ta' := openLtArgs oe.2.2 targs
  let ab' := openLtABinds oe.2.2 abinds
  let selfDyn := Ty.dynTrait (.mk .empty trId ta' ab') l
  let sups := collectSuperTraits P P.traits.size trId ta'
  listAll (fun p => match arrGet? P.traits p.1 with
    | none => True
    | some td => listAll (dynClauseOk P prev oe.1 oe.2.1 selfDyn td.arityTy p.2) td.clauses) sups /\
  listAll (fun ab => match ab with
    | .mk qtr aid u => dynAssocItemBoundsOk P prev oe.1 oe.2.1 selfDyn qtr (findSuperArgs qtr sups) aid u) ab'
def hasWfStep (P : Prog) (prev : Rules) (G : Ctx) (D : Delta) : Ty -> Prop
  | .prim _ => True
  | .ref l _ inner => LtWf G l /\ prev.hasWf G D inner /\ prev.entails G D .soundness (.outlivesTy inner l)
  | .rawPtr _ inner => prev.hasWf G D inner
  | .adt id args =>
    exists a, arrGet? P.adts id = some a /\ argsOk (prev.hasWf G D) G a.arityLt a.arityTy args /\
      listAll (fun c => prev.entails G D .soundness (instPred args c)) a.clauses /\
      listAll (fun f => prev.hasWf G D (instTy args f)) a.fields
  | .tvar id => List.Mem id G.freeTys
  | .proj s trId targs aid gargs =>
    exists tr ad, arrGet? P.traits trId = some tr /\ listGetOpt tr.assocs aid = some ad /\
      argsOk (prev.hasWf G D) G tr.arityLt tr.arityTy targs /\
      argsOk (prev.hasWf G D) G ad.arityLt ad.arityTy gargs /\
      prev.hasWf G D s /\ prev.entails G D .soundness (.traitBound s (.mk .empty trId targs [])) /\
      listAll (fun c => prev.entails G D .soundness
        (substItemPred (gatSubstLts targs gargs) (gatSubstTys s targs gargs) c))
        (tr.clauses ++ ad.gatClauses)
  | .dynTrait (.mk bd trId targs abinds) l =>
    (LtWf G l /\ dynVtableOk P prev G D bd trId targs abinds l) /\
    exists tr, arrGet? P.traits trId = some tr /\ argsMatchArity tr.arityLt tr.arityTy targs /\
      let oe := openEnv G D bd
      listAll (ArgWf (prev.hasWf oe.1 oe.2.1) oe.1) (openLtArgs oe.2.2 targs) /\
      listAll (fun ab => match ab with
        | .mk qtr _ u => isSupertrait P trId qtr /\ prev.hasWf oe.1 oe.2.1 (openLtTy oe.2.2 u) /\
          prev.entails oe.1 oe.2.1 .soundness (.outlivesTy (openLtTy (ltReplicate bd.arity .static) u) l))
        abinds
  | .fnPtr bd params ret =>
    let oe := openEnv G D bd
    listAll (prev.hasWf oe.1 oe.2.1) (openLtTys oe.2.2 params) /\ prev.hasWf oe.1 oe.2.1 (openLtTy oe.2.2 ret)
  | .opaqueRef oid args =>
    exists o, arrGet? P.opaques oid = some o /\ argsOk (prev.hasWf G D) G o.arityLt o.arityTy args /\
      listAll (fun pt => prev.entails G D .soundness (.traitBound (.opaqueRef oid args) (instPTR args pt))) o.bounds /\
      listAll (fun lo => prev.entails G D .soundness (.outlivesTy (.opaqueRef oid args) (instLt args lo))) o.outlives
  | .closureRef cid args =>
    exists k, arrGet? P.closures cid = some k /\ argsOk (prev.hasWf G D) G k.arityLt k.arityTy args /\
      listAll (fun u => prev.hasWf G D (instTy args u)) (k.captures ++ k.sigParams ++ [k.sigRet])
def outlivesTyStep (P : Prog) (prev : Rules) (G : Ctx) (D : Delta) (b : Bias)
    (t : Ty) (l : Lt) : Prop :=
  (exists l0, List.Mem (.outlivesTy t l0) D /\ LtGe G D l0 l) \/
  (exists t0 l0, List.Mem (.outlivesTy t0 l0) D /\
    List.Mem (.outlivesTy t l0) (decomposeOutlivesTy l0 t0) /\ LtGe G D l0 l) \/
  match t with
  | .prim _ => LtGe G D l l
  | .ref r _ inner => LtGe G D r l /\ prev.entails G D b (.outlivesTy inner l)
  | .rawPtr _ inner => prev.entails G D b (.outlivesTy inner l)
  | .adt _ args =>
    ltInIdeal G D (argsLts args) l /\ listAll (fun u => prev.entails G D b (.outlivesTy u l)) (argsTys args)
  | .tvar k => List.Mem k G.frameTys /\ LtGe G D .fnBody l
  | .proj s _ targs _ gargs =>
    (prev.entails G D b (.outlivesTy s l) /\ ltInIdeal G D (argsLts targs ++ argsLts gargs) l /\
      listAll (fun u => prev.entails G D b (.outlivesTy u l)) (argsTys targs ++ argsTys gargs)) \/
    (exists u, prev.norm G D t u /\ prev.entails G D b (.outlivesTy u l))
  | .dynTrait _ lObj => LtGe G D lObj l
  | .fnPtr (.mk k _) params ret =>
    listAll (fun u => prev.entails G D b (.outlivesTy (openLtTy (ltReplicate k .static) u) l)) (ret :: params)
  | .opaqueRef oid args =>
    exists o, arrGet? P.opaques oid = some o /\
      ((ltInIdeal G D (selectByIdx o.useLt (argsLts args)) l /\
        listAll (fun u => prev.entails G D b (.outlivesTy u l)) (selectByIdx o.useTy (argsTys args))) \/
       (exists lo, List.Mem lo o.outlives /\ LtGe G D (instLt args lo) l))
  | .closureRef cid args =>
    exists k, arrGet? P.closures cid = some k /\
      listAll (fun u => prev.entails G D b (.outlivesTy (instTy args u) l)) (k.captures ++ k.sigParams ++ [k.sigRet])
def implMatches (prev : Rules) (G : Ctx) (D : Delta) (b : Bias)
    (s : Ty) (tr : TraitId) (targs : List GenericArg)
    (im : ImplDef) (imLts : List Lt) (imTys : List Ty) : Prop :=
  im.isNeg = false /\ im.traitId = tr /\
  imLts.length = im.arityLt /\ imTys.length = im.arityTy /\
  listAll (LtWf G) imLts /\
  substItemTy imLts imTys im.selfTy = s /\
  substItemArgs imLts imTys im.targs = targs /\
  listAll (fun c => prev.entails G D b (substItemPred imLts imTys c)) im.clauses
def entailsCore (P : Prog) (ts : TraitSystem P) (prev : Rules)
    (G : Ctx) (D : Delta) (b : Bias) : Pred -> Prop
  | .outlivesLt a c => LtGe G D a c
  | .outlivesTy t l => outlivesTyStep P prev G D b t l
  | .traitBound s (.mk (.mk 0 []) tr targs abinds) =>
    (exists ab0, List.Mem (.traitBound s (.mk .empty tr targs ab0)) D /\
      listAll (fun ab => match ab with
        | .mk qtr aid u2 => hasMatchingAssoc (fun x y => x = y) ab0 qtr aid u2) abinds) \/
    (exists (id : ts.ImplId), exists imIdx im imLts imTys,
      ts.resolve G D b s tr targs = some id /\
      arrGet? P.impls imIdx = some im /\
      implMatches prev G D b s tr targs im imLts imTys /\
      listAll (fun ab => match ab with
        | .mk _ aid u2 => exists iab u0, findImplAssoc aid im.abinds = some iab /\
          substItemTy imLts imTys iab.rhs = u2 /\ ts.assocOf id aid [] = some u0) abinds) \/
    (match s with
     | .opaqueRef oid oargs =>
       exists o pt, arrGet? P.opaques oid = some o /\ List.Mem pt o.bounds /\
         prev.entails G (.traitBound s (instPTR oargs pt) :: D) b (.traitBound s (.mk .empty tr targs abinds))
     | _ => False) \/
    (match s with
     | .dynTrait (.mk (.mk 0 []) tr1 ta1 ab1) _ =>
       tr1 = tr /\ ta1 = targs /\
       listAll (fun ab => match ab with
         | .mk qtr aid u2 => hasMatchingAssoc (fun x y => x = y)
             (ab1 ++ superAssocEqs P P.traits.size tr1 ta1) qtr aid u2) abinds
     | _ => False) \/
    (exists str sargs sab td sup,
      List.Mem (.traitBound s (.mk .empty str sargs sab)) D /\
      arrGet? P.traits str = some td /\ List.Mem sup td.supers /\
      prev.entails G (.traitBound s (substItemPTR (argsLts sargs) (traitSubstTys s sargs) sup) :: D) b
        (.traitBound s (.mk .empty tr targs abinds)))
  | .traitBound s (.mk bd tr targs abinds) =>
    let oe := openEnv G D bd
    prev.entails oe.1 oe.2.1 b (.traitBound s (.mk .empty tr (openLtArgs oe.2.2 targs) (openLtABinds oe.2.2 abinds)))
  | .projEq s tr targs aid gargs rhs =>
    List.Mem (.projEq s tr targs aid gargs rhs) D \/
    (gargs = [] /\ exists ab0, List.Mem (.traitBound s (.mk .empty tr targs ab0)) D /\ List.Mem (.mk tr aid rhs) ab0) \/
    prev.norm G D (.proj s tr targs aid gargs) rhs
  | .wf t => prev.hasWf G D t
  | .sized t =>
    List.Mem (.sized t) D \/
    match t with
    | .prim .i32 | .prim .bool | .prim .unit | .ref _ _ _ | .rawPtr _ _ | .fnPtr _ _ _ => True
    | .adt id args =>
      exists a, arrGet? P.adts id = some a /\ listAll (fun f => prev.entails G D b (.sized (instTy args f))) a.fields
    | .closureRef cid args =>
      exists k, arrGet? P.closures cid = some k /\ listAll (fun u => prev.entails G D b (.sized (instTy args u))) k.captures
    | _ => False
  | .forAll bd body =>
    let oe := openEnv G D bd
    prev.entails oe.1 oe.2.1 b (openLtPred oe.2.2 body)
  | .impossible => False
def instGuardOk (prev : Rules) (G : Ctx) (D : Delta) (b : Bias)
    (bd : Binder) (theta : List Lt) : Prop :=
  theta.length = bd.arity /\ listAll (LtWf G) theta /\
  listAll (fun g => prev.entails G D b (openLtPred theta g)) bd.guards
def entailsStep (P : Prog) (ts : TraitSystem P) (prev : Rules)
    (G : Ctx) (D : Delta) (b : Bias) (q : Pred) : Prop :=
  match q with
  | .impossible => False
  | _ =>
    entailsCore P ts prev G D b q \/
    (exists bd body theta, List.Mem (.forAll bd body) D /\
      instGuardOk prev G D b bd theta /\
      listAll (fun g => prev.entails G D b g) (extractRefWfPred (openLtPred theta body)) /\
      prev.entails G (openLtPred theta body :: D) b q) \/
    (exists s bd tr targs abinds theta,
      List.Mem (.traitBound s (.mk bd tr targs abinds)) D /\ (0 < bd.arity \/ Not (bd.guards = [])) /\
      instGuardOk prev G D b bd theta /\
      let inst := Pred.traitBound s (.mk .empty tr (openLtArgs theta targs) (openLtABinds theta abinds))
      listAll (fun g => prev.entails G D b g) (extractRefWfPred inst) /\
      prev.entails G (inst :: D) b q) \/
    (exists s str sargs sab td sup,
      List.Mem (.traitBound s (.mk .empty str sargs sab)) D /\
      arrGet? P.traits str = some td /\ List.Mem sup td.supers /\
      prev.entails G (.traitBound s (substItemPTR (argsLts sargs) (traitSubstTys s sargs) sup) :: D) b q) \/
    (exists s str sargs sab ib,
      List.Mem (.traitBound s (.mk .empty str sargs sab)) D /\
      List.Mem ib (assocItemBoundPreds P s str sargs) /\
      prev.entails G (ib :: D) b q)
def normStep (P : Prog) (ts : TraitSystem P) (prev : Rules)
    (G : Ctx) (D : Delta) (t1 t2 : Ty) : Prop :=
  (exists u, prev.norm G D t1 u /\ prev.norm G D u t2) \/
  match t1 with
  | .proj s tr targs aid gargs =>
    (exists s', prev.norm G D s s' /\ Not (s = s') /\ prev.norm G D (.proj s' tr targs aid gargs) t2) \/
    (prev.hasWf G D t1 /\ exists (id : ts.ImplId), exists imIdx im imLts imTys iab u0,
      ts.resolve G D .soundness s tr targs = some id /\ ts.assocOf id aid gargs = some u0 /\
      arrGet? P.impls imIdx = some im /\
      implMatches prev G D .soundness s tr targs im imLts imTys /\
      findImplAssoc aid im.abinds = some iab /\
      substItemTy (imLts ++ argsLts gargs) (imTys ++ argsTys gargs) iab.rhs = t2) \/
    (prev.hasWf G D t1 /\ gargs = [] /\
      match s with
      | .dynTrait (.mk (.mk 0 []) tr1 ta1 ab1) _ =>
        tr1 = tr /\ ta1 = targs /\ List.Mem (.mk tr aid t2) (ab1 ++ superAssocEqs P P.traits.size tr1 ta1)
      | _ => False) \/
    (prev.hasWf G D t1 /\ prev.entails G D .soundness (.projEq s tr targs aid gargs t2))
  | _ => False
def subTyStep (P : Prog) (vtbl : AdtVarTable) (rawConstCov : Bool) (prev : Rules)
    (G : Ctx) (D : Delta) (p : Polarity) (t1 t2 : Ty) : Prop :=
  match t1, t2 with
  | .prim a, .prim b => a = b
  | .tvar a, .tvar b => a = b
  | .ref l1 m1 u1, .ref l2 m2 u2 =>
    m1 = m2 /\ LtGe G D l1 l2 /\
    match m1 with | .imm => prev.subTy G D p u1 u2 | .mut => eqTyOf prev G D p u1 u2
  | .rawPtr m1 u1, .rawPtr m2 u2 =>
    m1 = m2 /\
    match m1 with
    | .imm => if rawConstCov then prev.subTy G D p u1 u2 else eqTyOf prev G D p u1 u2
    | .mut => eqTyOf prev G D p u1 u2
  | .adt i1 a1, .adt i2 a2 => i1 = i2 /\ subAdtArgs prev G D p vtbl i1 0 0 a1 a2
  | .proj _ _ _ _ _, .proj _ _ _ _ _ =>
    (t1 = t2 /\ prev.hasWf G D t1 /\ prev.hasWf G D t2) \/
    (exists u1, prev.norm G D t1 u1 /\ prev.subTy G D p u1 t2) \/
    (exists u2, prev.norm G D t2 u2 /\ prev.subTy G D p t1 u2)
  | .proj _ _ _ _ _, _ => exists u1, prev.norm G D t1 u1 /\ prev.subTy G D p u1 t2
  | _, .proj _ _ _ _ _ => exists u2, prev.norm G D t2 u2 /\ prev.subTy G D p t1 u2
  | .dynTrait (.mk b1 tr1 a1 ab1) l1, .dynTrait (.mk b2 tr2 a2 ab2) l2 =>
    LtGe G D l1 l2 /\ prev.hasWf G D t1 /\ prev.hasWf G D t2 /\ isSupertrait P tr1 tr2 /\
    let oe := openEnv G D b2
    exists theta, instGuardOk prev oe.1 oe.2.1 .soundness b1 theta /\
      (tr1 = tr2 -> subArgsInv prev oe.1 oe.2.1 p (openLtArgs theta a1) (openLtArgs oe.2.2 a2)) /\
      let pool := openLtABinds theta ab1 ++ superAssocEqs P P.traits.size tr1 (openLtArgs theta a1)
      listAll (fun ab => match ab with
        | .mk qtr aid u2 => hasMatchingAssoc (eqTyOf prev oe.1 oe.2.1 p) pool qtr aid u2)
        (openLtABinds oe.2.2 ab2)
  | .fnPtr b1 ps1 r1, .fnPtr b2 ps2 r2 =>
    let oe := openEnv G D b2
    exists theta, instGuardOk prev oe.1 oe.2.1 .soundness b1 theta /\
      listAll2 (fun p2 p1 => prev.subTy oe.1 oe.2.1 p.flip p2 p1) (openLtTys oe.2.2 ps2) (openLtTys theta ps1) /\
      prev.subTy oe.1 oe.2.1 p (openLtTy theta r1) (openLtTy oe.2.2 r2)
  | .opaqueRef i1 a1, .opaqueRef i2 a2 => i1 = i2 /\ prev.hasWf G D t1 /\ prev.hasWf G D t2 /\ subArgsInv prev G D p a1 a2
  | .closureRef i1 a1, .closureRef i2 a2 => i1 = i2 /\ subArgsInv prev G D p a1 a2
  | _, _ => False
def rulesLoop (P : Prog) (ts : TraitSystem P) (vtbl : AdtVarTable) (rawConstCov : Bool) : Nat -> Rules
  | 0 => Rules.empty
  | r + 1 =>
    let prev := rulesLoop P ts vtbl rawConstCov r
    { hasWf := hasWfStep P prev, entails := entailsStep P ts prev,
      subTy := subTyStep P vtbl rawConstCov prev, norm := normStep P ts prev }
def rulesAt (P : Prog) (ts : TraitSystem P) (rawConstCov : Bool := true) (r : Nat) : Rules :=
  rulesLoop P ts (computeAdtVariances P rawConstCov) rawConstCov r
def HasWf (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) (t : Ty) : Prop :=
  (rulesAt P ts true r).hasWf G D t
def Entails (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) (b : Bias) (q : Pred) : Prop :=
  (rulesAt P ts true r).entails G D b q
def SubTy (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) (p : Polarity) (t1 t2 : Ty) : Prop :=
  (rulesAt P ts true r).subTy G D p t1 t2
def Norm (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) (t1 t2 : Ty) : Prop :=
  (rulesAt P ts true r).norm G D t1 t2

/- 4. ImplAnchor, SlotOk, CheckStmt, CheckStmts -/

structure ImplAnchor (P : Prog) (ts : TraitSystem P) (G : Ctx) (D : Delta) (t1 t2 : Ty) : Prop where
  erased_eq : eraseTy t1 = eraseTy t2
  fiber_eq  : forall (tr : TraitId) (args : List GenericArg) (id1 id2 : ts.ImplId),
    ts.resolve G D .soundness t1 tr args = some id1 ->
    ts.resolve G D .soundness t2 tr args = some id2 -> id1 = id2
  assoc_eq  : forall (tr : TraitId) (args : List GenericArg) (id1 id2 : ts.ImplId)
    (aid : AssocId) (gargs : List GenericArg),
    ts.resolve G D .soundness t1 tr args = some id1 ->
    ts.resolve G D .soundness t2 tr args = some id2 ->
    ts.assocOf id1 aid gargs = ts.assocOf id2 aid gargs
def plainSlots (args : List GenericArg) (idx : Nat) : List Ty -> List (Prod FieldId LocalState)
  | [] => [] | t :: ts => (idx, .plain (instTy args t)) :: plainSlots args (idx + 1) ts
def TyGt (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) (t : Ty) (dropLoc : Lt) : Prop :=
  exists l, Entails P ts r G D .soundness (.outlivesTy t l) /\ LtGt G D l dropLoc
def dropClausesOk (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta)
    (a : AdtDef) (gArgs : List GenericArg) : Prop :=
  match a.dropOpt with
  | none => True
  | some di =>
    let gl := argsLts gArgs; let gt := argsTys gArgs
    exists diLts diTys, diLts.length = di.arityLt /\ diTys.length = di.arityTy /\
      (di.selfArgs = [] -> diLts = gl /\ diTys = gt) /\
      (Not (di.selfArgs = []) -> substItemArgs diLts diTys di.selfArgs = gArgs) /\
      listAll (fun c => Entails P ts r G D .soundness (substItemPred diLts diTys c)) (di.clauses ++ di.reqWf)
def dropImplOk (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta)
    (dropLoc : Lt) (a : AdtDef) (gDrop : List GenericArg) : Prop :=
  match a.dropOpt with
  | none => True
  | some di =>
    let gl := argsLts gDrop; let gt := argsTys gDrop
    (exists diLts diTys, diLts.length = di.arityLt /\ diTys.length = di.arityTy /\
      (di.selfArgs = [] -> diLts = gl /\ diTys = gt) /\
      (Not (di.selfArgs = []) -> substItemArgs diLts diTys di.selfArgs = gDrop) /\
      listAll (fun c => Entails P ts r G D .soundness (substItemPred diLts diTys c)) (di.clauses ++ di.reqWf)) /\
    (forall i rLt, listGetOpt gl i = some rLt -> Not (List.Mem i di.mayDangleLt) -> LtGt G D rLt dropLoc) /\
    (forall i uTy, listGetOpt gt i = some uTy -> Not (List.Mem i di.mayDangleTy) ->
      HasWf P ts r G D uTy /\ TyGt P ts r G D uTy dropLoc)

/- Recursive flow-sensitive slot and strict drop-point liveness (`>` not `>=`). -/
mutual
  def SlotOk (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) (dropLoc : Lt) : LocalState -> Prop
    | .plain ty => HasWf P ts r G D ty /\
      match ty with
      | .adt id args => exists a, arrGet? P.adts id = some a /\ dropImplOk P ts r G D dropLoc a args
      | _ => True
    | .adtState id _ slots =>
      exists a gDrop, arrGet? P.adts id = some a /\ argsMatchArity a.arityLt a.arityTy gDrop /\
        listAll (DropLtWf G) (argsLts gDrop) /\
        (forall fi fty, listGetOpt a.fields fi = some fty ->
          exists st, assocLookup slots fi = some st /\ SubTy P ts r G D .pos st.outerTy (instTy gDrop fty)) /\
        SlotsOk P ts r G D dropLoc slots /\
        listAll (fun c => Entails P ts r G D .soundness (instPred gDrop c)) a.clauses /\
        dropImplOk P ts r G D dropLoc a gDrop
  def SlotsOk (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta)
      (dropLoc : Lt) : List (Prod FieldId LocalState) -> Prop
    | [] => True | (_, st) :: rest => SlotOk P ts r G D dropLoc st /\ SlotsOk P ts r G D dropLoc rest
end
def pushDropCtx (G : Ctx) : Prod Ctx Lt :=
  let d := G.nextFresh
  ({ G with freeLts := G.freeLts ++ [d], dropLts := G.dropLts ++ [d], nextFresh := d + 1 }, .fvar d)
def fieldStateOf (P : Prog) (st : LocalState) (fi : FieldId) (resSt : LocalState) : Prop :=
  match st with
  | .adtState id args slots =>
    match assocLookup slots fi with
    | some fst => resSt = fst
    | none => exists a raw, arrGet? P.adts id = some a /\ listGetOpt a.fields fi = some raw /\ resSt = .plain (instTy args raw)
  | .plain (.adt id args) =>
    exists a raw, arrGet? P.adts id = some a /\ listGetOpt a.fields fi = some raw /\ resSt = .plain (instTy args raw)
  | _ => False
def fieldTypeOf (P : Prog) (st : LocalState) (fi : FieldId) (fty : Ty) : Prop :=
  exists resSt, fieldStateOf P st fi resSt /\ resSt.outerTy = fty
def normStar (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) (t u : Ty) : Prop :=
  t = u \/ Norm P ts r G D t u
def subAnchored (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) (t1 t2 : Ty) : Prop :=
  SubTy P ts r G D .pos t1 t2 /\ (eraseTy t1 = eraseTy t2 -> ImplAnchor P ts G D t1 t2)
mutual
  /-- Every narrowed `.adtState` slot recursively fits its declared outer field type. -/
  def slotsFitOuter (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) : LocalState -> Prop
    | .plain _ => True
    | .adtState aid args slots =>
      exists a, arrGet? P.adts aid = some a /\
        (forall fi fty fst, listGetOpt a.fields fi = some fty -> assocLookup slots fi = some fst ->
          SubTy P ts r G D .pos fst.outerTy (instTy args fty)) /\
        slotsListFitOuter P ts r G D slots
  def slotsListFitOuter (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) :
      List (Prod FieldId LocalState) -> Prop
    | [] => True
    | (_, fst) :: rest => slotsFitOuter P ts r G D fst /\ slotsListFitOuter P ts r G D rest
end

inductive CheckStmt (P : Prog) (ts : TraitSystem P) (r : Nat)
    (G : Ctx) (D : Delta) (retTy : Ty) : LocalEnv -> Stmt -> LocalEnv -> Prop where
  | letVar {L dst ty srcOpt} : HasWf P ts r G D ty ->
      (match srcOpt with
       | none => True
       | some src => exists st, L.lookup src = some st /\ slotsFitOuter P ts r G D st /\
           SubTy P ts r G D .pos st.outerTy ty) ->
      CheckStmt P ts r G D retTy L (.letVar dst ty srcOpt) (L.insert dst (.plain ty))
  | borrow {L dst m src loc st} : List.Mem loc G.localLts -> L.lookup src = some st ->
      HasWf P ts r G D (.ref (.fvar loc) m st.outerTy) ->
      CheckStmt P ts r G D retTy L (.borrow dst m src loc) (L.insert dst (.plain (.ref (.fvar loc) m st.outerTy)))
  | construct {L dst aid args fields a slots} : arrGet? P.adts aid = some a ->
      argsMatchArity a.arityLt a.arityTy args -> HasWf P ts r G D (.adt aid args) ->
      (forall fi fst, assocLookup slots fi = some fst -> exists fty, listGetOpt a.fields fi = some fty) ->
      (forall fi fty, listGetOpt a.fields fi = some fty ->
        exists loc st, assocLookup fields fi = some loc /\ L.lookup loc = some st /\
          SubTy P ts r G D .pos st.outerTy (instTy args fty) /\ assocLookup slots fi = some st) ->
      dropClausesOk P ts r G D a args ->
      CheckStmt P ts r G D retTy L (.construct dst aid args fields) (L.insert dst (.adtState aid args slots))
  | readLocal {L dst src fieldOpt st resSt} : L.lookup src = some st ->
      (match fieldOpt with | none => resSt = st | some fi => fieldStateOf P st fi resSt) ->
      HasWf P ts r G D resSt.outerTy ->
      CheckStmt P ts r G D retTy L (.readLocal dst src fieldOpt) (L.insert dst resSt)
  | projectField {L dst src fi tyOpt st fst resSt} : L.lookup src = some st ->
      fieldStateOf P st fi fst ->
      (match tyOpt with
       | none => resSt = fst /\ HasWf P ts r G D fst.outerTy
       | some ty => resSt = .plain ty /\ slotsFitOuter P ts r G D fst /\
         HasWf P ts r G D ty /\ SubTy P ts r G D .pos fst.outerTy ty) ->
      CheckStmt P ts r G D retTy L (.projectField dst src fi tyOpt) (L.insert dst resSt)
  | readConst {L dst cid args c} : arrGet? P.consts cid = some c ->
      argsOk (HasWf P ts r G D) G c.arityLt c.arityTy args ->
      listAll (fun q => Entails P ts r G D .soundness (instPred args q)) c.clauses ->
      HasWf P ts r G D (instTy args c.ty) ->
      CheckStmt P ts r G D retTy L (.readConst dst cid args) (L.insert dst (.plain (instTy args c.ty)))
  | writeField {L target fi val aid args curSlots a fty vst} :
      (L.lookup target = some (.adtState aid args curSlots) \/
       (L.lookup target = some (.plain (.adt aid args)) /\ curSlots = plainSlots args 0 a.fields)) ->
      arrGet? P.adts aid = some a -> listGetOpt a.fields fi = some fty ->
      L.lookup val = some vst -> HasWf P ts r G D vst.outerTy ->
      eraseTy vst.outerTy = eraseTy (instTy args fty) ->
      CheckStmt P ts r G D retTy L (.writeField target fi val)
        (assocUpdate L target (.adtState aid args (assocSet curSlots fi vst)))
  | subCoerce {L dst src targetTy st} : L.lookup src = some st -> slotsFitOuter P ts r G D st ->
      HasWf P ts r G D targetTy -> subAnchored P ts r G D st.outerTy targetTy ->
      CheckStmt P ts r G D retTy L (.subCoerce dst src targetTy) (L.insert dst (.plain targetTy))
  | castPtr {L dst src targetTy st m1 u m2 v u' v'} : L.lookup src = some st ->
      st.outerTy = .rawPtr m1 u -> targetTy = .rawPtr m2 v -> HasWf P ts r G D targetTy ->
      (m1 = m2 \/ (m1 = .mut /\ m2 = .imm)) -> normStar P ts r G D u u' -> normStar P ts r G D v v' ->
      SubTy P ts r G D .pos u' v' -> (m2 = .mut -> SubTy P ts r G D .neg v' u') ->
      CheckStmt P ts r G D retTy L (.castPtr dst src targetTy) (L.insert dst (.plain targetTy))
  | call {L dstOpt callee args callArgs f} : arrGet? P.fns callee = some f ->
      argsOk (HasWf P ts r G D) G f.arityLt f.arityTy args ->
      listAll (fun q => Entails P ts r G D .soundness (instPred args q)) f.clauses ->
      listAll2 (fun loc pty => exists st, L.lookup loc = some st /\ slotsFitOuter P ts r G D st /\
        subAnchored P ts r G D st.outerTy (instTy args pty)) callArgs f.params ->
      HasWf P ts r G D (instTy args f.ret) ->
      CheckStmt P ts r G D retTy L (.call dstOpt callee args callArgs)
        (match dstOpt with | none => L | some dst => L.insert dst (.plain (instTy args f.ret)))
  | dynAnyDowncast {L dst src targetTy st ptr lObj} : L.lookup src = some st ->
      st.outerTy = .dynTrait ptr lObj -> LtGe G D lObj .static -> HasWf P ts r G D targetTy ->
      Entails P ts r G D .soundness (.outlivesTy targetTy .static) ->
      CheckStmt P ts r G D retTy L (.dynAnyDowncast dst src targetTy) (L.insert dst (.plain targetTy))
  | dropLocal {L src st} : L.lookup src = some st ->
      SlotOk P ts r (pushDropCtx G).1 D (pushDropCtx G).2 st ->
      CheckStmt P ts r G D retTy L (.dropLocal src) (L.remove src)
  | ret {L srcOpt} :
      (match srcOpt with
       | none => True
       | some src => exists st, L.lookup src = some st /\ SubTy P ts r G D .pos st.outerTy retTy) ->
      CheckStmt P ts r G D retTy L (.ret srcOpt)
        (match srcOpt with | none => L | some src => L.remove src)

/-- Drop all remaining live locals in reverse declaration order (head = newest). -/
def dropRemaining (P : Prog) (ts : TraitSystem P) (r : Nat) (G : Ctx) (D : Delta) : LocalEnv -> Prop
  | [] => True
  | (_, st) :: rest => let gd := pushDropCtx G; SlotOk P ts r gd.1 D gd.2 st /\ dropRemaining P ts r gd.1 D rest

inductive CheckStmts (P : Prog) (ts : TraitSystem P) (r : Nat)
    (G : Ctx) (D : Delta) (retTy : Ty) : LocalEnv -> List Stmt -> Prop where
  | nil {L} : dropRemaining P ts r G D L -> CheckStmts P ts r G D retTy L []
  | retStop {L srcOpt L' tail} : CheckStmt P ts r G D retTy L (.ret srcOpt) L' ->
      dropRemaining P ts r G D L' -> CheckStmts P ts r G D retTy L (.ret srcOpt :: tail)
  | cons {L s L' rest} : CheckStmt P ts r G D retTy L s L' ->
      CheckStmts P ts r G D retTy L' rest -> CheckStmts P ts r G D retTy L (s :: rest)

/- 5. CoherentResolve, CoherentTraitSystem, CoherentErased, and item/program validity -/
def CoherentResolve (P : Prog) (ts : TraitSystem P) : Prop :=
  forall G D t1 t2 tr args (id1 id2 : ts.ImplId), eraseTy t1 = eraseTy t2 ->
    ts.resolve G D .soundness t1 tr args = some id1 ->
    ts.resolve G D .soundness t2 tr args = some id2 ->
    id1 = id2 /\ (forall aid gargs, ts.assocOf id1 aid gargs = ts.assocOf id2 aid gargs)
def CoherentTraitSystem (P : Prog) (ts : TraitSystem P) : Prop :=
  (forall G D b t1 t2 tr args (id1 id2 : ts.ImplId), eraseTy t1 = eraseTy t2 ->
    ts.resolve G D b t1 tr args = some id1 ->
    ts.resolve G D b t2 tr args = some id2 ->
    id1 = id2) /\
  CoherentResolve P ts
theorem coherentTraitSystem_of_ts {P : Prog} (ts : TraitSystem P) :
    CoherentTraitSystem P ts :=
  And.intro ts.erasureCompat fun G D t1 t2 tr args id1 id2 he h1 h2 =>
    let hid := ts.erasureCompat G D .soundness t1 t2 tr args id1 id2 he h1 h2
    And.intro hid fun aid gargs => ts.anchorCoherent G D t1 t2 tr args id1 id2 aid gargs h1 h2 hid
def CoherentErased (P : Prog) (ts : TraitSystem P) : Prop :=
  CoherentErasedProg P /\ CoherentResolve P ts
theorem coherentErased_of_prog {P : Prog} (ts : TraitSystem P) (hp : CoherentErasedProg P) :
    CoherentErased P ts :=
  And.intro hp (coherentTraitSystem_of_ts ts).2
theorem implAnchor_of_erased {P : Prog} (ts : TraitSystem P) {G : Ctx} {D : Delta}
    {t1 t2 : Ty} (he : eraseTy t1 = eraseTy t2) : ImplAnchor P ts G D t1 t2 :=
  { erased_eq := he
    fiber_eq := fun tr args id1 id2 h1 h2 =>
      ts.erasureCompat G D .soundness t1 t2 tr args id1 id2 he h1 h2
    assoc_eq := fun tr args id1 id2 aid gargs h1 h2 =>
      ts.anchorCoherent G D t1 t2 tr args id1 id2 aid gargs h1 h2
        (ts.erasureCompat G D .soundness t1 t2 tr args id1 id2 he h1 h2) }
theorem implAnchor_of_coherent {P : Prog} {ts : TraitSystem P} {G : Ctx} {D : Delta}
    {t1 t2 : Ty} (hc : CoherentErased P ts) (he : eraseTy t1 = eraseTy t2) : ImplAnchor P ts G D t1 t2 :=
  { erased_eq := he
    fiber_eq := fun tr args id1 id2 h1 h2 => (hc.2 G D t1 t2 tr args id1 id2 he h1 h2).1
    assoc_eq := fun tr args id1 id2 aid gargs h1 h2 => (hc.2 G D t1 t2 tr args id1 id2 he h1 h2).2 aid gargs }
def ValidAdt (P : Prog) (ts : TraitSystem P) (aid : AdtId) : Prop :=
  match arrGet? P.adts aid with
  | none => True
  | some a => exists r, listAll (HasWf P ts r (Ctx.ofArities a.arityLt a.arityTy false)
      (a.clauses ++ extractRefWfTys a.fields)) (a.fields ++ a.phantom)
def ValidTrait (P : Prog) (ts : TraitSystem P) (tid : TraitId) : Prop :=
  match arrGet? P.traits tid with
  | none => True
  | some tr =>
    exists r, let G := Ctx.ofArities tr.arityLt (tr.arityTy + 1) false
      listAll (fun sup => match sup with
        | .mk bd sid sargs _ => exists st, arrGet? P.traits sid = some st /\
          let oe := openEnv G tr.clauses bd
          argsOk (HasWf P ts r oe.1 oe.2.1) oe.1 st.arityLt st.arityTy (openLtArgs oe.2.2 sargs)) tr.supers
def ValidImpl (P : Prog) (ts : TraitSystem P) (iid : ImplId) : Prop :=
  match arrGet? P.impls iid with
  | none => True
  | some im =>
    exists r tr, arrGet? P.traits im.traitId = some tr /\
      let G := Ctx.ofArities im.arityLt im.arityTy false
      let D := im.clauses ++ extractRefWfTys (im.selfTy :: argsTys im.targs)
      HasWf P ts r G D im.selfTy /\ argsOk (HasWf P ts r G D) G tr.arityLt tr.arityTy im.targs /\
      listAll (fun ab => match ab with
        | .mk aid gl gt rhs _ => exists ad, listGetOpt tr.assocs aid = some ad /\ gl = ad.arityLt /\ gt = ad.arityTy /\
          let Ga := Ctx.ofArities (im.arityLt + gl) (im.arityTy + gt) false
          let gatLts := argsLts im.targs ++ fvars (rangeList im.arityLt gl)
          let gatTys := traitSubstTys im.selfTy im.targs ++ (rangeList im.arityTy gt).map Ty.tvar
          let Da := D ++ substItemPreds gatLts gatTys ad.gatClauses
          HasWf P ts r Ga Da rhs /\
          listAll (fun ib =>
            Entails P ts r Ga Da .soundness
              (replaceProjPred im.selfTy im.traitId im.targs aid rhs (substItemPred gatLts gatTys ib))) ad.itemBounds) im.abinds
def ValidOpaque (P : Prog) (ts : TraitSystem P) (oid : OpaqId) : Prop :=
  match arrGet? P.opaques oid with
  | none => True
  | some o =>
    if o.isInline then True else
    exists r, let G := { Ctx.ofArities o.arityLt o.arityTy false with rigidOpaq := some oid }
      let D := o.bounds.map (Pred.traitBound (.opaqueRef oid (itemSelfArgs o.arityLt o.arityTy)))
      HasWf P ts r G D o.hiddenTy /\
      listAll (fun lo => Entails P ts r G D .soundness (.outlivesTy o.hiddenTy lo)) o.outlives /\
      listAll (fun pt => Entails P ts r G D .soundness (.traitBound o.hiddenTy pt)) o.bounds
def ValidConst (P : Prog) (ts : TraitSystem P) (cid : ConstId) : Prop :=
  match arrGet? P.consts cid with
  | none => True
  | some c => exists r, HasWf P ts r (Ctx.ofArities c.arityLt c.arityTy false) c.clauses c.ty
def initFnLocals (idx : Nat) (L : LocalEnv) : List Ty -> LocalEnv
  | [] => L | t :: ts => initFnLocals (idx + 1) (L.insert idx (.plain t)) ts
def collectBorrowLts (minId : Nat) : List Stmt -> List LtId
  | [] => []
  | .borrow _ _ _ loc :: rest =>
    if Nat.blt loc minId then collectBorrowLts minId rest else loc :: collectBorrowLts minId rest
  | _ :: rest => collectBorrowLts minId rest
def maxSucc (base : Nat) : List Nat -> Nat
  | [] => base | x :: xs => maxSucc (if Nat.blt base (x + 1) then x + 1 else base) xs

/-- Function validity: explicitly enforces `HasWf` on every `f.params` type (k09d). -/
def ValidFn (P : Prog) (ts : TraitSystem P) (fid : FnId) : Prop :=
  match arrGet? P.fns fid with
  | none => True
  | some f =>
    exists r,
      let locs := collectBorrowLts f.arityLt f.body
      let G0 := Ctx.ofArities f.arityLt f.arityTy true
      let G := { G0 with freeLts := G0.freeLts ++ locs, localLts := locs, nextFresh := maxSucc f.arityLt locs }
      let D := impliedFnBounds P (f.params ++ [f.ret]) ++ frameDelta f.arityLt f.clauses
      listAll (HasWf P ts r G0 D) f.params /\ HasWf P ts r G0 D f.ret /\
      CheckStmts P ts r G D f.ret (initFnLocals 0 [] f.params) f.body
def ValidOb (P : Prog) (ts : TraitSystem P) : Obligation -> Prop
  | .outlivesLt e a b => exists r, Entails P ts r (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions .soundness (.outlivesLt a b)
  | .outlivesTy e t l => exists r, Entails P ts r (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions .soundness (.outlivesTy t l)
  | .wf e t => exists r, HasWf P ts r (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions t
  | .traitBound e s tr ta => exists r, Entails P ts r (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions .soundness (.traitBound s (.mk .empty tr ta []))
  | .normalize e s tr ta aid ga exp =>
    exists r u, Norm P ts r (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions (.proj s tr ta aid ga) u /\
      match exp with | none => True | some x => u = x
  | .selectImpl e s tr ta => CoherentTraitSystem P ts /\
    let G := Ctx.ofArities e.arityLt e.arityTy false
    exists (id : ts.ImplId), exists r imIdx im imLts imTys,
      ts.resolve G e.assumptions .soundness s tr ta = some id /\
      arrGet? P.impls imIdx = some im /\
      implMatches (rulesAt P ts true r) G e.assumptions .soundness s tr ta im imLts imTys
  | .subTy e sub sup => exists r, SubTy P ts r (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions .pos sub sup
  | .checkDrop aid =>
    match arrGet? P.adts aid with
    | none => False
    | some a => exists r, let gd := pushDropCtx (Ctx.ofArities a.arityLt a.arityTy true)
        dropImplOk P ts r gd.1 (frameDelta a.arityLt a.clauses) gd.2 a (itemSelfArgs a.arityLt a.arityTy)
  | .checkCoherence _ => CoherentTraitSystem P ts
  | .checkFn fid => fid < P.fns.size /\ ValidFn P ts fid
def ValidProg (P : Prog) (ts : TraitSystem P) : Prop :=
  CoherentTraitSystem P ts /\ (forall aid, ValidAdt P ts aid) /\ (forall tid, ValidTrait P ts tid) /\
  (forall iid, ValidImpl P ts iid) /\ (forall oid, ValidOpaque P ts oid) /\
  (forall cid, ValidConst P ts cid) /\ (forall fid, ValidFn P ts fid) /\
  listAll (ValidOb P ts) P.obligations

end MiniRustTy
