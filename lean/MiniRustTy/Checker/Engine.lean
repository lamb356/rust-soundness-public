/-
  MiniRustTy.Checker.Engine
  Computable, fail-closed, fuel-bounded Wall A checker mirroring MiniRustTy.Rules.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, strictly [] axioms).
  No Rules import; internal helpers are `private` or `eng`-prefixed to avoid name
  clashes in Checker/Sound.lean.
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.Variance
import MiniRustTy.TraitSystem

namespace MiniRustTy

/- 1. Public result types -/
inductive FailCode where
  | fuelExhausted | wfRef | wfAdt | wfProj | wfDyn | wfFn | wfOpaque | wfClosure
  | outlives | traitBound | norm | subTy | anchor | coherenceOverlap
  | coherenceNegOverlap | dropWf | stmtErr | vacuousAssumption | unboundItem | selectImpl
  | specNotAlwaysApp | specLtDep | specNoMeet | specNotStrict | assocItemBound
  | dynVtableUnsat | implFlagHygiene
  | unproductiveCycle | assocDepCycle | opaqueCycle | autoTraitHygiene | selfItemBoundCycle
  deriving DecidableEq, Repr, Inhabited
structure ObResult where
  status : String
  code : Option FailCode
  deriving Repr, Inhabited
structure CheckReport where
  ok : Bool
  fuelExhausted : Bool
  fuelUsed : Nat
  reason : Option FailCode
  obResults : List ObResult
  deriving Repr, Inhabited
structure KRes where
  val : K3
  code : Option FailCode
  rem : Nat
  deriving Repr, Inhabited
inductive NormRes where | hit (ty : Ty) (rem : Nat) | miss (rem : Nat) | unk (rem : Nat) deriving Repr, Inhabited
inductive EngImplRes where | hit (lts : List Lt) (tys : List Ty) (rem : Nat) | miss (rem : Nat) | unk (rem : Nat) deriving Repr, Inhabited
structure EngResolver where
  resolve    : Ctx -> Delta -> Bias -> Ty -> TraitId -> List GenericArg -> Option Nat
  assocOf    : Nat -> Ty -> List GenericArg -> AssocId -> List GenericArg -> Option Ty
  assocOwner : Nat -> AssocId -> Ty -> List GenericArg -> Option Nat
structure EngWallCConfig where
  enableAutoCoind    : Bool := false
  enableGuardedWf    : Bool := false
  enableOpaqueNoSelf : Bool := false
  boundElab          : Bool := false
  forbidIB           : Option (Prod TraitId (Prod AssocId (Prod Ty (List (Prod TraitId AssocId))))) := none
  rigidOpaqBlocked   : List OpaqId := []
  deriving Repr, Inhabited
def engWallCOff : EngWallCConfig := {}
def defaultResolver (p : Prog) : EngResolver :=
  { resolve := fun _ _ _ s tr ta => resolveImplIdx p s tr ta
    assocOf := fun id _ _ aid ga => defaultAssocOf p id aid ga
    assocOwner := fun id _ _ _ => some id }
private def stHold : String := "hold"
private def stFail : String := "fail"
private def stFuel : String := "fuel_exhausted"

/- 2. Zero-axiom base helpers & K3 combinators -/
def engAndB (a b : Bool) : Bool := match a with | true => b | false => false
def engOrB (a b : Bool) : Bool := match a with | true => true | false => b
def engNotB (a : Bool) : Bool := match a with | true => false | false => true
def engNatMax (a b : Nat) : Nat := match Nat.blt a b with | true => b | false => a
def engNatMin (a b : Nat) : Nat := match Nat.blt a b with | true => a | false => b
def engOptSome {a : Type} : Option a -> Bool | none => false | some _ => true
def engLen {a : Type} : List a -> Nat | [] => 0 | _ :: xs => Nat.succ (engLen xs)
def engRevAux {a : Type} (acc : List a) : List a -> List a | [] => acc | x :: xs => engRevAux (x :: acc) xs
def engRev {a : Type} (xs : List a) : List a := engRevAux [] xs
def engMap {a b : Type} (f : a -> b) : List a -> List b | [] => [] | x :: xs => f x :: engMap f xs
def engGetOpt {a : Type} : List a -> Nat -> Option a | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => engGetOpt xs n
def engAssocGet {a : Type} : List (Prod Nat a) -> Nat -> Option a
  | [], _ => none | (k, v) :: r, x => match Nat.beq k x with | true => some v | false => engAssocGet r x
def engAssocSet {a : Type} : List (Prod Nat a) -> Nat -> a -> List (Prod Nat a)
  | [], x, v => [(x, v)] | (k, c) :: r, x, v => match Nat.beq k x with | true => (k, v) :: r | false => (k, c) :: engAssocSet r x v
def engAssocUpd {a : Type} : List (Prod Nat a) -> Nat -> a -> List (Prod Nat a)
  | [], _, _ => [] | (k, c) :: r, x, v => match Nat.beq k x with | true => (k, v) :: r | false => (k, c) :: engAssocUpd r x v
def engFoldr {a b : Type} (f : a -> b -> b) (z : b) : List a -> b
  | [] => z | x :: xs => f x (engFoldr f z xs)
def engDAdt : AdtDef := { arityLt := 0, arityTy := 0, clauses := [], fields := [], phantom := [], dropOpt := none }
def engDTrait : TraitDef := { arityLt := 0, arityTy := 0, supers := [], clauses := [], assocs := [] }
def engDImpl : ImplDef :=
  { isNeg := true, isDefault := false, isMinSpec := false, isBuiltin := false,
    arityLt := 0, arityTy := 0, selfTy := .prim .unit, traitId := 0, targs := [], clauses := [], abinds := [] }
def engDFn : FnDef := { arityLt := 0, arityTy := 0, clauses := [], params := [], ret := .prim .unit, body := [] }
def engDOpaq : OpaqueDef :=
  { arityLt := 0, arityTy := 0, useLt := [], useTy := [], bounds := [], outlives := [], definingFn := 0, hiddenTy := .prim .unit, isInline := false }
def engDClos : ClosureDef := { arityLt := 0, arityTy := 0, captures := [], sigParams := [], sigRet := .prim .unit }
def engDConst : ConstDef := { arityLt := 0, arityTy := 0, clauses := [], ty := .prim .unit }
def engArrOpt {a : Type} (arr : Array a) (i : Nat) (d : a) : Option a :=
  match Nat.blt i arr.size with | true => some (arr.getD i d) | false => none
def engAdt (p : Prog) (i : Nat) : Option AdtDef := engArrOpt p.adts i engDAdt
def engTrait (p : Prog) (i : Nat) : Option TraitDef := engArrOpt p.traits i engDTrait
def engImpl (p : Prog) (i : Nat) : Option ImplDef := engArrOpt p.impls i engDImpl
def engFn (p : Prog) (i : Nat) : Option FnDef := engArrOpt p.fns i engDFn
def engOpaq (p : Prog) (i : Nat) : Option OpaqueDef := engArrOpt p.opaques i engDOpaq
def engClos (p : Prog) (i : Nat) : Option ClosureDef := engArrOpt p.closures i engDClos
def engConst (p : Prog) (i : Nat) : Option ConstDef := engArrOpt p.consts i engDConst
def engArgsLts (args : List GenericArg) : List Lt := (splitArgs args).1
def engArgsTys (args : List GenericArg) : List Ty := (splitArgs args).2.1
def engFvars (ids : List LtId) : List Lt := engMap Lt.fvar ids
def engLtRep : Nat -> Lt -> List Lt | 0, _ => [] | n + 1, l => l :: engLtRep n l
def engSelectIdx {a : Type} : List Nat -> List a -> List a
  | [], _ => [] | i :: r, xs => match engGetOpt xs i with | some x => x :: engSelectIdx r xs | none => engSelectIdx r xs
def engInstLt (args : List GenericArg) (l : Lt) : Lt := substItemLt (engArgsLts args) l
def engInstTy (args : List GenericArg) (t : Ty) : Ty := substItemTy (engArgsLts args) (engArgsTys args) t
def engInstArgs (args xs : List GenericArg) : List GenericArg := substItemArgs (engArgsLts args) (engArgsTys args) xs
def engInstPred (args : List GenericArg) (q : Pred) : Pred := substItemPred (engArgsLts args) (engArgsTys args) q
def engInstPTR (args : List GenericArg) (ptr : PolyTraitRef) : PolyTraitRef := substItemPTR (engArgsLts args) (engArgsTys args) ptr
def engTraitSubstTys (s : Ty) (ta : List GenericArg) : List Ty := engArgsTys ta ++ [s]
def engGatSubstLts (ta ga : List GenericArg) : List Lt := engArgsLts ta ++ engArgsLts ga
def engGatSubstTys (s : Ty) (ta ga : List GenericArg) : List Ty := engArgsTys ta ++ [s] ++ engArgsTys ga
def engSelfArgs (nLt nTy : Nat) : List GenericArg :=
  engMap (fun i => GenericArg.lt (.fvar i)) (rangeList 0 nLt) ++ engMap (fun i => GenericArg.ty (.tvar i)) (rangeList 0 nTy)
def engFrameDelta (nLt : Nat) (clauses : List Pred) : Delta :=
  clauses ++ engMap (fun i => Pred.outlivesLt (.fvar i) .fnBody) (rangeList 0 nLt)
def engOpenEnv (G : Ctx) (D : Delta) (b : Binder) : Prod Ctx (Prod Delta (List Lt)) :=
  let op := G.openBinder b.arity; let ls := engFvars op.2; (op.1, (D ++ openLtPreds ls b.guards, ls))
def engIsEmptyBinder : Binder -> Bool | .mk 0 [] => true | .mk 0 (_ :: _) | .mk (_ + 1) _ => false
def engHasImpossible : Delta -> Bool
  | [] => false | .impossible :: _ => true
  | .outlivesLt .. :: r | .outlivesTy .. :: r | .traitBound .. :: r | .projEq .. :: r | .wf .. :: r | .sized .. :: r | .forAll .. :: r => engHasImpossible r
def engMemPred (q : Pred) : List Pred -> Bool
  | [] => false | x :: r => match beqPred x q with | true => true | false => engMemPred q r
def engMemTy (t : Ty) : List Ty -> Bool
  | [] => false | x :: r => match beqTy x t with | true => true | false => engMemTy t r
def engIsProj : Ty -> Bool
  | .proj .. => true | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
def engAsRawPtr : Ty -> Option (Prod Mut Ty)
  | .rawPtr m t => some (m, t) | .prim .. | .ref .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
def engAsDynLt : Ty -> Option Lt
  | .dynTrait _ l => some l | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
def engIsRet : Stmt -> Bool
  | .ret _ => true
  | .letVar .. | .borrow .. | .construct .. | .readLocal .. | .projectField .. | .readConst ..
  | .writeField .. | .subCoerce .. | .castPtr .. | .call .. | .dynAnyDowncast .. | .dropLocal .. => false
def engKOk (rem : Nat) : KRes := { val := .t, code := none, rem := rem }
def engKFail (c : FailCode) (rem : Nat) : KRes := { val := .f, code := some c, rem := rem }
def engKUnk (rem : Nat) : KRes := { val := .unknown, code := some .fuelExhausted, rem := rem }
def engKBool (b : Bool) (c : FailCode) (rem : Nat) : KRes := match b with | true => engKOk rem | false => engKFail c rem
def engKSetCode (c : FailCode) (r : KRes) : KRes := match r.val with | .f => { r with code := some c } | .t | .unknown => r
def engKAnd (r1 : KRes) (k : Nat -> KRes) : KRes :=
  match r1.val with
  | .f => r1 | .t => k r1.rem
  | .unknown => match r1.rem with
    | 0 => r1 | _ + 1 => let r2 := k r1.rem; match r2.val with | .f => r2 | .t | .unknown => engKUnk r2.rem
def engKOr (r1 : KRes) (k : Nat -> KRes) : KRes :=
  match r1.val with
  | .t => r1
  | .f => let r2 := k r1.rem; match r2.val with | .f => (match r1.code with | some _ => { r2 with code := r1.code } | none => r2) | .t | .unknown => r2
  | .unknown => match r1.rem with
    | 0 => r1 | _ + 1 => let r2 := k r1.rem; match r2.val with | .t => r2 | .f | .unknown => engKUnk r2.rem
def engKAll {a : Type} (f : a -> Nat -> KRes) (rem : Nat) : List a -> KRes
  | [] => engKOk rem | x :: xs => engKAnd (f x rem) fun r1 => engKAll f r1 xs
def engKAny {a : Type} (c : FailCode) (f : a -> Nat -> KRes) (rem : Nat) : List a -> KRes
  | [] => engKFail c rem | x :: xs => engKOr (f x rem) fun r1 => engKAny c f r1 xs
def engKAll2 {a b : Type} (c : FailCode) (f : a -> b -> Nat -> KRes) (rem : Nat) : List a -> List b -> KRes
  | [] => fun | [] => engKOk rem | _ :: _ => engKFail c rem
  | x :: xs => fun | [] => engKFail c rem | y :: ys => engKAnd (f x y rem) fun r1 => engKAll2 c f r1 xs ys
def engAnyK3 {a : Type} (f : a -> K3) : List a -> K3 | [] => .f | x :: xs => K3.or (f x) (engAnyK3 f xs)

/- 3. Lifetime encoding, Poset.decReach, supertraits, engTyHasProj -/
def engLtToNat : Lt -> Option Nat | .static => some 0 | .fnBody => some 1 | .fvar id => some (id + 2) | .bvar _ => none
def engLtWf (G : Ctx) : Lt -> Bool | .static | .fnBody => true | .fvar id => memNat id G.freeLts | .bvar _ => false
def engDropLtWf (G : Ctx) : Lt -> Bool | .static => true | .fvar id => memNat id G.freeLts | .fnBody | .bvar _ => false
def engAllLtWf (G : Ctx) : List Lt -> Bool | [] => true | l :: r => engAndB (engLtWf G l) (engAllLtWf G r)
def engAllDropLtWf (G : Ctx) : List Lt -> Bool | [] => true | l :: r => engAndB (engDropLtWf G l) (engAllDropLtWf G r)
def engIsClosedLt : Lt -> Bool | .static | .fnBody | .fvar _ => true | .bvar _ => false
def engDropChainEdges : List LtId -> List (Prod Nat Nat)
  | [] => [] | [_] => [] | a :: b :: r => (a + 2, b + 2) :: engDropChainEdges (b :: r)
mutual
  def engDecompOutTy (l : Lt) : Ty -> List Pred
    | .ref r _ inner => .outlivesLt r l :: engDecompOutTy l inner
    | .rawPtr _ inner => engDecompOutTy l inner
    | .adt _ args => engDecompOutArgs l args
    | .dynTrait _ lObj => [.outlivesLt lObj l]
    | .prim p => [.outlivesTy (.prim p) l] | .tvar i => [.outlivesTy (.tvar i) l]
    | .proj s tr ta a ga => [.outlivesTy (.proj s tr ta a ga) l] | .fnPtr bd ps r => [.outlivesTy (.fnPtr bd ps r) l]
    | .opaqueRef i a => [.outlivesTy (.opaqueRef i a) l] | .closureRef i a => [.outlivesTy (.closureRef i a) l]
  def engDecompOutArgs (l : Lt) : List GenericArg -> List Pred
    | [] => []
    | .lt r :: rest => .outlivesLt r l :: engDecompOutArgs l rest
    | .ty t :: rest => engDecompOutTy l t ++ engDecompOutArgs l rest
    | .const _ :: rest => engDecompOutArgs l rest
end
def engOutPredEdges : List Pred -> List (Prod Nat Nat)
  | [] => []
  | .outlivesLt a b :: r => match engLtToNat a with
    | some u => match engLtToNat b with | some v => (u, v) :: engOutPredEdges r | none => engOutPredEdges r
    | none => engOutPredEdges r
  | .outlivesTy .. :: r | .traitBound .. :: r | .projEq .. :: r | .wf .. :: r | .sized .. :: r | .forAll .. :: r | .impossible :: r => engOutPredEdges r
def engDeltaLtEdges : Delta -> List (Prod Nat Nat)
  | [] => []
  | .outlivesLt a b :: r => match engLtToNat a with
    | some u => match engLtToNat b with | some v => (u, v) :: engDeltaLtEdges r | none => engDeltaLtEdges r
    | none => engDeltaLtEdges r
  | .outlivesTy t l :: r => engOutPredEdges (engDecompOutTy l t) ++ engDeltaLtEdges r
  | .traitBound .. :: r | .projEq .. :: r | .wf .. :: r | .sized .. :: r | .forAll .. :: r | .impossible :: r => engDeltaLtEdges r
def engLtEdges (G : Ctx) (D : Delta) : List (Prod Nat Nat) :=
  engMap (fun l => (1, l + 2)) G.localLts ++ engMap (fun d => (1, d + 2)) G.dropLts ++ engDropChainEdges G.dropLts ++ engDeltaLtEdges D
def engMaxEdgeNode (acc : Nat) : List (Prod Nat Nat) -> Nat
  | [] => acc | (a, b) :: r => engMaxEdgeNode (engNatMax acc (engNatMax a b)) r
def checkLtGe (G : Ctx) (D : Delta) (a b : Lt) : Bool :=
  match engLtToNat a with
  | none => false | some u => match engLtToNat b with
    | none => false | some v =>
      let es := engLtEdges G D; decReach (engNatMax (G.nextFresh + 2) (engNatMax (engNatMax u v) (engMaxEdgeNode 1 es))) es u v
def engRelax (acc : List Nat) (ch : Bool) : List (Prod Nat Nat) -> Prod (List Nat) Bool
  | [] => (acc, ch)
  | (a, b) :: r => match memNat a acc with
    | false => engRelax acc ch r
    | true => match memNat b acc with | true => engRelax acc ch r | false => engRelax (b :: acc) true r
def engCloseClosed (E : List (Prod Nat Nat)) : Nat -> List Nat -> Option (List Nat)
  | 0, _ => none
  | f + 1, acc => let res := engRelax acc false E; match res.2 with | false => some acc | true => engCloseClosed E f res.1
def engUnreach (n : Nat) (E : List (Prod Nat Nat)) (src dst : Nat) : Bool :=
  match engOrB (Nat.beq src dst) (Nat.beq src 0) with
  | true => false
  | false => match engCloseClosed E (n + 2) [src] with | none => false | some acc => engAndB (engNotB (memNat 0 acc)) (engNotB (memNat dst acc))
def checkLtGt (G : Ctx) (D : Delta) (a b : Lt) : Bool :=
  match engLtToNat a with
  | none => false | some u => match engLtToNat b with
    | none => false | some v =>
      let es := engLtEdges G D; let n := engNatMax (G.nextFresh + 2) (engNatMax (engNatMax u v) (engMaxEdgeNode 1 es))
      engAndB (decReach n es u v) (engUnreach n es v u)
def engAllLtGe (G : Ctx) (D : Delta) (l : Lt) : List Lt -> Bool
  | [] => true | r :: rs => engAndB (checkLtGe G D r l) (engAllLtGe G D l rs)
def engTraitSuperEdgesAux (ts : Array TraitDef) (i : Nat) : Nat -> List (Prod Nat Nat)
  | 0 => [] | r + 1 =>
    (match engArrOpt ts i engDTrait with | none => [] | some td => engMap (fun s => (i + 1, s.traitId + 1)) td.supers) ++
    engTraitSuperEdgesAux ts (i + 1) r
def engCheckSupertrait (p : Prog) (sub sup : TraitId) : Bool :=
  decReach (engNatMax (p.traits.size + 1) (engNatMax (sub + 1) (sup + 1))) (engTraitSuperEdgesAux p.traits 0 p.traits.size) (sub + 1) (sup + 1)
def engClauseProjEqs (selfIdx : Nat) (ta : List GenericArg) (cs : List Pred) : List AssocBinding :=
  engFoldr (fun q acc => match q with
    | .projEq (.tvar k) qtr _ aid [] rhs => match Nat.beq k selfIdx with | true => .mk qtr aid (substItemTy (engArgsLts ta) (engArgsTys ta) rhs) :: acc | false => acc
    | .traitBound (.tvar k) (.mk (.mk 0 []) _ _ sab) => match Nat.beq k selfIdx with | true => substItemABinds (engArgsLts ta) (engArgsTys ta) sab ++ acc | false => acc
    | .projEq (.tvar _) _ _ _ (_ :: _) _ | .projEq (.prim ..) .. | .projEq (.ref ..) .. | .projEq (.rawPtr ..) ..
    | .projEq (.adt ..) .. | .projEq (.proj ..) .. | .projEq (.dynTrait ..) .. | .projEq (.fnPtr ..) .. | .projEq (.opaqueRef ..) .. | .projEq (.closureRef ..) ..
    | .traitBound (.tvar _) (.mk (.mk 0 (_ :: _)) _ _ _) | .traitBound (.tvar _) (.mk (.mk (_ + 1) _) _ _ _)
    | .traitBound (.prim ..) _ | .traitBound (.ref ..) _ | .traitBound (.rawPtr ..) _ | .traitBound (.adt ..) _
    | .traitBound (.proj ..) _ | .traitBound (.dynTrait ..) _ | .traitBound (.fnPtr ..) _ | .traitBound (.opaqueRef ..) _ | .traitBound (.closureRef ..) _
    | .outlivesLt .. | .outlivesTy .. | .wf .. | .sized .. | .forAll .. | .impossible => acc) [] cs
def engSuperAssocEqs (p : Prog) : Nat -> TraitId -> List GenericArg -> List AssocBinding
  | 0, _, _ => []
  | f + 1, trId, ta => match engTrait p trId with
    | none => []
    | some td => engClauseProjEqs td.arityTy ta td.clauses ++ engFoldr (fun sup acc => match sup with
      | .mk (.mk 0 []) sid sargs sab =>
        substItemABinds (engArgsLts ta) (engArgsTys ta) sab ++ engSuperAssocEqs p f sid (engInstArgs ta sargs) ++ acc
      | .mk (.mk 0 (_ :: _)) _ _ _ | .mk (.mk (_ + 1) _) _ _ _ => acc) [] td.supers
def engCollectSuperTraits (p : Prog) : Nat -> TraitId -> List GenericArg -> List (Prod TraitId (List GenericArg))
  | 0, trId, ta => [(trId, ta)]
  | f + 1, trId, ta =>
    (trId, ta) :: match engTrait p trId with
      | none => []
      | some td => engFoldr (fun sup acc => match sup with
        | .mk (.mk 0 []) sid sargs _ => engCollectSuperTraits p f sid (engInstArgs ta sargs) ++ acc
        | .mk (.mk 0 (_ :: _)) _ _ _ | .mk (.mk (_ + 1) _) _ _ _ => acc) [] td.supers
def engFindSuperArgs (qtr : TraitId) : List (Prod TraitId (List GenericArg)) -> List GenericArg
  | [] => []
  | (sid, sargs) :: r => match Nat.beq sid qtr with | true => sargs | false => engFindSuperArgs qtr r
def engAssocItemBoundPreds (p : Prog) (s : Ty) (tr : TraitId) (ta : List GenericArg) : List Pred :=
  match engTrait p tr with
  | none => []
  | some td => engFoldr (fun ad acc => match engAndB (Nat.beq ad.arityLt 0) (Nat.beq ad.arityTy 0) with
      | true => substItemPreds (engArgsLts ta) (engTraitSubstTys s ta) ad.itemBounds ++ acc | false => acc) [] td.assocs
mutual
  def engImpTy (step : Nat -> List GenericArg -> List Pred) : Ty -> List Pred
    | .ref l _ u => .outlivesTy u l :: engImpTy step u | .rawPtr _ u => engImpTy step u
    | .adt id args => engImpArgs step args ++ step id args
    | .prim .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => []
  def engImpArgs (step : Nat -> List GenericArg -> List Pred) : List GenericArg -> List Pred
    | [] => [] | .ty t :: r => engImpTy step t ++ engImpArgs step r | .lt _ :: r | .const _ :: r => engImpArgs step r
end
def engExtractRefWfTys (tys : List Ty) : List Pred := engFoldr (fun t acc => engImpTy (fun _ _ => []) t ++ acc) [] tys
def engExtractRefWfPred : Pred -> List Pred
  | .traitBound s (.mk (.mk 0 _) _ ta ab) => engExtractRefWfTys (s :: engArgsTys ta ++ engMap AssocBinding.ty ab)
  | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _) => []
  | .outlivesTy t _ => engImpTy (fun _ _ => []) t
  | .projEq s _ ta _ ga rhs => engExtractRefWfTys (s :: rhs :: engArgsTys ta ++ engArgsTys ga)
  | .wf t | .sized t => engImpTy (fun _ _ => []) t
  | .outlivesLt .. | .forAll .. | .impossible => []
def engImpFnLoop (p : Prog) : Nat -> Ty -> List Pred
  | 0, t => engImpTy (fun _ _ => []) t
  | f + 1, t => engImpTy (fun id args => match engAdt p id with
    | none => [] | some a => engFoldr (fun ft acc => engImpFnLoop p f (engInstTy args ft) ++ acc) [] a.fields) t
def engImpliedFnBounds (p : Prog) (tys : List Ty) : List Pred :=
  engFoldr (fun t acc => engImpFnLoop p (p.adts.size + 1) t ++ acc) [] tys
def engFindImplAssoc (aid : AssocId) : List ImplAssocBind -> Option ImplAssocBind
  | [] => none | ab :: r => match Nat.beq ab.assoc aid with | true => some ab | false => engFindImplAssoc aid r
mutual
  def engTyHasProj : Ty -> Bool
    | .prim _ | .tvar _ => false | .ref _ _ t | .rawPtr _ t => engTyHasProj t
    | .adt _ xs | .opaqueRef _ xs | .closureRef _ xs => engArgsHasProj xs | .proj .. => true
    | .dynTrait (.mk _ _ xs abs) _ => engOrB (engArgsHasProj xs) (engAbindsHasProj abs) | .fnPtr _ ps r => engOrB (engTysHasProj ps) (engTyHasProj r)
  def engTysHasProj : List Ty -> Bool | [] => false | t :: r => engOrB (engTyHasProj t) (engTysHasProj r)
  def engArgsHasProj : List GenericArg -> Bool
    | [] => false | .lt _ :: r | .const _ :: r => engArgsHasProj r | .ty t :: r => engOrB (engTyHasProj t) (engArgsHasProj r)
  def engAbindsHasProj : List AssocBinding -> Bool | [] => false | .mk _ _ t :: r => engOrB (engTyHasProj t) (engAbindsHasProj r)
end

/- 4. Unified structural matcher (bvar & item hints) and theta search -/
section
variable {st : Type} (onLt : Nat -> Lt -> Lt -> st -> st) (onTy : TyVarId -> Ty -> st -> st)
mutual
  def maArg (d : Nat) (acc : st) : GenericArg -> GenericArg -> st
    | .lt a => fun | .lt b => onLt d a b acc | .ty _ | .const _ => acc
    | .ty a => fun | .ty b => maTy d acc a b | .lt _ | .const _ => acc
    | .const _ => fun | .lt _ | .ty _ | .const _ => acc
  def maArgs (d : Nat) (acc : st) : List GenericArg -> List GenericArg -> st
    | [] => (fun | [] | _ :: _ => acc)
    | a :: r1 => fun | [] => acc | b :: r2 => maArgs d (maArg d acc a b) r1 r2
  def maAB (d : Nat) (acc : st) : List AssocBinding -> List AssocBinding -> st
    | [] => (fun | [] | _ :: _ => acc)
    | .mk _ _ t1 :: r1 => fun | [] => acc | .mk _ _ t2 :: r2 => maAB d (maTy d acc t1 t2) r1 r2
  def maPTR (d : Nat) (acc : st) : PolyTraitRef -> PolyTraitRef -> st
    | .mk b1 _ a1 ab1 => fun | .mk _ _ a2 ab2 => let d' := d + b1.arity; maAB d' (maArgs d' acc a1 a2) ab1 ab2
  def maTy (d : Nat) (acc : st) : Ty -> Ty -> st
    | .tvar i => fun t => onTy i t acc
    | .prim _ => fun | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => acc
    | .ref l1 _ t1 => fun | .ref l2 _ t2 => maTy d (onLt d l1 l2 acc) t1 t2 | .prim .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => acc
    | .rawPtr _ t1 => fun | .rawPtr _ t2 => maTy d acc t1 t2 | .prim .. | .ref .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => acc
    | .adt _ a1 => fun | .adt _ a2 => maArgs d acc a1 a2 | .prim .. | .ref .. | .rawPtr .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => acc
    | .proj s1 _ ta1 _ ga1 => fun | .proj s2 _ ta2 _ ga2 => maArgs d (maArgs d (maTy d acc s1 s2) ta1 ta2) ga1 ga2 | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => acc
    | .dynTrait p1 l1 => fun | .dynTrait p2 l2 => maPTR d (onLt d l1 l2 acc) p1 p2 | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => acc
    | .fnPtr b1 ps1 r1 => fun | .fnPtr _ ps2 r2 => let d' := d + b1.arity; maTy d' (maTys d' acc ps1 ps2) r1 r2 | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .opaqueRef .. | .closureRef .. => acc
    | .opaqueRef _ a1 => fun | .opaqueRef _ a2 => maArgs d acc a1 a2 | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .closureRef .. => acc
    | .closureRef _ a1 => fun | .closureRef _ a2 => maArgs d acc a1 a2 | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. => acc
  def maTys (d : Nat) (acc : st) : List Ty -> List Ty -> st
    | [] => (fun | [] | _ :: _ => acc)
    | a :: r1 => fun | [] => acc | b :: r2 => maTys d (maTy d acc a b) r1 r2
  def maPred (d : Nat) (acc : st) : Pred -> Pred -> st
    | .outlivesLt a1 b1 => fun | .outlivesLt a2 b2 => onLt d b1 b2 (onLt d a1 a2 acc) | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .forAll .. | .impossible => acc
    | .outlivesTy t1 l1 => fun | .outlivesTy t2 l2 => maTy d (onLt d l1 l2 acc) t1 t2 | .outlivesLt .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .forAll .. | .impossible => acc
    | .traitBound s1 p1 => fun | .traitBound s2 p2 => maPTR d (maTy d acc s1 s2) p1 p2 | .outlivesLt .. | .outlivesTy .. | .projEq .. | .wf .. | .sized .. | .forAll .. | .impossible => acc
    | .projEq s1 _ ta1 _ ga1 r1 => fun | .projEq s2 _ ta2 _ ga2 r2 => maTy d (maArgs d (maArgs d (maTy d acc s1 s2) ta1 ta2) ga1 ga2) r1 r2 | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .wf .. | .sized .. | .forAll .. | .impossible => acc
    | .wf t1 => fun | .wf t2 => maTy d acc t1 t2 | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .sized .. | .forAll .. | .impossible => acc
    | .sized t1 => fun | .sized t2 => maTy d acc t1 t2 | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .forAll .. | .impossible => acc
    | .forAll b1 q1 => fun | .forAll _ q2 => maPred (d + b1.arity) acc q1 q2 | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .impossible => acc
    | .impossible => fun | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .forAll .. | .impossible => acc
end
end
def engBvarOnLt (arity d : Nat) (pat tgt : Lt) (acc : List (Prod Nat Lt)) : List (Prod Nat Lt) :=
  match pat with
  | .bvar i => match Nat.blt i d with
    | true => acc
    | false => let idx := Nat.sub i d; match engAndB (Nat.blt idx arity) (engIsClosedLt tgt) with
      | false => acc | true => match engAssocGet acc idx with | some _ => acc | none => (idx, tgt) :: acc
  | .static | .fnBody | .fvar _ => acc
def engBvarNoTy (_ : TyVarId) (_ : Ty) (acc : List (Prod Nat Lt)) : List (Prod Nat Lt) := acc
abbrev EngItemHints := Prod (List (Prod Nat Lt)) (List (Prod Nat Ty))
def engItemOnLt (nLt _ : Nat) (pat tgt : Lt) (h : EngItemHints) : EngItemHints :=
  match pat with
  | .fvar i => match engAndB (Nat.blt i nLt) (engIsClosedLt tgt) with
    | true => (match engAssocGet h.1 i with | some _ => h | none => ((i, tgt) :: h.1, h.2)) | false => h
  | .static | .fnBody | .bvar _ => h
def engItemOnTy (nTy i : Nat) (tgt : Ty) (h : EngItemHints) : EngItemHints :=
  match Nat.blt i nTy with
  | true => (match engAssocGet h.2 i with | some _ => h | none => (h.1, (i, tgt) :: h.2)) | false => h
def engBuildSubst {a : Type} (hints : List (Prod Nat a)) (defs : List a) (d : a) (idx : Nat) : Nat -> List a
  | 0 => [] | r + 1 => (match engAssocGet hints idx with | some v => v | none => listGet defs idx d) :: engBuildSubst hints defs d (idx + 1) r
def engLtCandidates (G : Ctx) (inFn : Bool) : List Lt :=
  .static :: (match inFn with | true => [.fnBody] | false => []) ++ engFvars G.freeLts
def engSlotCands (G : Ctx) (hints : List (Prod Nat Lt)) (cands : List Lt) (idx : Nat) : List Lt :=
  match engAssocGet hints idx with
  | none => cands | some h => match engLtWf G h with | true => h :: cands | false => cands
def engSlotCandsDrop (G : Ctx) (hints : List (Prod Nat Lt)) (cands : List Lt) (idx : Nat) : List Lt :=
  match engAssocGet hints idx with
  | none => cands | some h => match engDropLtWf G h with | true => h :: cands | false => cands
def engSlotCandsExact (G : Ctx) (hints : List (Prod Nat Lt)) (cands : List Lt) (idx : Nat) : List Lt :=
  match engAssocGet hints idx with
  | none => cands | some h => match engLtWf G h with | true => [h] | false => []
def engSearchThetaWith (c : FailCode) (cf : Nat -> List Lt)
    (tryFn : List Lt -> Nat -> KRes) (idx : Nat) : Nat -> List Lt -> Nat -> KRes
  | 0, acc, rem => tryFn (engRev acc) rem
  | r + 1, acc, rem => engKAny c (fun l r1 => match r1 with
    | 0 => engKUnk 0 | b + 1 => engSearchThetaWith c cf tryFn (idx + 1) r (l :: acc) b) rem (cf idx)
def engSearchTheta (G : Ctx) (c : FailCode) (hints : List (Prod Nat Lt)) (cands : List Lt)
    (tryFn : List Lt -> Nat -> KRes) (idx n : Nat) (acc : List Lt) (rem : Nat) : KRes :=
  engSearchThetaWith c (engSlotCands G hints cands) tryFn idx n acc rem
def engSearchImplList (f : Lt -> Nat -> EngImplRes) (rem : Nat) : List Lt -> EngImplRes
  | [] => .miss rem
  | l :: ls => match rem with
    | 0 => .unk 0 | b + 1 => match f l b with | .hit ls' ts' r1 => .hit ls' ts' r1 | .miss r1 => engSearchImplList f r1 ls | .unk r1 => .unk r1
def engSearchImplTheta (cf : Nat -> List Lt) (tf : List Lt -> Nat -> EngImplRes) (idx : Nat) : Nat -> List Lt -> Nat -> EngImplRes
  | 0, acc, rem => tf (engRev acc) rem
  | r + 1, acc, rem => engSearchImplList (fun l r1 => engSearchImplTheta cf tf (idx + 1) r (l :: acc) r1) rem (cf idx)
def engSearchNormList (f : Lt -> Nat -> NormRes) (rem : Nat) : List Lt -> NormRes
  | [] => .miss rem
  | l :: ls => match rem with
    | 0 => .unk 0 | b + 1 => match f l b with | .hit u r1 => .hit u r1 | .miss r1 => engSearchNormList f r1 ls | .unk r1 => .unk r1
def engSearchNormTheta (G : Ctx) (hints : List (Prod Nat Lt)) (cands : List Lt)
    (tryFn : List Lt -> Nat -> NormRes) (idx : Nat) : Nat -> List Lt -> Nat -> NormRes
  | 0, acc, rem => tryFn (engRev acc) rem
  | r + 1, acc, rem => engSearchNormList (fun l r1 => engSearchNormTheta G hints cands tryFn (idx + 1) r (l :: acc) r1) rem (engSlotCands G hints cands idx)

/- 5. Trait-bound elaboration (same-self supertraits + opaque bounds, no 6-iter cap) -/
def engAddPredsUniq (D : Delta) (added : Bool) : List Pred -> Prod Delta Bool
  | [] => (D, added)
  | q :: r => match engMemPred q D with | true => engAddPredsUniq D added r | false => engAddPredsUniq (q :: D) true r
def engElabOne (p : Prog) (q : Pred) : List Pred :=
  match q with
  | .traitBound s (.mk (.mk 0 []) tr ta _) =>
    (match engTrait p tr with | none => [] | some td => engMap (fun sup => Pred.traitBound s (substItemPTR (engArgsLts ta) (engTraitSubstTys s ta) sup)) td.supers) ++
    engAssocItemBoundPreds p s tr ta
  | .traitBound _ (.mk (.mk 0 (_ :: _)) _ _ _) | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _)
  | .outlivesLt .. | .outlivesTy .. | .projEq .. | .wf .. | .sized .. | .forAll .. | .impossible => []
def engElabScan (p : Prog) (D : Delta) (added : Bool) : List Pred -> Prod Delta Bool
  | [] => (D, added) | q :: r => let res := engAddPredsUniq D added (engElabOne p q); engElabScan p res.1 res.2 r
def engElabTraits (p : Prog) (d rem : Nat) (D : Delta) : Prod Delta (Prod Bool Nat) :=
  match d with
  | 0 => (D, (false, rem))
  | d' + 1 => match rem with
    | 0 => (D, (false, 0))
    | b + 1 => let res := engElabScan p D false D; match res.2 with
      | false => (D, (true, b)) | true => engElabTraits p d' b res.1
def engSeedOpaqueBounds (p : Prog) (s : Ty) (D : Delta) : Delta :=
  match s with
  | .opaqueRef oid oa => match engOpaq p oid with
    | none => D | some o => (engAddPredsUniq D false (engMap (fun pt => Pred.traitBound s (engInstPTR oa pt)) o.bounds)).1
  | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .closureRef .. => D

/- 6. EngCore rank-bounded computable judgments -/
structure EngCore where
  wf      : Ctx -> Delta -> Ty -> Nat -> KRes
  entails : List Pred -> Nat -> Ctx -> Delta -> Bias -> Pred -> Nat -> KRes
  subTy   : Ctx -> Delta -> Polarity -> Ty -> Ty -> Nat -> KRes
  norm    : List Ty -> Ctx -> Delta -> Ty -> Nat -> NormRes
def engCoreEmpty : EngCore :=
  { wf := fun _ _ _ r => engKUnk r, entails := fun _ _ _ _ _ _ r => engKUnk r,
    subTy := fun _ _ _ _ _ r => engKUnk r, norm := fun _ _ _ _ r => .unk r }
def engPredCode : Pred -> FailCode
  | .outlivesLt .. | .outlivesTy .. => .outlives | .traitBound .. => .traitBound | .projEq .. => .norm
  | .wf .. => .wfAdt | .sized .. => .subTy | .forAll .. => .outlives | .impossible => .vacuousAssumption
def engPredTag : Pred -> Nat
  | .outlivesLt .. => 0 | .outlivesTy .. => 1 | .traitBound .. => 2 | .projEq .. => 3
  | .wf .. => 4 | .sized .. => 5 | .forAll .. => 6 | .impossible => 7
def cArgWf (prev : EngCore) (G : Ctx) (D : Delta) (rem : Nat) : GenericArg -> KRes
  | .lt l => engKBool (engLtWf G l) .outlives rem | .ty t => prev.wf G D t rem | .const _ => engKOk rem
def engArityEq (nLt nTy : Nat) (args : List GenericArg) : Bool :=
  engAndB (Nat.beq (engLen (engArgsLts args)) nLt) (Nat.beq (engLen (engArgsTys args)) nTy)
def cArgsOk (prev : EngCore) (G : Ctx) (D : Delta) (c : FailCode) (nLt nTy : Nat) (args : List GenericArg) (rem : Nat) : KRes :=
  match engArityEq nLt nTy args with | false => engKFail c rem | true => engKSetCode c (engKAll (fun a r => cArgWf prev G D r a) rem args)
def cEqTy (prev : EngCore) (G : Ctx) (D : Delta) (pol : Polarity) (u v : Ty) (rem : Nat) : KRes :=
  engKAnd (prev.subTy G D pol u v rem) fun r1 => prev.subTy G D pol.flip v u r1
def cSubLtVar (G : Ctx) (D : Delta) (v : Variance) (a b : Lt) : Bool :=
  match v with | .bivar => true | .cov => checkLtGe G D a b | .contra => checkLtGe G D b a | .inv => engAndB (checkLtGe G D a b) (checkLtGe G D b a)
def cSubTyVar (prev : EngCore) (G : Ctx) (D : Delta) (pol : Polarity) (v : Variance) (a b : Ty) (rem : Nat) : KRes :=
  match v with | .bivar => engKOk rem | .cov => prev.subTy G D pol a b rem | .contra => prev.subTy G D pol.flip b a rem | .inv => cEqTy prev G D pol a b rem
def cSubArgs (prev : EngCore) (ltV tyV : Nat -> Variance) (G : Ctx) (D : Delta) (pol : Polarity)
    (li ti rem : Nat) : List GenericArg -> List GenericArg -> KRes
  | [] => fun | [] => engKOk rem | _ :: _ => engKFail .subTy rem
  | .lt a :: r1 => fun
    | .lt b :: r2 => engKAnd (engKBool (cSubLtVar G D (ltV li) a b) .outlives rem) fun r => cSubArgs prev ltV tyV G D pol (li + 1) ti r r1 r2
    | [] | .ty _ :: _ | .const _ :: _ => engKFail .subTy rem
  | .ty a :: r1 => fun
    | .ty b :: r2 => engKAnd (cSubTyVar prev G D pol (tyV ti) a b rem) fun r => cSubArgs prev ltV tyV G D pol li (ti + 1) r r1 r2
    | [] | .lt _ :: _ | .const _ :: _ => engKFail .subTy rem
  | .const a :: r1 => fun
    | .const b :: r2 => engKAnd (engKBool (beqConstVal a b) .subTy rem) fun r => cSubArgs prev ltV tyV G D pol li ti r r1 r2
    | [] | .lt _ :: _ | .ty _ :: _ => engKFail .subTy rem
def cSubArgsInv (prev : EngCore) (G : Ctx) (D : Delta) (pol : Polarity) (rem : Nat) (a1 a2 : List GenericArg) : KRes :=
  cSubArgs prev (fun _ => .inv) (fun _ => .inv) G D pol 0 0 rem a1 a2
def cHasAssocEq (eqF : Ty -> Ty -> Nat -> KRes) (qtr aid : Nat) (u2 : Ty) (rem : Nat) : List AssocBinding -> KRes
  | [] => engKFail .traitBound rem
  | .mk d a u1 :: r => match engAndB (Nat.beq d qtr) (Nat.beq a aid) with
    | false => cHasAssocEq eqF qtr aid u2 rem r | true => engKOr (eqF u1 u2 rem) fun r1 => cHasAssocEq eqF qtr aid u2 r1 r
def cInstGuardOk (prev : EngCore) (active : List Pred) (cl : Nat) (G : Ctx) (D : Delta) (bias : Bias) (bd : Binder) (theta : List Lt) (rem : Nat) : KRes :=
  engKAll (fun g r => prev.entails active cl G D bias (openLtPred theta g) r) rem bd.guards
def engMatchImpl (prev : EngCore) (active : List Pred) (inFn : Bool) (G : Ctx) (D : Delta) (bias : Bias)
    (s : Ty) (tr : TraitId) (ta : List GenericArg) (im : ImplDef) (rem : Nat) : EngImplRes :=
  match engAndB (engNotB im.isNeg) (Nat.beq im.traitId tr) with
  | false => .miss rem
  | true =>
    let onL := engItemOnLt im.arityLt; let onT := engItemOnTy im.arityTy
    let h := maArgs onL onT 0 (maTy onL onT 0 ([], []) im.selfTy s) im.targs ta
    let imTys := engBuildSubst h.2 [] (.prim .unit) 0 im.arityTy
    let cf := engSlotCandsExact G h.1 (engLtCandidates G inFn)
    engSearchImplTheta cf (fun imLts r1 =>
      match engAndB (beqTy (substItemTy imLts imTys im.selfTy) s) (beqGenericArgs (substItemArgs imLts imTys im.targs) ta) with
      | false => .miss r1
      | true => let cr := engKAll (fun cl r => prev.entails active 2 G D bias (substItemPred imLts imTys cl) r) r1 im.clauses
        match cr.val with | .t => .hit imLts imTys cr.rem | .f => .miss cr.rem | .unknown => .unk cr.rem) 0 im.arityLt [] rem
def cDynAssocItemBounds (p : Prog) (prev : EngCore) (G : Ctx) (D : Delta)
    (selfDyn : Ty) (qtr : TraitId) (qta : List GenericArg) (aid : AssocId) (rhs : Ty) (rem : Nat) : KRes :=
  match engTrait p qtr with
  | none => engKOk rem
  | some qtd => match engGetOpt qtd.assocs aid with
    | none => engKOk rem
    | some ad => match engAndB (Nat.beq ad.arityLt 0) (Nat.beq ad.arityTy 0) with
      | false => engKOk rem
      | true => engKSetCode .dynVtableUnsat (engKAll (fun ib r =>
          prev.entails [] 2 G D .soundness
            (replaceProjPred selfDyn qtr qta aid rhs (substItemPred (engArgsLts qta) (engTraitSubstTys selfDyn qta) ib)) r) rem ad.itemBounds)
def cDynClauseEnt (prev : EngCore) (G : Ctx) (D : Delta) (cInst : Pred) (rem : Nat) : KRes :=
  match cInst with
  | .forAll cbd cbody =>
    let oe2 := engOpenEnv G D cbd; let cbody' := openLtPred oe2.2.2 cbody
    engKSetCode .dynVtableUnsat (prev.entails [] 2 oe2.1 (oe2.2.1 ++ engExtractRefWfPred cbody') .soundness cbody' rem)
  | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .impossible =>
    engKSetCode .dynVtableUnsat (prev.entails [] 2 G (D ++ engExtractRefWfPred cInst) .soundness cInst rem)
def cDynClause (p : Prog) (prev : EngCore) (G : Ctx) (D : Delta)
    (selfDyn : Ty) (selfIdx : Nat) (supArgs : List GenericArg) (c : Pred) (rem : Nat) : KRes :=
  match c with
  | .projEq (.tvar k) qtr qta aid [] rhs =>
    match Nat.beq k selfIdx with
    | true =>
      let rhsI := substItemTy (engArgsLts supArgs) (engTraitSubstTys selfDyn supArgs) rhs
      let qtaI := substItemArgs (engArgsLts supArgs) (engTraitSubstTys selfDyn supArgs) qta
      engKAnd (engKSetCode .wfDyn (prev.wf G D rhsI rem)) fun r1 =>
        cDynAssocItemBounds p prev G D selfDyn qtr qtaI aid rhsI r1
    | false =>
      let cInst := substItemPred (engArgsLts supArgs) (engTraitSubstTys selfDyn supArgs) c
      engKSetCode .dynVtableUnsat (prev.entails [] 2 G (D ++ engExtractRefWfPred cInst) .soundness cInst rem)
  | .projEq (.tvar _) _ _ _ (_ :: _) _ | .projEq (.prim ..) .. | .projEq (.ref ..) .. | .projEq (.rawPtr ..) ..
  | .projEq (.adt ..) .. | .projEq (.proj ..) .. | .projEq (.dynTrait ..) .. | .projEq (.fnPtr ..) ..
  | .projEq (.opaqueRef ..) .. | .projEq (.closureRef ..) ..
  | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .wf .. | .sized .. | .forAll .. | .impossible =>
    let cInst := substItemPred (engArgsLts supArgs) (engTraitSubstTys selfDyn supArgs) c
    cDynClauseEnt prev G D cInst rem
def cDynVtable (p : Prog) (prev : EngCore) (G : Ctx) (D : Delta)
    (bd : Binder) (trId : TraitId) (ta : List GenericArg) (abinds : List AssocBinding) (l : Lt) (rem : Nat) : KRes :=
  let oe := engOpenEnv G D bd; let ta' := openLtArgs oe.2.2 ta; let ab' := openLtABinds oe.2.2 abinds
  let selfDyn := Ty.dynTrait (.mk .empty trId ta' ab') l
  let sups := engCollectSuperTraits p p.traits.size trId ta'
  engKAnd (engKAll (fun sp r => match engTrait p sp.1 with
    | none => engKOk r
    | some td => engKAll (fun c r1 => cDynClause p prev oe.1 oe.2.1 selfDyn td.arityTy sp.2 c r1) r td.clauses) rem sups) fun r1 =>
  engKAll (fun ab r => match ab with
    | .mk qtr aid u => cDynAssocItemBounds p prev oe.1 oe.2.1 selfDyn qtr (engFindSuperArgs qtr sups) aid u r) r1 ab'
def engWfStep (p : Prog) (prev : EngCore) (G : Ctx) (D : Delta) (t : Ty) (rem : Nat) : KRes :=
  match rem with
  | 0 => engKUnk 0
  | b + 1 => match t with
    | .prim _ => engKOk b
    | .ref l _ inner => engKAnd (engKBool (engLtWf G l) .wfRef b) fun r1 =>
      engKAnd (prev.wf G D inner r1) fun r2 => engKSetCode .wfRef (prev.entails [] 2 G D .soundness (.outlivesTy inner l) r2)
    | .rawPtr _ inner => prev.wf G D inner b
    | .adt id args => match engAdt p id with
      | none => engKFail .unboundItem b
      | some a => engKAnd (cArgsOk prev G D .wfAdt a.arityLt a.arityTy args b) fun r1 =>
        engKAnd (engKAll (fun cl r => prev.entails [] 2 G D .soundness (engInstPred args cl) r) r1 a.clauses) fun r2 =>
          engKSetCode .wfAdt (engKAll (fun ft r => prev.wf G D (engInstTy args ft) r) r2 a.fields)
    | .tvar id => engKBool (memNat id G.freeTys) .unboundItem b
    | .proj s trId ta aid ga => match engTrait p trId with
      | none => engKFail .unboundItem b
      | some tr => match engGetOpt tr.assocs aid with
        | none => engKFail .unboundItem b
        | some ad => engKAnd (cArgsOk prev G D .wfProj tr.arityLt tr.arityTy ta b) fun r1 =>
          engKAnd (cArgsOk prev G D .wfProj ad.arityLt ad.arityTy ga r1) fun r2 =>
          engKAnd (prev.wf G D s r2) fun r3 =>
          engKAnd (prev.entails [] 2 G D .soundness (.traitBound s (.mk .empty trId ta [])) r3) fun r4 =>
            engKSetCode .wfProj (engKAll (fun cl r => prev.entails [] 2 G D .soundness
              (substItemPred (engGatSubstLts ta ga) (engGatSubstTys s ta ga) cl) r) r4 (tr.clauses ++ ad.gatClauses))
    | .dynTrait (.mk bd trId ta abinds) l => match engTrait p trId with
      | none => engKFail .unboundItem b
      | some tr => engKAnd (engKBool (engAndB (engLtWf G l) (engArityEq tr.arityLt tr.arityTy ta)) .wfDyn b) fun r1 =>
        let oe := engOpenEnv G D bd; let st := engLtRep bd.arity .static
        engKAnd (engKAll (fun a r => cArgWf prev oe.1 oe.2.1 r a) r1 (openLtArgs oe.2.2 ta)) fun r2 =>
          engKAnd (engKSetCode .wfDyn (engKAll (fun ab r => match ab with
            | .mk qtr _ u => engKAnd (engKBool (engCheckSupertrait p trId qtr) .wfDyn r) fun ra =>
              engKAnd (prev.wf oe.1 oe.2.1 (openLtTy oe.2.2 u) ra) fun rb =>
                prev.entails [] 2 oe.1 oe.2.1 .soundness (.outlivesTy (openLtTy st u) l) rb) r2 abinds)) fun r3 =>
            cDynVtable p prev G D bd trId ta abinds l r3
    | .fnPtr bd ps ret => let oe := engOpenEnv G D bd
      engKAnd (engKSetCode .wfFn (engKAll (fun pt r => prev.wf oe.1 oe.2.1 pt r) b (openLtTys oe.2.2 ps))) fun r1 =>
        engKSetCode .wfFn (prev.wf oe.1 oe.2.1 (openLtTy oe.2.2 ret) r1)
    | .opaqueRef oid args => match engOpaq p oid with
      | none => engKFail .unboundItem b
      | some o => engKAnd (cArgsOk prev G D .wfOpaque o.arityLt o.arityTy args b) fun r1 =>
        engKAnd (engKAll (fun pt r => prev.entails [] 2 G D .soundness (.traitBound (.opaqueRef oid args) (engInstPTR args pt)) r) r1 o.bounds) fun r2 =>
          engKSetCode .wfOpaque (engKAll (fun lo r => prev.entails [] 2 G D .soundness (.outlivesTy (.opaqueRef oid args) (engInstLt args lo)) r) r2 o.outlives)
    | .closureRef cid args => match engClos p cid with
      | none => engKFail .unboundItem b
      | some k => engKAnd (cArgsOk prev G D .wfClosure k.arityLt k.arityTy args b) fun r1 =>
        engKSetCode .wfClosure (engKAll (fun u r => prev.wf G D (engInstTy args u) r) r1 (k.captures ++ k.sigParams ++ [k.sigRet]))
def engCheckDirectOutlivesTy (G : Ctx) (D : Delta) (t : Ty) (l : Lt) : List Pred -> Bool
  | [] => false
  | .outlivesTy t0 l0 :: r =>
    match engAndB (checkLtGe G D l0 l) (engOrB (beqTy t0 t) (engMemPred (.outlivesTy t l0) (engDecompOutTy l0 t0))) with
    | true => true | false => engCheckDirectOutlivesTy G D t l r
  | .outlivesLt .. :: r | .traitBound .. :: r | .projEq .. :: r | .wf .. :: r | .sized .. :: r | .forAll .. :: r | .impossible :: r =>
    engCheckDirectOutlivesTy G D t l r
def engOutlivesTyStep (p : Prog) (prev : EngCore) (act : List Pred) (cl : Nat) (G : Ctx) (D : Delta) (bias : Bias) (t : Ty) (l : Lt) (rem : Nat) : KRes :=
  match engCheckDirectOutlivesTy G D t l D with
  | true => engKOk rem
  | false => match t with
    | .prim _ => engKBool (checkLtGe G D l l) .outlives rem
    | .ref r _ inner => engKAnd (engKBool (checkLtGe G D r l) .outlives rem) fun r1 => prev.entails act cl G D bias (.outlivesTy inner l) r1
    | .rawPtr _ inner => prev.entails act cl G D bias (.outlivesTy inner l) rem
    | .adt _ args => engKAnd (engKBool (engAllLtGe G D l (engArgsLts args)) .outlives rem) fun r1 =>
      engKAll (fun u r => prev.entails act cl G D bias (.outlivesTy u l) r) r1 (engArgsTys args)
    | .tvar k => engKBool (engAndB (memNat k G.frameTys) (checkLtGe G D .fnBody l)) .outlives rem
    | .proj s _ ta _ ga =>
      let byC := engKAnd (prev.entails act cl G D bias (.outlivesTy s l) rem) fun r1 =>
        engKAnd (engKBool (engAllLtGe G D l (engArgsLts ta ++ engArgsLts ga)) .outlives r1) fun r2 =>
          engKAll (fun u r => prev.entails act cl G D bias (.outlivesTy u l) r) r2 (engArgsTys ta ++ engArgsTys ga)
      engKOr byC fun r1 => match prev.norm [] G D t r1 with
        | .hit u r2 => prev.entails act cl G D bias (.outlivesTy u l) r2 | .miss r2 => engKFail .outlives r2 | .unk r2 => engKUnk r2
    | .dynTrait _ lObj => engKBool (checkLtGe G D lObj l) .outlives rem
    | .fnPtr (.mk k _) ps ret => let st := engLtRep k .static
      engKAll (fun u r => prev.entails act cl G D bias (.outlivesTy (openLtTy st u) l) r) rem (ret :: ps)
    | .opaqueRef oid args => match engOpaq p oid with
      | none => engKFail .unboundItem rem
      | some o => engKOr (engKAny .outlives (fun lo r => engKBool (checkLtGe G D (engInstLt args lo) l) .outlives r) rem o.outlives) fun r1 =>
        engKAnd (engKBool (engAllLtGe G D l (engSelectIdx o.useLt (engArgsLts args))) .outlives r1) fun r2 =>
          engKAll (fun u r => prev.entails act cl G D bias (.outlivesTy u l) r) r2 (engSelectIdx o.useTy (engArgsTys args))
    | .closureRef cid args => match engClos p cid with
      | none => engKFail .unboundItem rem
      | some k => engKAll (fun u r => prev.entails act cl G D bias (.outlivesTy (engInstTy args u) l) r) rem (k.captures ++ k.sigParams ++ [k.sigRet])
def engFindAbExact (qtr aid : Nat) (u2 : Ty) : List AssocBinding -> Bool
  | [] => false
  | .mk d a u1 :: r => match engAndB (Nat.beq d qtr) (engAndB (Nat.beq a aid) (beqTy u1 u2)) with | true => true | false => engFindAbExact qtr aid u2 r
def engMatchAbExact (pool : List AssocBinding) : List AssocBinding -> Bool
  | [] => true | .mk qtr aid u2 :: r => engAndB (engFindAbExact qtr aid u2 pool) (engMatchAbExact pool r)
def engFindTB (s : Ty) (tr : TraitId) (ta : List GenericArg) (ab : List AssocBinding) : List Pred -> Bool
  | [] => false
  | .traitBound s0 (.mk (.mk 0 []) tr0 ta0 ab0) :: r =>
    match engAndB (Nat.beq tr0 tr) (engAndB (beqTy s0 s) (engAndB (beqGenericArgs ta0 ta) (engMatchAbExact ab0 ab))) with
    | true => true | false => engFindTB s tr ta ab r
  | .traitBound _ (.mk (.mk 0 (_ :: _)) _ _ _) :: r | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _) :: r
  | .outlivesLt .. :: r | .outlivesTy .. :: r | .projEq .. :: r | .wf .. :: r | .sized .. :: r | .forAll .. :: r | .impossible :: r => engFindTB s tr ta ab r
def engCheckImplAb (res : EngResolver) (id : Nat) (s : Ty) (ta : List GenericArg) (im : ImplDef) (imLts : List Lt) (imTys : List Ty) : List AssocBinding -> Bool
  | [] => true
  | .mk _ aid u2 :: r => match engFindImplAssoc aid im.abinds with
    | none => false
    | some iab => match engAndB (beqTy (substItemTy imLts imTys iab.rhs) u2) (engOptSome (res.assocOf id s ta aid [])) with
      | true => engCheckImplAb res id s ta im imLts imTys r | false => false
def engCollectAb (tr aid : Nat) : List AssocBinding -> List Ty
  | [] => [] | .mk d a u :: r => match engAndB (Nat.beq d tr) (Nat.beq a aid) with | true => u :: engCollectAb tr aid r | false => engCollectAb tr aid r
def engFindProjEqIn (s : Ty) (tr : TraitId) (ta : List GenericArg) (aid : AssocId) (ga : List GenericArg) : List Pred -> List Ty
  | [] => []
  | .projEq s0 tr0 ta0 aid0 ga0 rhs :: r =>
    let rest := engFindProjEqIn s tr ta aid ga r
    match engAndB (Nat.beq tr0 tr) (engAndB (Nat.beq aid0 aid) (engAndB (beqTy s0 s) (engAndB (beqGenericArgs ta0 ta) (beqGenericArgs ga0 ga)))) with
    | true => rhs :: rest | false => rest
  | .traitBound s0 (.mk (.mk 0 []) tr0 ta0 ab0) :: r =>
    let rest := engFindProjEqIn s tr ta aid ga r
    match ga with
    | [] => match engAndB (Nat.beq tr0 tr) (engAndB (beqTy s0 s) (beqGenericArgs ta0 ta)) with | true => engCollectAb tr aid ab0 ++ rest | false => rest
    | _ :: _ => rest
  | .traitBound _ (.mk (.mk 0 (_ :: _)) _ _ _) :: r | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _) :: r
  | .outlivesLt .. :: r | .outlivesTy .. :: r | .wf .. :: r | .sized .. :: r | .forAll .. :: r | .impossible :: r => engFindProjEqIn s tr ta aid ga r
def engTryInstOne (prev : EngCore) (act : List Pred) (cl : Nat) (G : Ctx) (D : Delta) (bias : Bias)
    (bd : Binder) (inst : Pred) (th : List Lt) (q : Pred) (c : FailCode) (rem : Nat) : KRes :=
  match engMemPred inst D with
  | true => engKFail c rem
  | false => engKAnd (cInstGuardOk prev act 0 G D bias bd th rem) fun r2 =>
    engKAnd (engKAll (fun g r => prev.entails act 0 G D bias g r) r2 (engExtractRefWfPred inst)) fun r3 =>
      prev.entails [] cl G (inst :: D) bias q r3
def engInstDirect (prev : EngCore) (act : List Pred) (cl : Nat) (G : Ctx) (D : Delta) (bias : Bias) (q : Pred) (rem : Nat) : List Pred -> KRes
  | [] => engKFail (engPredCode q) rem
  | .forAll bd body :: rest =>
    let r1 := match Nat.beq (engPredTag body) (engPredTag q) with
      | false => engKFail (engPredCode q) rem
      | true =>
        let h := maPred (engBvarOnLt bd.arity) engBvarNoTy 0 [] body q
        let th := engBuildSubst h [] .static 0 bd.arity
        match engAllLtWf G th with
        | false => engKFail (engPredCode q) rem
        | true => engTryInstOne prev act cl G D bias bd (openLtPred th body) th q .outlives rem
    engKOr r1 fun rb => engInstDirect prev act cl G D bias q rb rest
  | .traitBound s (.mk bd tr ta ab) :: rest =>
    let r1 := match engOrB (engIsEmptyBinder bd) (engNotB (Nat.beq (engPredTag q) 2)) with
      | true => engKFail .traitBound rem
      | false =>
        let h := maPred (engBvarOnLt bd.arity) engBvarNoTy 0 [] (.traitBound s (.mk .empty tr ta ab)) q
        let th := engBuildSubst h [] .static 0 bd.arity
        match engAllLtWf G th with
        | false => engKFail .traitBound rem
        | true => engTryInstOne prev act cl G D bias bd (.traitBound s (.mk .empty tr (openLtArgs th ta) (openLtABinds th ab))) th q .traitBound rem
    engKOr r1 fun rb => engInstDirect prev act cl G D bias q rb rest
  | .outlivesLt .. :: r | .outlivesTy .. :: r | .projEq .. :: r | .wf .. :: r | .sized .. :: r | .impossible :: r =>
    engInstDirect prev act cl G D bias q rem r
def engCappedSearch (c : FailCode) (cap rem : Nat) (f : Nat -> KRes) : KRes :=
  let sub := engNatMin rem cap; let left := Nat.sub rem sub; let sr := f sub
  match sr.val with
  | .t | .f => { sr with rem := left + sr.rem }
  | .unknown => match left with | 0 => sr | _ + 1 => engKFail c (left + sr.rem)
def engInstChain (prev : EngCore) (act : List Pred) (cl' : Nat) (inFn : Bool) (G : Ctx) (D : Delta) (bias : Bias) (q : Pred) (rem : Nat) : List Pred -> KRes
  | [] => engKFail (engPredCode q) rem
  | .forAll bd body :: rest =>
    let h := maPred (engBvarOnLt bd.arity) engBvarNoTy 0 [] body q
    let t1 := engCappedSearch .outlives 128 rem fun sb =>
      engSearchTheta G .outlives h (engLtCandidates G inFn) (fun th r1 =>
        engTryInstOne prev act cl' G D bias bd (openLtPred th body) th q .outlives r1) 0 bd.arity [] sb
    engKOr t1 fun rb => engInstChain prev act cl' inFn G D bias q rb rest
  | .traitBound s (.mk bd tr ta ab) :: rest => match engIsEmptyBinder bd with
    | true => engInstChain prev act cl' inFn G D bias q rem rest
    | false =>
      let h := maPred (engBvarOnLt bd.arity) engBvarNoTy 0 [] (.traitBound s (.mk .empty tr ta ab)) q
      let t1 := engCappedSearch .traitBound 128 rem fun sb =>
        engSearchTheta G .traitBound h (engLtCandidates G inFn) (fun th r1 =>
          engTryInstOne prev act cl' G D bias bd (.traitBound s (.mk .empty tr (openLtArgs th ta) (openLtABinds th ab))) th q .traitBound r1) 0 bd.arity [] sb
      engKOr t1 fun rb => engInstChain prev act cl' inFn G D bias q rb rest
  | .outlivesLt .. :: r | .outlivesTy .. :: r | .projEq .. :: r | .wf .. :: r | .sized .. :: r | .impossible :: r =>
    engInstChain prev act cl' inFn G D bias q rem r
def cInstPreds (prev : EngCore) (act : List Pred) (cl : Nat) (inFn : Bool) (G : Ctx) (D : Delta) (bias : Bias) (q : Pred) (rem : Nat) : KRes :=
  engKOr (engInstDirect prev act cl G D bias q rem D) fun r1 =>
    match cl with | 0 => engKFail (engPredCode q) r1 | cl' + 1 => engInstChain prev act cl' inFn G D bias q r1 D
def engEntailsCoreStep (p : Prog) (res : EngResolver) (depth : Nat) (inFn : Bool) (prev : EngCore)
    (act : List Pred) (cl : Nat) (G : Ctx) (D : Delta) (bias : Bias) (q : Pred) (b : Nat) : KRes :=
  match q with
  | .outlivesLt a c => engKBool (checkLtGe G D a c) .outlives b
  | .outlivesTy t l => engOutlivesTyStep p prev act cl G D bias t l b
  | .traitBound s (.mk bd tr ta ab) => match engIsEmptyBinder bd with
    | false => let oe := engOpenEnv G D bd
      prev.entails [] cl oe.1 oe.2.1 bias (.traitBound s (.mk .empty tr (openLtArgs oe.2.2 ta) (openLtABinds oe.2.2 ab))) b
    | true =>
      let seeded := engSeedOpaqueBounds p s D
      let el := match Nat.beq (engLen seeded) (engLen D) with
        | true => (D, (true, b)) | false => engElabTraits p (engNatMax depth (p.traits.size + 1)) b seeded
      let D' := el.1; let sat := el.2.1; let r0 := el.2.2
      let byDyn : Bool := match s with
        | .dynTrait (.mk (.mk 0 []) tr1 ta1 ab1) _ =>
          engAndB (Nat.beq tr1 tr) (engAndB (beqGenericArgs ta1 ta) (engMatchAbExact (ab1 ++ engSuperAssocEqs p p.traits.size tr1 ta1) ab))
        | .dynTrait (.mk (.mk 0 (_ :: _)) _ _ _) _ | .dynTrait (.mk (.mk (_ + 1) _) _ _ _) _
        | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
      match engOrB (engFindTB s tr ta ab D') byDyn with
      | true => engKOk r0
      | false =>
        let byImpl := match res.resolve G D' bias s tr ta with
          | none => engKFail .traitBound r0
          | some imIdx => match engImpl p imIdx with
            | none => engKFail .traitBound r0
            | some im => match engMatchImpl prev act inFn G D' bias s tr ta im r0 with
              | .hit imLts imTys r1 => engKBool (engCheckImplAb res imIdx s ta im imLts imTys ab) .traitBound r1
              | .miss r1 => engKFail .traitBound r1 | .unk r1 => engKUnk r1
        engKOr byImpl fun r1 =>
          let after := match Nat.beq (engLen D') (engLen D) with
            | true => engKFail .traitBound r1 | false => cInstPreds prev act cl inFn G D' bias q r1
          match after.val with
          | .t | .unknown => after | .f => match sat with | true => engKSetCode .traitBound after | false => engKUnk after.rem
  | .projEq s tr ta aid ga rhs => match engMemTy rhs (engFindProjEqIn s tr ta aid ga D) with
    | true => engKOk b | false => match prev.norm [] G D (.proj s tr ta aid ga) b with
      | .hit u r1 => engKBool (beqTy u rhs) .norm r1 | .miss r1 => engKFail .norm r1 | .unk r1 => engKUnk r1
  | .wf t => prev.wf G D t b
  | .sized t => match engMemPred (.sized t) D with
    | true => engKOk b | false => match t with
      | .prim .i32 | .prim .bool | .prim .unit | .ref .. | .rawPtr .. | .fnPtr .. => engKOk b
      | .adt id args => match engAdt p id with
        | none => engKFail .unboundItem b | some a => engKAll (fun ft r => prev.entails act cl G D bias (.sized (engInstTy args ft)) r) b a.fields
      | .closureRef cid args => match engClos p cid with
        | none => engKFail .unboundItem b | some k => engKAll (fun u r => prev.entails act cl G D bias (.sized (engInstTy args u)) r) b k.captures
      | .prim .str | .tvar .. | .proj .. | .dynTrait .. | .opaqueRef .. => engKFail .subTy b
  | .forAll bd body => let oe := engOpenEnv G D bd; prev.entails [] cl oe.1 oe.2.1 bias (openLtPred oe.2.2 body) b
  | .impossible => engKFail .vacuousAssumption b
def engEntailsStep (p : Prog) (res : EngResolver) (depth : Nat) (inFn : Bool) (prev : EngCore)
    (active : List Pred) (cl : Nat) (G : Ctx) (D : Delta) (bias : Bias) (q : Pred) (rem : Nat) : KRes :=
  match rem with
  | 0 => engKUnk 0
  | b + 1 => match q with
    | .impossible => engKFail .vacuousAssumption b
    | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .forAll .. =>
      match engMemPred q active with
      | true => engKFail (engPredCode q) b
      | false =>
        let el := match active with
          | [] => engElabTraits p (engNatMax depth (p.traits.size + 1)) b D
          | _ :: _ => (D, (true, b))
        let D' := el.1; let sat := el.2.1; let r0 := el.2.2; let act' := q :: active
        let resK := engKOr (engEntailsCoreStep p res depth inFn prev act' cl G D' bias q r0) fun r1 =>
          cInstPreds prev act' cl inFn G D' bias q r1
        match resK.val with | .t | .unknown => resK | .f => match sat with | true => resK | false => engKUnk resK.rem
def engFindGuardedProjEq (prev : EngCore) (inFn : Bool) (G : Ctx) (D : Delta)
    (s : Ty) (tr aid : Nat) (ta ga : List GenericArg) (rem : Nat) : List Pred -> NormRes
  | [] => .miss rem
  | .forAll bd (.projEq s0 tr0 ta0 aid0 ga0 rhs0) :: rest =>
    match engAndB (Nat.beq tr0 tr) (Nat.beq aid0 aid) with
    | false => engFindGuardedProjEq prev inFn G D s tr aid ta ga rem rest
    | true =>
      let onL := engBvarOnLt bd.arity
      let h := maArgs onL engBvarNoTy 0 (maArgs onL engBvarNoTy 0 (maTy onL engBvarNoTy 0 [] s0 s) ta0 ta) ga0 ga
      let tf (th : List Lt) (r1 : Nat) : NormRes :=
        match engAndB (beqTy (openLtTy th s0) s) (engAndB (beqGenericArgs (openLtArgs th ta0) ta) (beqGenericArgs (openLtArgs th ga0) ga)) with
        | false => .miss r1
        | true => let gr := engKAnd (cInstGuardOk prev [] 2 G D .soundness bd th r1) fun r2 =>
            engKAll (fun g r => prev.entails [] 2 G D .soundness g r) r2 (engExtractRefWfPred (openLtPred th (.projEq s0 tr0 ta0 aid0 ga0 rhs0)))
          match gr.val with | .t => .hit (openLtTy th rhs0) gr.rem | .f => .miss gr.rem | .unknown => .unk gr.rem
      match engSearchNormTheta G h (engLtCandidates G inFn) tf 0 bd.arity [] rem with
      | .hit u r1 => .hit u r1 | .miss r1 => engFindGuardedProjEq prev inFn G D s tr aid ta ga r1 rest | .unk r1 => .unk r1
  | .forAll _ (.outlivesLt ..) :: r | .forAll _ (.outlivesTy ..) :: r | .forAll _ (.traitBound ..) :: r
  | .forAll _ (.wf ..) :: r | .forAll _ (.sized ..) :: r | .forAll _ (.forAll ..) :: r | .forAll _ .impossible :: r
  | .outlivesLt .. :: r | .outlivesTy .. :: r | .traitBound .. :: r | .projEq .. :: r
  | .wf .. :: r | .sized .. :: r | .impossible :: r => engFindGuardedProjEq prev inFn G D s tr aid ta ga rem r
def engNormDeep (prev : EngCore) (actN : List Ty) (G : Ctx) (D : Delta) (u : Ty) (rem : Nat) : NormRes :=
  match engTyHasProj u with
  | false => .hit u rem
  | true => match prev.norm actN G D u rem with | .hit v r1 => .hit v r1 | .miss r1 | .unk r1 => .hit u r1
def engNormStep (p : Prog) (res : EngResolver) (depth : Nat) (inFn : Bool) (prev : EngCore) (actN : List Ty) (G : Ctx) (D : Delta) (t : Ty) (rem : Nat) : NormRes :=
  match rem with
  | 0 => .unk 0
  | b + 1 => match engMemTy t actN with
    | true => .miss b
    | false =>
      let actN' := t :: actN
      match t with
      | .proj s tr ta aid ga =>
        let inner : NormRes := match engTyHasProj s with
          | false => .miss b | true => match prev.norm actN' G D s b with
            | .hit s' r1 => match beqTy s s' with | true => .miss r1 | false => prev.norm actN' G D (.proj s' tr ta aid ga) r1
            | .miss r1 => .miss r1 | .unk r1 => .unk r1
        match inner with
        | .hit u r1 => engNormDeep prev actN' G D u r1 | .unk r1 => .unk r1
        | .miss r1 => let wr := prev.wf G D t r1; match wr.val with
          | .unknown => .unk wr.rem | .f => .miss wr.rem
          | .t =>
            let byImpl : NormRes := match res.resolve G D .soundness s tr ta with
              | none => .miss wr.rem
              | some id => match res.assocOwner id aid s ta with
                | none => .miss wr.rem
                | some imIdx => match engImpl p imIdx with
                  | none => .miss wr.rem
                  | some im => match engFindImplAssoc aid im.abinds with
                    | none => .miss wr.rem
                    | some iab => match engOptSome (res.assocOf id s ta aid ga) with
                      | false => .miss wr.rem
                      | true => match engMatchImpl prev [] inFn G D .soundness s tr ta im wr.rem with
                        | .hit imLts imTys r2 => .hit (substItemTy (imLts ++ engArgsLts ga) (imTys ++ engArgsTys ga) iab.rhs) r2
                        | .miss r2 => .miss r2 | .unk r2 => .unk r2
            match byImpl with
            | .hit rhs r2 => engNormDeep prev actN' G D rhs r2
            | .unk r2 => .unk r2
            | .miss r2 =>
              let byDyn : Option Ty := match ga with
                | _ :: _ => none
                | [] => match s with
                  | .dynTrait (.mk (.mk 0 []) tr1 ta1 ab1) _ =>
                    match engAndB (Nat.beq tr1 tr) (beqGenericArgs ta1 ta) with
                    | false => none
                    | true => match engCollectAb tr aid (ab1 ++ engSuperAssocEqs p p.traits.size tr1 ta1) with
                      | [] => none | rhs :: _ => some rhs
                  | .dynTrait (.mk (.mk 0 (_ :: _)) _ _ _) _ | .dynTrait (.mk (.mk (_ + 1) _) _ _ _) _
                  | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
              match byDyn with
              | some rhs => engNormDeep prev actN' G D rhs r2
              | none => match engFindProjEqIn s tr ta aid ga D with
              | rhs :: _ => engNormDeep prev actN' G D rhs r2
              | [] =>
                let el := engElabTraits p (engNatMax depth (p.traits.size + 1)) r2 D
                let D' := el.1; let sat := el.2.1; let r2' := el.2.2
                let nr := match engFindProjEqIn s tr ta aid ga D' with
                  | rhs :: _ => engNormDeep prev actN' G D rhs r2'
                  | [] => match engFindGuardedProjEq prev inFn G D' s tr aid ta ga r2' D' with
                    | .hit rhs r3 => engNormDeep prev actN' G D rhs r3 | .miss r3 => .miss r3 | .unk r3 => .unk r3
                match nr with | .hit .. | .unk .. => nr | .miss r3 => match sat with | true => .miss r3 | false => .unk r3
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => .miss b
def engSubViaNormL (prev : EngCore) (G : Ctx) (D : Delta) (pol : Polarity) (t1 t2 : Ty) (rem : Nat) : KRes :=
  match prev.norm [] G D t1 rem with | .hit u1 r1 => prev.subTy G D pol u1 t2 r1 | .miss r1 => engKFail .subTy r1 | .unk r1 => engKUnk r1
def engSubViaNormR (prev : EngCore) (G : Ctx) (D : Delta) (pol : Polarity) (t1 t2 : Ty) (rem : Nat) : KRes :=
  match prev.norm [] G D t2 rem with | .hit u2 r1 => prev.subTy G D pol t1 u2 r1 | .miss r1 => engKFail .subTy r1 | .unk r1 => engKUnk r1
def engSubTyStep (p : Prog) (vtbl : AdtVarTable) (inFn : Bool) (prev : EngCore)
    (G : Ctx) (D : Delta) (pol : Polarity) (t1 t2 : Ty) (rem : Nat) : KRes :=
  match rem with
  | 0 => engKUnk 0
  | b + 1 => match engIsProj t1 with
    | true => match engIsProj t2 with
      | false => engSubViaNormL prev G D pol t1 t2 b
      | true =>
        let byRefl := match beqTy t1 t2 with
          | false => engKFail .subTy b
          | true => engKAnd (engKSetCode .wfProj (prev.wf G D t1 b)) fun r1 => engKSetCode .wfProj (prev.wf G D t2 r1)
        engKOr byRefl fun r1 => engKOr (engSubViaNormL prev G D pol t1 t2 r1) fun r2 => engSubViaNormR prev G D pol t1 t2 r2
    | false => match engIsProj t2 with
      | true => engSubViaNormR prev G D pol t1 t2 b
      | false => match t1 with
        | .prim a => match t2 with | .prim c => engKBool (beqPrim a c) .subTy b | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => engKFail .subTy b
        | .tvar a => match t2 with | .tvar c => engKBool (Nat.beq a c) .subTy b | .prim .. | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => engKFail .subTy b
        | .ref l1 m1 u1 => match t2 with
          | .ref l2 m2 u2 => engKAnd (engKBool (beqMut m1 m2) .subTy b) fun r1 =>
            engKAnd (engKBool (checkLtGe G D l1 l2) .outlives r1) fun r2 =>
              match m1 with | .imm => prev.subTy G D pol u1 u2 r2 | .mut => cEqTy prev G D pol u1 u2 r2
          | .prim .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => engKFail .subTy b
        | .rawPtr m1 u1 => match t2 with
          | .rawPtr m2 u2 => engKAnd (engKBool (beqMut m1 m2) .subTy b) fun r1 =>
            match m1 with | .imm => prev.subTy G D pol u1 u2 r1 | .mut => cEqTy prev G D pol u1 u2 r1
          | .prim .. | .ref .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => engKFail .subTy b
        | .adt i1 a1 => match t2 with
          | .adt i2 a2 => engKAnd (engKBool (Nat.beq i1 i2) .subTy b) fun r1 =>
            cSubArgs prev (adtLtVariance vtbl i1) (adtTyVariance vtbl i1) G D pol 0 0 r1 a1 a2
          | .prim .. | .ref .. | .rawPtr .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => engKFail .subTy b
        | .dynTrait (.mk b1 tr1 a1 ab1) l1 => match t2 with
          | .dynTrait (.mk b2 tr2 a2 ab2) l2 =>
            engKAnd (engKBool (checkLtGe G D l1 l2) .outlives b) fun r1 =>
            engKAnd (engKBool (engCheckSupertrait p tr1 tr2) .subTy r1) fun r2 =>
            engKAnd (prev.wf G D t1 r2) fun r3 => engKAnd (prev.wf G D t2 r3) fun r4 =>
              let oe := engOpenEnv G D b2; let oa2 := openLtArgs oe.2.2 a2; let oab2 := openLtABinds oe.2.2 ab2
              let onL := engBvarOnLt b1.arity
              let h0 := match Nat.beq tr1 tr2 with | true => maArgs onL engBvarNoTy 0 [] a1 oa2 | false => []
              let h := maAB onL engBvarNoTy 0 h0 ab1 oab2
              engSearchTheta oe.1 .subTy h (engLtCandidates oe.1 inFn) (fun th ra =>
                engKAnd (cInstGuardOk prev [] 2 oe.1 oe.2.1 .soundness b1 th ra) fun rb =>
                  let oa1 := openLtArgs th a1
                  let aOk := match Nat.beq tr1 tr2 with | true => cSubArgsInv prev oe.1 oe.2.1 pol rb oa1 oa2 | false => engKOk rb
                  engKAnd aOk fun rc =>
                    let pool := openLtABinds th ab1 ++ engSuperAssocEqs p p.traits.size tr1 oa1
                    engKAll (fun ab rd => match ab with | .mk qtr aid u2 => cHasAssocEq (cEqTy prev oe.1 oe.2.1 pol) qtr aid u2 rd pool) rc oab2) 0 b1.arity [] r4
          | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => engKFail .subTy b
        | .fnPtr b1 ps1 r1T => match t2 with
          | .fnPtr b2 ps2 r2T => match Nat.beq (engLen ps1) (engLen ps2) with
            | false => engKFail .subTy b
            | true => let oe := engOpenEnv G D b2; let ops2 := openLtTys oe.2.2 ps2; let or2 := openLtTy oe.2.2 r2T
              let onL := engBvarOnLt b1.arity
              let h := maTy onL engBvarNoTy 0 (maTys onL engBvarNoTy 0 [] ps1 ops2) r1T or2
              engSearchTheta oe.1 .subTy h (engLtCandidates oe.1 inFn) (fun th ra =>
                engKAnd (cInstGuardOk prev [] 2 oe.1 oe.2.1 .soundness b1 th ra) fun rb =>
                engKAnd (engKAll2 .subTy (fun p2 p1 rc => prev.subTy oe.1 oe.2.1 pol.flip p2 p1 rc) rb ops2 (openLtTys th ps1)) fun rd =>
                  prev.subTy oe.1 oe.2.1 pol (openLtTy th r1T) or2 rd) 0 b1.arity [] b
          | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .opaqueRef .. | .closureRef .. => engKFail .subTy b
        | .opaqueRef i1 a1 => match t2 with
          | .opaqueRef i2 a2 => engKAnd (engKBool (Nat.beq i1 i2) .subTy b) fun r1 =>
            engKAnd (prev.wf G D t1 r1) fun r2 => engKAnd (prev.wf G D t2 r2) fun r3 => cSubArgsInv prev G D pol r3 a1 a2
          | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .closureRef .. => engKFail .subTy b
        | .closureRef i1 a1 => match t2 with
          | .closureRef i2 a2 => engKAnd (engKBool (Nat.beq i1 i2) .subTy b) fun r1 => cSubArgsInv prev G D pol r1 a1 a2
          | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. => engKFail .subTy b
        | .proj .. => engKFail .subTy b
def engCoreLoopWith (p : Prog) (res : EngResolver) (vtbl : AdtVarTable) (inFn : Bool) : Nat -> EngCore
  | 0 => engCoreEmpty
  | d + 1 => let prev := engCoreLoopWith p res vtbl inFn d
    { wf := engWfStep p prev, entails := engEntailsStep p res d inFn prev,
      subTy := engSubTyStep p vtbl inFn prev, norm := engNormStep p res d inFn prev }
def engCoreLoop (p : Prog) (vtbl : AdtVarTable) (inFn : Bool) (d : Nat) : EngCore :=
  engCoreLoopWith p (defaultResolver p) vtbl inFn d
def engMkCore (p : Prog) (inFn : Bool) (depth : Nat) : EngCore := engCoreLoop p (computeAdtVariances p true) inFn depth
def checkWf (fuel : Nat) (p : Prog) (G : Ctx) (D : Delta) (t : Ty) : KRes :=
  match fuel with | 0 => engKUnk 0 | f + 1 => (engMkCore p false (engNatMin (f + 1) 256)).wf G D t (f + 1)
def checkEntails (fuel : Nat) (p : Prog) (G : Ctx) (D : Delta) (bias : Bias) (q : Pred) : KRes :=
  match fuel with | 0 => engKUnk 0 | f + 1 => (engMkCore p false (engNatMin (f + 1) 256)).entails [] 2 G D bias q (f + 1)
def checkSubTy (fuel : Nat) (p : Prog) (G : Ctx) (D : Delta) (pol : Polarity) (t1 t2 : Ty) : KRes :=
  match fuel with | 0 => engKUnk 0 | f + 1 => (engMkCore p false (engNatMin (f + 1) 256)).subTy G D pol t1 t2 (f + 1)
def checkNorm (fuel : Nat) (p : Prog) (G : Ctx) (D : Delta) (t : Ty) : NormRes :=
  match fuel with | 0 => .unk 0 | f + 1 => (engMkCore p false (engNatMin (f + 1) 256)).norm [] G D t (f + 1)

/- 7. Erased-header coherence (Robinson unification + occurs check + V101-BUG-01) -/
section
variable (arity off rigOff : Nat)
mutual
  def engShiftEArg : ErasedArg -> ErasedArg | .ty t => .ty (engShiftETy t) | .const c => .const c
  def engShiftEArgs : List ErasedArg -> List ErasedArg | [] => [] | a :: r => engShiftEArg a :: engShiftEArgs r
  def engShiftEAb : List ErasedAbind -> List ErasedAbind | [] => [] | (d, (a, t)) :: r => (d, (a, engShiftETy t)) :: engShiftEAb r
  def engShiftETy : ErasedTy -> ErasedTy
    | .prim p => .prim p | .ref m t => .ref m (engShiftETy t) | .rawPtr m t => .rawPtr m (engShiftETy t)
    | .adt id xs => .adt id (engShiftEArgs xs)
    | .tvar i => .tvar (match Nat.blt i arity with | true => off + i | false => rigOff + i)
    | .proj s tr ta a ga => .proj (engShiftETy s) tr (engShiftEArgs ta) a (engShiftEArgs ga)
    | .dynTrait tr ta ab => .dynTrait tr (engShiftEArgs ta) (engShiftEAb ab)
    | .fnPtr ps r => .fnPtr (engShiftETys ps) (engShiftETy r)
    | .opaqueRef id xs => .opaqueRef id (engShiftEArgs xs) | .closureRef id xs => .closureRef id (engShiftEArgs xs)
  def engShiftETys : List ErasedTy -> List ErasedTy | [] => [] | t :: r => engShiftETy t :: engShiftETys r
end
end
def engWalkETy (env : List (Prod Nat ErasedTy)) : Nat -> ErasedTy -> ErasedTy
  | 0, t => t
  | d + 1, t => match t with
    | .tvar v => match engAssocGet env v with | some u => engWalkETy env d u | none => t
    | .prim .. | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => t
def engOccursETy (v : Nat) (env : List (Prod Nat ErasedTy)) : Nat -> ErasedTy -> K3
  | 0, _ => .unknown
  | d + 1, t =>
    let recF := engOccursETy v env d
    let argF : ErasedArg -> K3 | .const _ => .f | .ty u => recF u
    let abF : ErasedAbind -> K3 | (_, (_, u)) => recF u
    match engWalkETy env (d + 1) t with
    | .tvar w => match Nat.beq v w with | true => .t | false => .f
    | .prim _ => .f | .ref _ u | .rawPtr _ u => recF u
    | .adt _ xs | .opaqueRef _ xs | .closureRef _ xs => engAnyK3 argF xs
    | .proj s _ ta _ ga => K3.or (recF s) (K3.or (engAnyK3 argF ta) (engAnyK3 argF ga))
    | .dynTrait _ ta ab => K3.or (engAnyK3 argF ta) (engAnyK3 abF ab)
    | .fnPtr ps r => K3.or (engAnyK3 recF ps) (recF r)
abbrev EngEWork := List (Prod ErasedTy ErasedTy)
def engZipEArgs (acc : EngEWork) : List ErasedArg -> List ErasedArg -> Option EngEWork
  | [] => fun | [] => some acc | _ :: _ => none
  | .ty a :: r1 => fun | .ty b :: r2 => engZipEArgs ((a, b) :: acc) r1 r2 | [] | .const _ :: _ => none
  | .const a :: r1 => fun | .const b :: r2 => (match beqConstVal a b with | true => engZipEArgs acc r1 r2 | false => none) | [] | .ty _ :: _ => none
def engZipEAb (acc : EngEWork) : List ErasedAbind -> List ErasedAbind -> Option EngEWork
  | [] => fun | [] => some acc | _ :: _ => none
  | (d1, (a1, t1)) :: r1 => fun | (d2, (a2, t2)) :: r2 => (match engAndB (Nat.beq d1 d2) (Nat.beq a1 a2) with | true => engZipEAb ((t1, t2) :: acc) r1 r2 | false => none) | [] => none
def engZipETys (acc : EngEWork) : List ErasedTy -> List ErasedTy -> Option EngEWork
  | [] => (fun | [] => some acc | _ :: _ => none)
  | a :: r1 => fun | b :: r2 => engZipETys ((a, b) :: acc) r1 r2 | [] => none
def engPeelETy (rest : EngEWork) : ErasedTy -> ErasedTy -> Option EngEWork
  | .prim p1 => fun | .prim p2 => (match beqPrim p1 p2 with | true => some rest | false => none) | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
  | .ref m1 t1 => fun | .ref m2 t2 => (match beqMut m1 m2 with | true => some ((t1, t2) :: rest) | false => none) | .prim .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
  | .rawPtr m1 t1 => fun | .rawPtr m2 t2 => (match beqMut m1 m2 with | true => some ((t1, t2) :: rest) | false => none) | .prim .. | .ref .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
  | .adt i1 x1 => fun | .adt i2 x2 => (match Nat.beq i1 i2 with | true => engZipEArgs rest x1 x2 | false => none) | .prim .. | .ref .. | .rawPtr .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
  | .proj s1 tr1 ta1 a1 ga1 => fun
    | .proj s2 tr2 ta2 a2 ga2 => (match engAndB (Nat.beq tr1 tr2) (Nat.beq a1 a2) with | false => none | true => match engZipEArgs ((s1, s2) :: rest) ta1 ta2 with | some w => engZipEArgs w ga1 ga2 | none => none)
    | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
  | .dynTrait tr1 ta1 ab1 => fun
    | .dynTrait tr2 ta2 ab2 => (match Nat.beq tr1 tr2 with | false => none | true => match engZipEArgs rest ta1 ta2 with | some w => engZipEAb w ab1 ab2 | none => none)
    | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
  | .fnPtr ps1 r1 => fun | .fnPtr ps2 r2 => engZipETys ((r1, r2) :: rest) ps1 ps2 | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .opaqueRef .. | .closureRef .. => none
  | .opaqueRef i1 x1 => fun | .opaqueRef i2 x2 => (match Nat.beq i1 i2 with | true => engZipEArgs rest x1 x2 | false => none) | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .closureRef .. => none
  | .closureRef i1 x1 => fun | .closureRef i2 x2 => (match Nat.beq i1 i2 with | true => engZipEArgs rest x1 x2 | false => none) | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. => none
  | .tvar _ => fun | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
def engAsETvar : ErasedTy -> Option Nat
  | .tvar v => some v | .prim .. | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none
def engBindVar (maxFlex d v : Nat) (rhs : ErasedTy) (env : List (Prod Nat ErasedTy))
    (rem : Nat) (k : List (Prod Nat ErasedTy) -> KRes) : KRes :=
  match Nat.blt v maxFlex with
  | false => engKFail .coherenceOverlap rem
  | true => match engOccursETy v env d rhs with | .t => engKFail .coherenceOverlap rem | .unknown => engKUnk rem | .f => k ((v, rhs) :: env)
def engUnifyWork (maxFlex d rem : Nat) (work : EngEWork) (env : List (Prod Nat ErasedTy)) : KRes :=
  match d with
  | 0 => engKUnk rem
  | d' + 1 => match rem with
    | 0 => engKUnk 0
    | b + 1 => match work with
      | [] => engKOk b
      | (a0, b0) :: rest =>
        let a := engWalkETy env d a0; let c := engWalkETy env d b0
        match engAsETvar a with
        | some v1 => match engAsETvar c with
          | some v2 => match Nat.beq v1 v2 with
            | true => engUnifyWork maxFlex d' b rest env
            | false => match Nat.blt v1 maxFlex with
              | true => engUnifyWork maxFlex d' b rest ((v1, c) :: env)
              | false => engBindVar maxFlex d' v2 a env b (engUnifyWork maxFlex d' b rest)
          | none => engBindVar maxFlex d' v1 c env b (engUnifyWork maxFlex d' b rest)
        | none => match engAsETvar c with
          | some v2 => engBindVar maxFlex d' v2 a env b (engUnifyWork maxFlex d' b rest)
          | none => match engPeelETy rest a c with
            | none => engKFail .coherenceOverlap b | some w => engUnifyWork maxFlex d' b w env
def engCheckPairDisjoint (depth : Nat) (code : FailCode) (a1 a2 : Nat)
    (s1 : Ty) (ta1 : List GenericArg) (s2 : Ty) (ta2 : List GenericArg) (rem : Nat) : KRes :=
  let mf := a1 + a2
  match engZipEArgs [(engShiftETy a1 0 mf (eraseTy s1), engShiftETy a2 a1 mf (eraseTy s2))]
      (engShiftEArgs a1 0 mf (eraseArgs ta1)) (engShiftEArgs a2 a1 mf (eraseArgs ta2)) with
  | none => engKOk rem
  | some w => let u := engUnifyWork mf depth rem w []
    match u.val with | .f => engKOk u.rem | .t => engKFail code u.rem | .unknown => engKUnk u.rem
def engMapStepArgs (f : Ty -> Nat -> Prod Ty Nat) (rem : Nat) : List GenericArg -> Prod (List GenericArg) Nat
  | [] => ([], rem)
  | .ty t :: r => let r1 := f t rem; let r2 := engMapStepArgs f r1.2 r; (.ty r1.1 :: r2.1, r2.2)
  | .lt l :: r => let r2 := engMapStepArgs f rem r; (.lt l :: r2.1, r2.2)
  | .const c :: r => let r2 := engMapStepArgs f rem r; (.const c :: r2.1, r2.2)
def engMapStepTys (f : Ty -> Nat -> Prod Ty Nat) (rem : Nat) : List Ty -> Prod (List Ty) Nat
  | [] => ([], rem)
  | t :: r => let r1 := f t rem; let r2 := engMapStepTys f r1.2 r; (r1.1 :: r2.1, r2.2)
def engMapStepABinds (f : Ty -> Nat -> Prod Ty Nat) (rem : Nat) : List AssocBinding -> Prod (List AssocBinding) Nat
  | [] => ([], rem)
  | .mk dt a t :: r => let r1 := f t rem; let r2 := engMapStepABinds f r1.2 r; (.mk dt a r1.1 :: r2.1, r2.2)
def engNormDeepTy (core : EngCore) (G : Ctx) (D : Delta) : Nat -> Ty -> Nat -> Prod Ty Nat
  | 0, t, rem => (t, rem)
  | d' + 1, t, rem => match engTyHasProj t with
    | false => (t, rem)
    | true => match t with
      | .prim p => (.prim p, rem) | .tvar i => (.tvar i, rem)
      | .ref l m u => let r := engNormDeepTy core G D d' u rem; (.ref l m r.1, r.2)
      | .rawPtr m u => let r := engNormDeepTy core G D d' u rem; (.rawPtr m r.1, r.2)
      | .adt id xs => let r := engMapStepArgs (engNormDeepTy core G D d') rem xs; (.adt id r.1, r.2)
      | .opaqueRef id xs => let r := engMapStepArgs (engNormDeepTy core G D d') rem xs; (.opaqueRef id r.1, r.2)
      | .closureRef id xs => let r := engMapStepArgs (engNormDeepTy core G D d') rem xs; (.closureRef id r.1, r.2)
      | .dynTrait (.mk bd tr ta ab) l =>
        let oe := engOpenEnv G D bd
        let r1 := engMapStepArgs (engNormDeepTy core oe.1 oe.2.1 d') rem (openLtArgs oe.2.2 ta)
        let r2 := engMapStepABinds (engNormDeepTy core oe.1 oe.2.1 d') r1.2 (openLtABinds oe.2.2 ab)
        (.dynTrait (.mk .empty tr r1.1 r2.1) l, r2.2)
      | .fnPtr bd ps ret =>
        let oe := engOpenEnv G D bd; let ps0 := openLtTys oe.2.2 ps
        let D' := oe.2.1 ++ engExtractRefWfTys ps0
        let r1 := engMapStepTys (engNormDeepTy core oe.1 D' d') rem ps0
        let r2 := engNormDeepTy core oe.1 D' d' (openLtTy oe.2.2 ret) r1.2
        (.fnPtr .empty r1.1 r2.1, r2.2)
      | .proj s tr ta aid ga =>
        let rs := engNormDeepTy core G D d' s rem
        let rta := engMapStepArgs (engNormDeepTy core G D d') rs.2 ta
        let rga := engMapStepArgs (engNormDeepTy core G D d') rta.2 ga
        let p' := Ty.proj rs.1 tr rta.1 aid rga.1
        match core.norm [] G D p' rga.2 with
        | .hit u r2 => engNormDeepTy core G D d' u r2
        | .miss r2 | .unk r2 => (p', r2)
def engNormHdrTy (core : EngCore) (im : ImplDef) (t : Ty) (rem : Nat) : Prod Ty Nat :=
  let G := Ctx.ofArities im.arityLt im.arityTy false
  let D := im.clauses ++ engExtractRefWfTys (im.selfTy :: engArgsTys im.targs)
  engNormDeepTy core G D 8 t rem
def engNormHdrArgs (core : EngCore) (im : ImplDef) (rem : Nat) : List GenericArg -> Prod (List GenericArg) Nat
  | [] => ([], rem)
  | .ty t :: r => let nr := engNormHdrTy core im t rem; let rr := engNormHdrArgs core im nr.2 r; (.ty nr.1 :: rr.1, rr.2)
  | .lt l :: r => let rr := engNormHdrArgs core im rem r; (.lt l :: rr.1, rr.2)
  | .const c :: r => let rr := engNormHdrArgs core im rem r; (.const c :: rr.1, rr.2)
def engCheckCohInner (core : EngCore) (depth : Nat) (impls : Array ImplDef) (im1 : ImplDef) (j rem : Nat) : Nat -> KRes
  | 0 => engKOk rem
  | cnt + 1 =>
    let im2 := impls.getD j engDImpl
    let step := match engOrB (engAndB im1.isNeg im2.isNeg) (engNotB (Nat.beq im1.traitId im2.traitId)) with
      | true => engKOk rem
      | false =>
        let code := match engOrB im1.isNeg im2.isNeg with | true => FailCode.coherenceNegOverlap | false => .coherenceOverlap
        engKAnd (engCheckPairDisjoint depth code im1.arityTy im2.arityTy im1.selfTy im1.targs im2.selfTy im2.targs rem) fun r1 =>
          match engOrB (engOrB (engTyHasProj im1.selfTy) (engArgsHasProj im1.targs)) (engOrB (engTyHasProj im2.selfTy) (engArgsHasProj im2.targs)) with
          | false => engKOk r1
          | true =>
            let ns1 := engNormHdrTy core im1 im1.selfTy r1; let na1 := engNormHdrArgs core im1 ns1.2 im1.targs
            let ns2 := engNormHdrTy core im2 im2.selfTy na1.2; let na2 := engNormHdrArgs core im2 ns2.2 im2.targs
            engCheckPairDisjoint depth code im1.arityTy im2.arityTy ns1.1 na1.1 ns2.1 na2.1 na2.2
    engKAnd step fun r1 => engCheckCohInner core depth impls im1 (j + 1) r1 cnt
def engCheckCohOuter (core : EngCore) (depth : Nat) (impls : Array ImplDef) (i rem : Nat) : Nat -> KRes
  | 0 => engKOk rem
  | cnt + 1 => engKAnd (engCheckCohInner core depth impls (impls.getD i engDImpl) (i + 1) rem cnt) fun r1 => engCheckCohOuter core depth impls (i + 1) r1 cnt
def checkCoherence (fuel : Nat) (p : Prog) : KRes :=
  match fuel with | 0 => engKUnk 0 | f + 1 => let d := engNatMin (f + 1) 256; engCheckCohOuter (engMkCore p false d) d p.impls 0 (f + 1) p.impls.size

/- 8. Drop liveness (SlotOk), statements, items, and obligations -/
def engPushDropCtx (G : Ctx) : Prod Ctx Lt :=
  let d := G.nextFresh; ({ G with freeLts := G.freeLts ++ [d], dropLts := G.dropLts ++ [d], nextFresh := d + 1 }, .fvar d)
def engPlainSlots (args : List GenericArg) (idx : Nat) : List Ty -> List (Prod FieldId LocalState)
  | [] => [] | t :: ts => (idx, .plain (engInstTy args t)) :: engPlainSlots args (idx + 1) ts
def engCheckTyGt (core : EngCore) (G : Ctx) (D : Delta) (t : Ty) (dropLoc : Lt) (rem : Nat) : KRes :=
  engKAny .dropWf (fun l r => match checkLtGt G D l dropLoc with | false => engKFail .dropWf r | true => core.entails [] 2 G D .soundness (.outlivesTy t l) r) rem (engLtCandidates G true)
def engCheckLtDrop (G : Ctx) (D : Delta) (mayD : List Nat) (dropLoc : Lt) (idx : Nat) : List Lt -> Bool
  | [] => true | l :: r => engAndB (match memNat idx mayD with | true => true | false => checkLtGt G D l dropLoc) (engCheckLtDrop G D mayD dropLoc (idx + 1) r)
def engCheckTyDrop (core : EngCore) (G : Ctx) (D : Delta) (mayD : List Nat) (dropLoc : Lt) (idx rem : Nat) : List Ty -> KRes
  | [] => engKOk rem
  | u :: r => engKAnd (match memNat idx mayD with | true => engKOk rem | false => engKAnd (engKSetCode .dropWf (core.wf G D u rem)) fun r1 => engCheckTyGt core G D u dropLoc r1)
    fun r1 => engCheckTyDrop core G D mayD dropLoc (idx + 1) r1 r
def engCheckDropClausesOk (core : EngCore) (G : Ctx) (D : Delta) (a : AdtDef) (gArgs : List GenericArg) (rem : Nat) : KRes :=
  match a.dropOpt with
  | none => engKOk rem
  | some di =>
    let gl := engArgsLts gArgs; let gt := engArgsTys gArgs
    let instRes : Option (Prod (List Lt) (List Ty)) := match di.selfArgs with
      | [] => match engArityEq di.arityLt di.arityTy gArgs with | true => some (gl, gt) | false => none
      | _ :: _ =>
        let h := maArgs (engItemOnLt di.arityLt) (engItemOnTy di.arityTy) 0 ([], []) di.selfArgs gArgs
        let dl := engBuildSubst h.1 gl .static 0 di.arityLt; let dt := engBuildSubst h.2 gt (.prim .unit) 0 di.arityTy
        match beqGenericArgs (substItemArgs dl dt di.selfArgs) gArgs with | true => some (dl, dt) | false => none
    match instRes with
    | none => engKFail .dropWf rem
    | some (dl, dt) =>
      engKSetCode .dropWf (engKAll (fun cl r => core.entails [] 2 G D .soundness (substItemPred dl dt cl) r) rem (di.clauses ++ di.reqWf))
def engCheckDropImplOk (core : EngCore) (G : Ctx) (D : Delta) (dropLoc : Lt) (a : AdtDef) (gDrop : List GenericArg) (rem : Nat) : KRes :=
  match a.dropOpt with
  | none => engKOk rem
  | some di =>
    let gl := engArgsLts gDrop; let gt := engArgsTys gDrop
    let instRes : Option (Prod (List Lt) (List Ty)) := match di.selfArgs with
      | [] => match engArityEq di.arityLt di.arityTy gDrop with | true => some (gl, gt) | false => none
      | _ :: _ =>
        let h := maArgs (engItemOnLt di.arityLt) (engItemOnTy di.arityTy) 0 ([], []) di.selfArgs gDrop
        let dl := engBuildSubst h.1 gl .static 0 di.arityLt; let dt := engBuildSubst h.2 gt (.prim .unit) 0 di.arityTy
        match beqGenericArgs (substItemArgs dl dt di.selfArgs) gDrop with | true => some (dl, dt) | false => none
    match instRes with
    | none => engKFail .dropWf rem
    | some (dl, dt) =>
      engKAnd (engKSetCode .dropWf (engKAll (fun cl r => core.entails [] 2 G D .soundness (substItemPred dl dt cl) r) rem (di.clauses ++ di.reqWf))) fun r1 =>
      engKAnd (engKBool (engCheckLtDrop G D di.mayDangleLt dropLoc 0 gl) .dropWf r1) fun r2 =>
        engCheckTyDrop core G D di.mayDangleTy dropLoc 0 r2 gt
def engCheckFieldsFit (core : EngCore) (G : Ctx) (D : Delta) (gDrop : List GenericArg)
    (slots : List (Prod FieldId LocalState)) (idx rem : Nat) : List Ty -> KRes
  | [] => engKOk rem
  | ft :: r => match engAssocGet slots idx with
    | none => engKFail .dropWf rem
    | some st => engKAnd (engKSetCode .dropWf (core.subTy G D .pos st.outerTy (engInstTy gDrop ft) rem)) fun r1 => engCheckFieldsFit core G D gDrop slots (idx + 1) r1 r
def engCheckAdtGDrop (core : EngCore) (G : Ctx) (D : Delta) (dropLoc : Lt) (a : AdtDef)
    (slots : List (Prod FieldId LocalState)) (gDrop : List GenericArg) (rem : Nat) : KRes :=
  match engAndB (engArityEq a.arityLt a.arityTy gDrop) (engAllDropLtWf G (engArgsLts gDrop)) with
  | false => engKFail .dropWf rem
  | true => engKAnd (engCheckFieldsFit core G D gDrop slots 0 rem a.fields) fun r1 =>
    engKAnd (engKSetCode .dropWf (engKAll (fun cl r => core.entails [] 2 G D .soundness (engInstPred gDrop cl) r) r1 a.clauses)) fun r2 =>
      engCheckDropImplOk core G D dropLoc a gDrop r2
def engCollectSlotHints (nLt nTy : Nat) (slots : List (Prod FieldId LocalState)) (idx : Nat) (h : EngItemHints) : List Ty -> EngItemHints
  | [] => h | ft :: r => engCollectSlotHints nLt nTy slots (idx + 1)
    (match engAssocGet slots idx with | none => h | some st => maTy (engItemOnLt nLt) (engItemOnTy nTy) 0 h ft st.outerTy) r
def engRebuildArgs (lts : List Lt) (tys : List Ty) (li ti : Nat) : List GenericArg -> List GenericArg
  | [] => [] | .lt l :: r => .lt (listGet lts li l) :: engRebuildArgs lts tys (li + 1) ti r
  | .ty t :: r => .ty (listGet tys ti t) :: engRebuildArgs lts tys li (ti + 1) r
  | .const c :: r => .const c :: engRebuildArgs lts tys li ti r
mutual
  def cSlotOk (p : Prog) (core : EngCore) (G : Ctx) (D : Delta) (dropLoc : Lt) (rem : Nat) : LocalState -> KRes
    | .plain ty => engKAnd (engKSetCode .dropWf (core.wf G D ty rem)) fun r1 => match ty with
      | .adt id args => match engAdt p id with | none => engKFail .unboundItem r1 | some a => engCheckDropImplOk core G D dropLoc a args r1
      | .prim .. | .ref .. | .rawPtr .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => engKOk r1
    | .adtState id args slots => match engAdt p id with
      | none => engKFail .unboundItem rem
      | some a => engKAnd (cSlotsOk p core G D dropLoc rem slots) fun r1 =>
        engKOr (engCheckAdtGDrop core G D dropLoc a slots args r1) fun r2 =>
          let h := engCollectSlotHints a.arityLt a.arityTy slots 0 ([], []) a.fields
          let dt := engBuildSubst h.2 (engArgsTys args) (.prim .unit) 0 a.arityTy
          engSearchThetaWith .dropWf (engSlotCandsDrop G h.1 (engLtCandidates G false)) (fun dl r3 =>
            engCheckAdtGDrop core G D dropLoc a slots (engRebuildArgs dl dt 0 0 args) r3) 0 a.arityLt [] r2
  def cSlotsOk (p : Prog) (core : EngCore) (G : Ctx) (D : Delta) (dropLoc : Lt) (rem : Nat) : List (Prod FieldId LocalState) -> KRes
    | [] => engKOk rem | (_, st) :: r => engKAnd (cSlotOk p core G D dropLoc rem st) fun r1 => cSlotsOk p core G D dropLoc r1 r
end
def cDropRem (p : Prog) (core : EngCore) (G : Ctx) (D : Delta) (rem : Nat) : LocalEnv -> KRes
  | [] => engKOk rem | (_, st) :: r => let gd := engPushDropCtx G; engKAnd (cSlotOk p core gd.1 D gd.2 rem st) fun r1 => cDropRem p core gd.1 D r1 r
def engAdtFieldTy (p : Prog) (id : Nat) (args : List GenericArg) (fi : FieldId) : Option Ty :=
  match engAdt p id with | none => none | some a => match engGetOpt a.fields fi with | none => none | some raw => some (engInstTy args raw)
def engOptPlain : Option Ty -> Option LocalState | none => none | some t => some (.plain t)
def engFieldStateOpt (p : Prog) (st : LocalState) (fi : FieldId) : Option LocalState :=
  match st with
  | .adtState id args sl => match engAssocGet sl fi with | some fst => some fst | none => engOptPlain (engAdtFieldTy p id args fi)
  | .plain (.adt id args) => engOptPlain (engAdtFieldTy p id args fi)
  | .plain (.prim ..) | .plain (.ref ..) | .plain (.rawPtr ..) | .plain (.tvar ..)
  | .plain (.proj ..) | .plain (.dynTrait ..) | .plain (.fnPtr ..) | .plain (.opaqueRef ..) | .plain (.closureRef ..) => none
mutual
  def cSlotsFitOuter (p : Prog) (core : EngCore) (G : Ctx) (D : Delta) (rem : Nat) : LocalState -> KRes
    | .plain _ => engKOk rem
    | .adtState id args sl => match engAdt p id with | none => engKFail .unboundItem rem | some a => cSlotListFit p core G D args a.fields rem sl
  def cSlotListFit (p : Prog) (core : EngCore) (G : Ctx) (D : Delta) (args : List GenericArg) (fields : List Ty) (rem : Nat) : List (Prod FieldId LocalState) -> KRes
    | [] => engKOk rem
    | (fi, fst) :: r => match engGetOpt fields fi with
      | none => engKFail .stmtErr rem
      | some fty => engKAnd (cSlotsFitOuter p core G D rem fst) fun r1 => engKAnd (core.subTy G D .pos fst.outerTy (engInstTy args fty) r1) fun r2 => cSlotListFit p core G D args fields r2 r
end
def engUnpackAdt (p : Prog) : LocalState -> Option (Prod Nat (Prod (List GenericArg) (List (Prod FieldId LocalState))))
  | .adtState id args sl => some (id, (args, sl))
  | .plain (.adt id args) => match engAdt p id with | none => none | some a => some (id, (args, engPlainSlots args 0 a.fields))
  | .plain (.prim ..) | .plain (.ref ..) | .plain (.rawPtr ..) | .plain (.tvar ..)
  | .plain (.proj ..) | .plain (.dynTrait ..) | .plain (.fnPtr ..) | .plain (.opaqueRef ..) | .plain (.closureRef ..) => none
def engBuildCSlots (core : EngCore) (G : Ctx) (D : Delta) (L : LocalEnv) (args : List GenericArg)
    (fields : List (Prod FieldId LocalId)) (idx rem : Nat) (acc : List (Prod FieldId LocalState)) : List Ty -> Prod KRes (List (Prod FieldId LocalState))
  | [] => (engKOk rem, engRev acc)
  | ft :: r => match engAssocGet fields idx with
    | none => (engKFail .stmtErr rem, acc) | some loc => match L.lookup loc with
      | none => (engKFail .stmtErr rem, acc) | some st =>
        let sr := core.subTy G D .pos st.outerTy (engInstTy args ft) rem
        match sr.val with | .t => engBuildCSlots core G D L args fields (idx + 1) sr.rem ((idx, st) :: acc) r | .f | .unknown => (sr, acc)
def engNormOptTy (core : EngCore) (G : Ctx) (D : Delta) (t : Ty) (rem : Nat) : Prod Ty Nat :=
  match engTyHasProj t with | false => (t, rem) | true => match core.norm [] G D t rem with | .hit x r => (x, r) | .miss r | .unk r => (t, r)
def cStmt (p : Prog) (core : EngCore) (G : Ctx) (D : Delta) (retTy : Ty) (L : LocalEnv) (s : Stmt) (rem : Nat) : Prod KRes LocalEnv :=
  match s with
  | .letVar dst ty srcOpt =>
    (engKAnd (core.wf G D ty rem) fun r1 => (match srcOpt with | none => engKOk r1 | some src => match L.lookup src with | none => engKFail .stmtErr r1 | some st => engKAnd (cSlotsFitOuter p core G D r1 st) fun r2 => core.subTy G D .pos st.outerTy ty r2),
     L.insert dst (.plain ty))
  | .borrow dst m src loc => match memNat loc G.localLts with
    | false => (engKFail .stmtErr rem, L)
    | true => match L.lookup src with
      | none => (engKFail .stmtErr rem, L)
      | some st => let rty := Ty.ref (.fvar loc) m st.outerTy; (engKAnd (cSlotsFitOuter p core G D rem st) fun r1 => engKSetCode .wfRef (core.wf G D rty r1), L.insert dst (.plain rty))
  | .construct dst aid args fields => match engAdt p aid with
    | none => (engKFail .unboundItem rem, L)
    | some a =>
      let hr := engKAnd (engKBool (engArityEq a.arityLt a.arityTy args) .wfAdt rem) fun r1 =>
        engKAnd (core.wf G D (.adt aid args) r1) fun r2 => engCheckDropClausesOk core G D a args r2
      match hr.val with | .f | .unknown => (hr, L) | .t => let bs := engBuildCSlots core G D L args fields 0 hr.rem [] a.fields; (bs.1, L.insert dst (.adtState aid args bs.2))
  | .readLocal dst src fieldOpt => match L.lookup src with
    | none => (engKFail .stmtErr rem, L)
    | some st => match (match fieldOpt with | none => some st | some fi => engFieldStateOpt p st fi) with
      | none => (engKFail .stmtErr rem, L) | some fst => (core.wf G D fst.outerTy rem, L.insert dst fst)
  | .projectField dst src fi tyOpt => match L.lookup src with
    | none => (engKFail .stmtErr rem, L)
    | some st => match engFieldStateOpt p st fi with
      | none => (engKFail .stmtErr rem, L)
      | some fst => match tyOpt with
        | none => (core.wf G D fst.outerTy rem, L.insert dst fst)
        | some ty => (engKAnd (cSlotsFitOuter p core G D rem fst) fun r1 => engKAnd (core.wf G D ty r1) fun r2 => core.subTy G D .pos fst.outerTy ty r2, L.insert dst (.plain ty))
  | .readConst dst cid args => match engConst p cid with
    | none => (engKFail .unboundItem rem, L)
    | some c => let cty := engInstTy args c.ty
      (engKAnd (cArgsOk core G D .stmtErr c.arityLt c.arityTy args rem) fun r1 =>
        engKAnd (engKAll (fun q r2 => core.entails [] 2 G D .soundness (engInstPred args q) r2) r1 c.clauses) fun r2 => core.wf G D cty r2, L.insert dst (.plain cty))
  | .writeField target fi val => match L.lookup target with
    | none => (engKFail .stmtErr rem, L) | some tst => match L.lookup val with
      | none => (engKFail .stmtErr rem, L) | some vst => match engUnpackAdt p tst with
        | none => (engKFail .stmtErr rem, L) | some (aid, (args, sl)) => match engAdtFieldTy p aid args fi with
          | none => (engKFail .stmtErr rem, L)
          | some fty => (engKAnd (core.wf G D vst.outerTy rem) fun r1 => engKBool (beqErasedTy (eraseTy vst.outerTy) (eraseTy fty)) .stmtErr r1,
            engAssocUpd L target (.adtState aid args (engAssocSet sl fi vst)))
  | .subCoerce dst src targetTy => match L.lookup src with
    | none => (engKFail .stmtErr rem, L)
    | some st => (engKAnd (cSlotsFitOuter p core G D rem st) fun r1 => engKAnd (core.wf G D targetTy r1) fun r2 => core.subTy G D .pos st.outerTy targetTy r2, L.insert dst (.plain targetTy))
  | .castPtr dst src targetTy => match L.lookup src with
    | none => (engKFail .stmtErr rem, L) | some st => match engAsRawPtr st.outerTy with
      | none => (engKFail .stmtErr rem, L) | some (m1, u) => match engAsRawPtr targetTy with
        | none => (engKFail .stmtErr rem, L) | some (m2, v) =>
          let mOk := engOrB (beqMut m1 m2) (engAndB (beqMut m1 .mut) (beqMut m2 .imm))
          let r := engKAnd (engKBool mOk .stmtErr rem) fun r1 => engKAnd (core.wf G D targetTy r1) fun r2 =>
            let nu := engNormOptTy core G D u r2; let nv := engNormOptTy core G D v nu.2
            engKAnd (core.subTy G D .pos nu.1 nv.1 nv.2) fun ra => match m2 with | .imm => engKOk ra | .mut => core.subTy G D .neg nv.1 nu.1 ra
          (r, L.insert dst (.plain targetTy))
  | .call dstOpt callee args callArgs => match engFn p callee with
    | none => (engKFail .unboundItem rem, L)
    | some f => let rty := engInstTy args f.ret
      let r := engKAnd (cArgsOk core G D .stmtErr f.arityLt f.arityTy args rem) fun r1 =>
        engKAnd (engKAll (fun q r2 => core.entails [] 2 G D .soundness (engInstPred args q) r2) r1 f.clauses) fun r2 =>
        engKAnd (engKAll2 .stmtErr (fun loc pty r3 => match L.lookup loc with | none => engKFail .stmtErr r3 | some st => engKAnd (cSlotsFitOuter p core G D r3 st) fun r4 => core.subTy G D .pos st.outerTy (engInstTy args pty) r4) r2 callArgs f.params) fun r3 =>
          core.wf G D rty r3
      (r, match dstOpt with | none => L | some dst => L.insert dst (.plain rty))
  | .dynAnyDowncast dst src targetTy => match L.lookup src with
    | none => (engKFail .stmtErr rem, L) | some st => match engAsDynLt st.outerTy with
      | none => (engKFail .stmtErr rem, L) | some lObj =>
        (engKAnd (engKBool (checkLtGe G D lObj .static) .outlives rem) fun r1 =>
          engKAnd (core.wf G D targetTy r1) fun r2 => core.entails [] 2 G D .soundness (.outlivesTy targetTy .static) r2, L.insert dst (.plain targetTy))
  | .dropLocal src => match L.lookup src with
    | none => (engKFail .stmtErr rem, L) | some st => let gd := engPushDropCtx G; (cSlotOk p core gd.1 D gd.2 rem st, L.remove src)
  | .ret srcOpt => match srcOpt with
    | none => (engKOk rem, L)
    | some src => match L.lookup src with | none => (engKFail .stmtErr rem, L) | some st => (engKAnd (cSlotsFitOuter p core G D rem st) fun r1 => core.subTy G D .pos st.outerTy retTy r1, L.remove src)
def cStmts (p : Prog) (core : EngCore) (G : Ctx) (D : Delta) (retTy : Ty) (L : LocalEnv) (rem : Nat) : List Stmt -> KRes
  | [] => cDropRem p core G D rem L
  | s :: rest => let sr := cStmt p core G D retTy L s rem
    match engIsRet s with | true => engKAnd sr.1 fun r1 => cDropRem p core G D r1 sr.2 | false => engKAnd sr.1 fun r1 => cStmts p core G D retTy sr.2 r1 rest
def engInitFnLocals (idx : Nat) (L : LocalEnv) : List Ty -> LocalEnv | [] => L | t :: ts => engInitFnLocals (idx + 1) (L.insert idx (.plain t)) ts
def engCollectBorrowLts (minId : Nat) : List Stmt -> List LtId
  | [] => []
  | .borrow _ _ _ loc :: r => match Nat.blt loc minId with | true => engCollectBorrowLts minId r | false => loc :: engCollectBorrowLts minId r
  | .letVar .. :: r | .construct .. :: r | .readLocal .. :: r | .projectField .. :: r | .readConst .. :: r
  | .writeField .. :: r | .subCoerce .. :: r | .castPtr .. :: r | .call .. :: r | .dynAnyDowncast .. :: r | .dropLocal .. :: r | .ret .. :: r => engCollectBorrowLts minId r
def engMaxSucc (base : Nat) : List Nat -> Nat | [] => base | x :: xs => engMaxSucc (engNatMax base (x + 1)) xs
def engNoImp (D : Delta) (rem : Nat) (k : Nat -> KRes) : KRes :=
  match engHasImpossible D with | true => engKFail .vacuousAssumption rem | false => k rem
def cAdt (core : EngCore) (a : AdtDef) (rem : Nat) : KRes :=
  engNoImp a.clauses rem fun r0 => engKSetCode .wfAdt (engKAll (fun t r => core.wf (Ctx.ofArities a.arityLt a.arityTy false) (a.clauses ++ engExtractRefWfTys a.fields) t r) r0 (a.fields ++ a.phantom))
def cTrait (p : Prog) (core : EngCore) (tr : TraitDef) (rem : Nat) : KRes :=
  engNoImp tr.clauses rem fun r0 => let G := Ctx.ofArities tr.arityLt (tr.arityTy + 1) false
    engKAll (fun sup r => match sup with
      | .mk bd sid sa _ => match engTrait p sid with
      | none => engKFail .unboundItem r | some st => let oe := engOpenEnv G tr.clauses bd; cArgsOk core oe.1 oe.2.1 .traitBound st.arityLt st.arityTy (openLtArgs oe.2.2 sa) r) r0 tr.supers
def cImpl (p : Prog) (core : EngCore) (im : ImplDef) (rem : Nat) : KRes :=
  engNoImp im.clauses rem fun r0 => match engTrait p im.traitId with
    | none => engKFail .unboundItem r0
    | some tr =>
      let G := Ctx.ofArities im.arityLt im.arityTy false
      let D := im.clauses ++ engExtractRefWfTys (im.selfTy :: engArgsTys im.targs)
      engKAnd (core.wf G D im.selfTy r0) fun r1 =>
      engKAnd (cArgsOk core G D .traitBound tr.arityLt tr.arityTy im.targs r1) fun r2 =>
        engKAll (fun ab r => match ab with
          | .mk aid gl gt rhs _ => match engGetOpt tr.assocs aid with
          | none => engKFail .unboundItem r
          | some ad => match engAndB (Nat.beq gl ad.arityLt) (Nat.beq gt ad.arityTy) with
            | false => engKFail .traitBound r
            | true =>
              let Ga := Ctx.ofArities (im.arityLt + gl) (im.arityTy + gt) false
              let gatLts := engArgsLts im.targs ++ engFvars (rangeList im.arityLt gl)
              let gatTys := engTraitSubstTys im.selfTy im.targs ++ engMap Ty.tvar (rangeList im.arityTy gt)
              let Da := D ++ substItemPreds gatLts gatTys ad.gatClauses
              engNoImp Da r fun ra =>
                engKAnd (core.wf Ga Da rhs ra) fun rb =>
                  engKSetCode .assocItemBound (engKAll (fun ib rc =>
                    core.entails [] 2 Ga Da .soundness
                      (replaceProjPred im.selfTy im.traitId im.targs aid rhs (substItemPred gatLts gatTys ib)) rc) rb ad.itemBounds)) r2 im.abinds
def cOpaque (core : EngCore) (oid : Nat) (o : OpaqueDef) (rem : Nat) : KRes :=
  match o.isInline with
  | true => engKOk rem
  | false =>
    let G := { Ctx.ofArities o.arityLt o.arityTy false with rigidOpaq := some oid }
    let D := engMap (Pred.traitBound (.opaqueRef oid (engSelfArgs o.arityLt o.arityTy))) o.bounds
    engKAnd (engKSetCode .wfOpaque (core.wf G D o.hiddenTy rem)) fun r1 =>
    engKAnd (engKSetCode .wfOpaque (engKAll (fun lo r => core.entails [] 2 G D .soundness (.outlivesTy o.hiddenTy lo) r) r1 o.outlives)) fun r2 =>
      engKSetCode .wfOpaque (engKAll (fun pt r => core.entails [] 2 G D .soundness (.traitBound o.hiddenTy pt) r) r2 o.bounds)
def cConst (core : EngCore) (c : ConstDef) (rem : Nat) : KRes :=
  engNoImp c.clauses rem fun r0 => core.wf (Ctx.ofArities c.arityLt c.arityTy false) c.clauses c.ty r0
def cFn (p : Prog) (coreFn : EngCore) (f : FnDef) (rem : Nat) : KRes :=
  engNoImp f.clauses rem fun r0 =>
    let locs := engCollectBorrowLts f.arityLt f.body; let G0 := Ctx.ofArities f.arityLt f.arityTy true
    let G := { G0 with freeLts := G0.freeLts ++ locs, localLts := locs, nextFresh := engMaxSucc f.arityLt locs }
    let D := engImpliedFnBounds p (f.params ++ [f.ret]) ++ engFrameDelta f.arityLt f.clauses
    engKAnd (engKSetCode .wfFn (engKAll (fun pt r => coreFn.wf G0 D pt r) r0 f.params)) fun r1 =>
    engKAnd (engKSetCode .wfFn (coreFn.wf G0 D f.ret r1)) fun r2 => cStmts p coreFn G D f.ret (engInitFnLocals 0 [] f.params) r2 f.body
def cObWith (p : Prog) (res : EngResolver) (core coreFn : EngCore) (cohRes : KRes) (ob : Obligation) (rem : Nat) : KRes :=
  match ob with
  | .outlivesLt e a b => engNoImp e.assumptions rem fun r => core.entails [] 2 (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions .soundness (.outlivesLt a b) r
  | .outlivesTy e t l => engNoImp e.assumptions rem fun r => core.entails [] 2 (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions .soundness (.outlivesTy t l) r
  | .wf e t => engNoImp e.assumptions rem fun r => core.wf (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions t r
  | .traitBound e s tr ta => engNoImp e.assumptions rem fun r => core.entails [] 2 (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions .soundness (.traitBound s (.mk .empty tr ta [])) r
  | .normalize e s tr ta aid ga exp => engNoImp e.assumptions rem fun r =>
    match core.norm [] (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions (.proj s tr ta aid ga) r with
    | .miss r1 => engKFail .norm r1 | .unk r1 => engKUnk r1
    | .hit u r1 => match exp with | none => engKOk r1 | some x => engKBool (beqTy u x) .norm r1
  | .selectImpl e s tr ta => engNoImp e.assumptions rem fun r =>
    engKAnd { cohRes with rem := r } fun r1 =>
      let G := Ctx.ofArities e.arityLt e.arityTy false
      match res.resolve G e.assumptions .soundness s tr ta with
      | none => engKFail .selectImpl r1
      | some imIdx => match engImpl p imIdx with
        | none => engKFail .selectImpl r1
        | some im => match engMatchImpl core [] false G e.assumptions .soundness s tr ta im r1 with
          | .hit _ _ r2 => engKOk r2 | .miss r2 => engKFail .selectImpl r2 | .unk r2 => engKUnk r2
  | .subTy e sub sup => engNoImp e.assumptions rem fun r => core.subTy (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions .pos sub sup r
  | .checkDrop aid => match engAdt p aid with
    | none => engKFail .unboundItem rem
    | some a => engNoImp a.clauses rem fun r =>
      let gd := engPushDropCtx (Ctx.ofArities a.arityLt a.arityTy true)
      engCheckDropImplOk coreFn gd.1 (engFrameDelta a.arityLt a.clauses) gd.2 a (engSelfArgs a.arityLt a.arityTy) r
  | .checkCoherence _ => { cohRes with rem := rem }
  | .checkFn fid => match engFn p fid with | none => engKFail .unboundItem rem | some f => cFn p coreFn f rem
def cOb (p : Prog) (core coreFn : EngCore) (cohRes : KRes) (ob : Obligation) (rem : Nat) : KRes :=
  cObWith p (defaultResolver p) core coreFn cohRes ob rem

/- 9. Top-level array drivers, checkProgDetailed, and checkProg -/
def engMergeRes (acc cur : KRes) : KRes :=
  match acc.val with
  | .t => cur | .f => { acc with rem := cur.rem }
  | .unknown => match cur.val with | .f => cur | .t | .unknown => { acc with rem := cur.rem }
def engCheckArr {a : Type} (arr : Array a) (d : a) (f : Nat -> a -> Nat -> KRes) (i rem : Nat) (acc : KRes) : Nat -> KRes
  | 0 => { acc with rem := rem }
  | cnt + 1 => let r := f i (arr.getD i d) rem; engCheckArr arr d f (i + 1) r.rem (engMergeRes acc r) cnt
def engKresToOb (r : KRes) : ObResult :=
  match r.val with | .t => { status := stHold, code := none } | .f => { status := stFail, code := r.code } | .unknown => { status := stFuel, code := some .fuelExhausted }
def engCheckObsWith (p : Prog) (res : EngResolver) (core coreFn : EngCore) (cohRes : KRes) (rem : Nat) (acc : KRes) (obs : List ObResult) : List Obligation -> Prod KRes (List ObResult)
  | [] => ({ acc with rem := rem }, engRev obs)
  | ob :: rest => let r := cObWith p res core coreFn cohRes ob rem; engCheckObsWith p res core coreFn cohRes r.rem (engMergeRes acc r) (engKresToOb r :: obs) rest
def engCheckObs (p : Prog) (core coreFn : EngCore) (cohRes : KRes) (rem : Nat) (acc : KRes) (obs : List ObResult) (xs : List Obligation) : Prod KRes (List ObResult) :=
  engCheckObsWith p (defaultResolver p) core coreFn cohRes rem acc obs xs
def checkProgDetailed (fuel : Nat) (p : Prog) : CheckReport :=
  match fuel with
  | 0 => { ok := false, fuelExhausted := true, fuelUsed := 0, reason := some .fuelExhausted, obResults := [] }
  | f + 1 =>
    let budget := f + 1; let depth := engNatMin budget 256; let vtbl := computeAdtVariances p true
    let core := engCoreLoop p vtbl false depth; let coreFn := engCoreLoop p vtbl true depth
    let rCoh := engCheckCohOuter core depth p.impls 0 budget p.impls.size
    let r1 := engCheckArr p.adts engDAdt (fun _ a r => cAdt core a r) 0 rCoh.rem rCoh p.adts.size
    let r2 := engCheckArr p.traits engDTrait (fun _ t r => cTrait p core t r) 0 r1.rem r1 p.traits.size
    let r3 := engCheckArr p.impls engDImpl (fun _ im r => cImpl p core im r) 0 r2.rem r2 p.impls.size
    let r4 := engCheckArr p.opaques engDOpaq (fun i o r => cOpaque core i o r) 0 r3.rem r3 p.opaques.size
    let r5 := engCheckArr p.consts engDConst (fun _ c r => cConst core c r) 0 r4.rem r4 p.consts.size
    let r6 := engCheckArr p.fns engDFn (fun _ fn r => cFn p coreFn fn r) 0 r5.rem r5 p.fns.size
    let fin := engCheckObs p core coreFn rCoh r6.rem r6 [] p.obligations
    let fuelEx := match fin.1.val with | .unknown => true | .t | .f => false
    { ok := K3.collapse .pos fin.1.val, fuelExhausted := fuelEx, fuelUsed := Nat.sub budget fin.1.rem,
      reason := fin.1.code, obResults := fin.2 }
def checkProg (fuel : Nat) (p : Prog) : Except FailCode Unit :=
  match fuel with
  | 0 => .error .fuelExhausted
  | f + 1 =>
    let rep := checkProgDetailed (f + 1) p
    match rep.ok with
    | true => .ok ()
    | false => match rep.fuelExhausted with
      | true => .error .fuelExhausted
      | false => match rep.reason with | some c => .error c | none => .error .stmtErr

end MiniRustTy
