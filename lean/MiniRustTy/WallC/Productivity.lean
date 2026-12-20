/-
  MiniRustTy.WallC.Productivity
  Wall C productive coinduction, step classifier, auto-trait hygiene,
  structural-shrinking associated-type dependency graph, item-bound
  self-exclusion, opaque/assoc non-circularity, and step-indexed semantic
  greatest-fixed-point model definitions (C1-C4).
  DEFINITIONS ONLY (zero proof imports from Soundness/*, Checker/*, or
  WallB.Sound), enabling WallC.Guarantee's zero-proof-import firewall.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.TraitSystem
import MiniRustTy.Rules
import MiniRustTy.WallB.SpecOrder
import MiniRustTy.WallB.TraitSystem

namespace MiniRustTy

/- 1. Core Wall C classifiers & defaults (`[]` axioms) -/
inductive StepKind where
  | productive
  | nonProductive
  deriving DecidableEq, Repr, BEq, Inhabited

inductive GoalPolarity where
  | coinductiveAuto
  | inductive
  deriving DecidableEq, Repr, BEq, Inhabited

abbrev CycleStack := List (Prod Pred Bool)
abbrev AssocKey := Prod TraitId AssocId

def wcDefaultTrait : TraitDef :=
  { arityLt := 0, arityTy := 0, supers := [], clauses := [], assocs := [], isAuto := false }

def wcDefaultOpaq : OpaqueDef :=
  { arityLt := 0, arityTy := 0, useLt := [], useTy := [], bounds := [], outlives := [],
    definingFn := 0, hiddenTy := .prim .unit, isInline := false }

def traitAt (P : Prog) (i : TraitId) : TraitDef := P.traits.getD i wcDefaultTrait
def opaqAt (P : Prog) (i : OpaqId) : OpaqueDef := P.opaques.getD i wcDefaultOpaq

def wcListEmpty {a : Type} : List a -> Bool
  | [] => true
  | _ :: _ => false

def beqAssocKey (k1 k2 : AssocKey) : Bool :=
  wbAnd (Nat.beq k1.1 k2.1) (Nat.beq k1.2 k2.2)

def wcMemAssocKey (k : AssocKey) : List AssocKey -> Bool
  | [] => false
  | x :: r => match beqAssocKey k x with | true => true | false => wcMemAssocKey k r

def wcMemNat (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: r => match Nat.beq x y with | true => true | false => wcMemNat x r

def wcMemETy (t : ErasedTy) : List ErasedTy -> Bool
  | [] => false
  | x :: r => match beqErasedTy t x with | true => true | false => wcMemETy t r

def wcFoldr {a b : Type} (f : a -> b -> b) (z : b) : List a -> b
  | [] => z
  | x :: r => f x (wcFoldr f z r)

def wcGetOpt {a : Type} : List a -> Nat -> Option a
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: r, n + 1 => wcGetOpt r n

def wcNatMax (a b : Nat) : Nat :=
  match Nat.blt a b with | true => b | false => a

/- 2. Auto-trait shape, eligibility, hygiene & explicit impl precedence (`[]` axioms) -/
def autoTraitShapeBool (td : TraitDef) : Bool :=
  wbAnd (Nat.beq td.arityLt 0)
    (wbAnd (Nat.beq td.arityTy 0)
      (wbAnd (wcListEmpty td.supers)
        (wbAnd (wcListEmpty td.clauses) (wcListEmpty td.assocs))))

def autoTraitEligibleBool (td : TraitDef) : Bool :=
  wbAnd td.isAuto (autoTraitShapeBool td)

def AutoTraitShape (td : TraitDef) : Prop :=
  td.arityLt = 0 /\ td.arityTy = 0 /\
  td.supers = [] /\ td.clauses = [] /\ td.assocs = []

def AutoTraitEligible (td : TraitDef) : Prop :=
  td.isAuto = true /\ AutoTraitShape td

def AutoTraitHygiene (P : Prog) : Prop :=
  forall tid, tid < P.traits.size ->
    (traitAt P tid).isAuto = true -> AutoTraitShape (traitAt P tid)

def HasMatchingNegImpl (P : Prog) (et : ErasedTy) (tr : TraitId) : Prop :=
  exists i, i < P.impls.size /\ (implAt P i).isNeg = true /\
    matchNegImplHeader (implAt P i) et tr [] = true

def HasMatchingPosImpl (P : Prog) (et : ErasedTy) (tr : TraitId) : Prop :=
  exists i, i < P.impls.size /\ (implAt P i).isNeg = false /\
    matchImplHeader (implAt P i) et tr [] = true

def hasMatchingNegImplBool (P : Prog) (et : ErasedTy) (tr : TraitId) : Bool :=
  wbAny (fun i =>
    let im := implAt P i
    wbAnd im.isNeg (matchNegImplHeader im et tr [])) (rangeList 0 P.impls.size)

def hasMatchingPosImplBool (P : Prog) (et : ErasedTy) (tr : TraitId) : Bool :=
  wbAny (fun i =>
    let im := implAt P i
    wbAnd (wbNot im.isNeg) (matchImplHeader im et tr [])) (rangeList 0 P.impls.size)

def coindStackHit (q : Pred) : CycleStack -> Bool
  | [] => false
  | (p, prod) :: r =>
    match wbAnd prod (beqPred p q) with
    | true => true
    | false => coindStackHit q r

def markCStackTrue : CycleStack -> CycleStack
  | [] => []
  | (p, _) :: r => (p, true) :: markCStackTrue r

/- 3. AST size, projection/opaque checks, and `StrictSubterm` (`[]` axioms) -/
mutual
  def tySize : Ty -> Nat
    | .prim _ => 1
    | .tvar _ => 1
    | .ref _ _ u => 1 + tySize u
    | .rawPtr _ u => 1 + tySize u
    | .adt _ args => 1 + argsSize args
    | .proj s _ ta _ ga => 1 + tySize s + argsSize ta + argsSize ga
    | .dynTrait (.mk _ _ ta ab) _ => 1 + argsSize ta + abindsSize ab
    | .fnPtr _ ps ret => 1 + tysSize ps + tySize ret
    | .opaqueRef _ args => 1 + argsSize args
    | .closureRef _ args => 1 + argsSize args

  def argSize : GenericArg -> Nat
    | .lt _ => 1
    | .ty t => 1 + tySize t
    | .const _ => 1

  def argsSize : List GenericArg -> Nat
    | [] => 0
    | a :: r => argSize a + argsSize r

  def abindsSize : List AssocBinding -> Nat
    | [] => 0
    | .mk _ _ t :: r => 1 + tySize t + abindsSize r

  def tysSize : List Ty -> Nat
    | [] => 0
    | t :: r => 1 + tySize t + tysSize r
end

mutual
  def tyNoProjNoOpaque : Ty -> Bool
    | .prim _ | .tvar _ => true
    | .ref _ _ u | .rawPtr _ u => tyNoProjNoOpaque u
    | .adt _ args | .closureRef _ args => argsNoProjNoOpaque args
    | .dynTrait (.mk _ _ ta ab) _ => wbAnd (argsNoProjNoOpaque ta) (abindsNoProjNoOpaque ab)
    | .fnPtr _ ps ret => wbAnd (tysNoProjNoOpaque ps) (tyNoProjNoOpaque ret)
    | .proj .. | .opaqueRef .. => false

  def argsNoProjNoOpaque : List GenericArg -> Bool
    | [] => true
    | .lt _ :: r | .const _ :: r => argsNoProjNoOpaque r
    | .ty t :: r => wbAnd (tyNoProjNoOpaque t) (argsNoProjNoOpaque r)

  def abindsNoProjNoOpaque : List AssocBinding -> Bool
    | [] => true
    | .mk _ _ t :: r => wbAnd (tyNoProjNoOpaque t) (abindsNoProjNoOpaque r)

  def tysNoProjNoOpaque : List Ty -> Bool
    | [] => true
    | t :: r => wbAnd (tyNoProjNoOpaque t) (tysNoProjNoOpaque r)
end

mutual
  def subtermTyRaw (sub : Ty) : Ty -> Bool
    | .prim p => beqTy sub (.prim p)
    | .tvar i => beqTy sub (.tvar i)
    | .proj s tr ta a ga => beqTy sub (.proj s tr ta a ga)
    | .opaqueRef i xs => beqTy sub (.opaqueRef i xs)
    | .closureRef i xs => beqTy sub (.closureRef i xs)
    | .ref l m u => wbOr (beqTy sub (.ref l m u)) (subtermTyRaw sub u)
    | .rawPtr m u => wbOr (beqTy sub (.rawPtr m u)) (subtermTyRaw sub u)
    | .adt id args => wbOr (beqTy sub (.adt id args)) (subtermArgsRaw sub args)
    | .fnPtr bd ps ret => wbOr (beqTy sub (.fnPtr bd ps ret)) (wbOr (subtermTyRaw sub ret) (subtermTysRaw sub ps))
    | .dynTrait (.mk bd tr ta ab) l =>
      wbOr (beqTy sub (.dynTrait (.mk bd tr ta ab) l)) (wbOr (subtermArgsRaw sub ta) (subtermAbindsRaw sub ab))

  def subtermArgsRaw (sub : Ty) : List GenericArg -> Bool
    | [] => false
    | .lt _ :: r | .const _ :: r => subtermArgsRaw sub r
    | .ty u :: r => wbOr (subtermTyRaw sub u) (subtermArgsRaw sub r)

  def subtermAbindsRaw (sub : Ty) : List AssocBinding -> Bool
    | [] => false
    | .mk _ _ u :: r => wbOr (subtermTyRaw sub u) (subtermAbindsRaw sub r)

  def subtermTysRaw (sub : Ty) : List Ty -> Bool
    | [] => false
    | u :: r => wbOr (subtermTyRaw sub u) (subtermTysRaw sub r)
end

def strictSubtermTyRaw (sub : Ty) : Ty -> Bool
  | .prim _ | .tvar _ | .proj .. | .opaqueRef .. | .closureRef .. => false
  | .ref _ _ u | .rawPtr _ u => subtermTyRaw sub u
  | .adt _ args => subtermArgsRaw sub args
  | .fnPtr _ ps ret => wbOr (subtermTyRaw sub ret) (subtermTysRaw sub ps)
  | .dynTrait (.mk _ _ ta ab) _ => wbOr (subtermArgsRaw sub ta) (subtermAbindsRaw sub ab)

def subtermBool (sub sup : Ty) : Bool :=
  wbAnd (tyNoProjNoOpaque sub) (subtermTyRaw sub sup)

def strictSubtermBool (sub sup : Ty) : Bool :=
  wbAnd (tyNoProjNoOpaque sub) (strictSubtermTyRaw sub sup)

def Subterm (sub sup : Ty) : Prop := subtermBool sub sup = true
def StrictSubterm (sub sup : Ty) : Prop := strictSubtermBool sub sup = true

/- 4. Generic zero-axiom graph reachability (`[]` axioms) -/
inductive GraphReach {a : Type} (E : List (Prod a a)) : a -> a -> Prop where
  | refl (x : a) : GraphReach E x x
  | edge {u v w : a} : List.Mem (u, v) E -> GraphReach E v w -> GraphReach E u w

def GraphReachPlus {a : Type} (E : List (Prod a a)) (u v : a) : Prop :=
  exists w, List.Mem (u, w) E /\ GraphReach E w v

def wcMemBy {a : Type} (beq : a -> a -> Bool) (x : a) : List a -> Bool
  | [] => false
  | y :: r => match beq x y with | true => true | false => wcMemBy beq x r

def wcRelaxBy {a : Type} (beq : a -> a -> Bool) (acc : List a) (changed : Bool) :
    List (Prod a a) -> Prod (List a) Bool
  | [] => (acc, changed)
  | (u, v) :: rest =>
    match wcMemBy beq u acc with
    | false => wcRelaxBy beq acc changed rest
    | true =>
      match wcMemBy beq v acc with
      | true => wcRelaxBy beq acc changed rest
      | false => wcRelaxBy beq (v :: acc) true rest

def wcCloseBy {a : Type} (beq : a -> a -> Bool) (E : List (Prod a a)) : Nat -> List a -> List a
  | 0, acc => acc
  | fuel + 1, acc =>
    match wcRelaxBy beq acc false E with
    | (acc', false) => acc'
    | (acc', true) => wcCloseBy beq E fuel acc'

def wcDecReach {a : Type} (beq : a -> a -> Bool) (E : List (Prod a a)) (src dst : a) : Bool :=
  match beq src dst with
  | true => true
  | false => wcMemBy beq dst (wcCloseBy beq E (E.length + 2) [src])

/- 5. Syntactic collectors for projections and opaques (`[]` axioms) -/
mutual
  def collectTyProjs : Ty -> List (Prod Ty AssocKey)
    | .prim _ | .tvar _ => []
    | .ref _ _ u | .rawPtr _ u => collectTyProjs u
    | .adt _ args | .opaqueRef _ args | .closureRef _ args => collectArgsProjs args
    | .proj s tr ta aid ga => (s, (tr, aid)) :: (collectTyProjs s ++ collectArgsProjs ta ++ collectArgsProjs ga)
    | .dynTrait (.mk _ _ ta ab) _ => collectArgsProjs ta ++ collectAbindsProjs ab
    | .fnPtr _ ps ret => collectTysProjs ps ++ collectTyProjs ret

  def collectArgsProjs : List GenericArg -> List (Prod Ty AssocKey)
    | [] => []
    | .lt _ :: r | .const _ :: r => collectArgsProjs r
    | .ty u :: r => collectTyProjs u ++ collectArgsProjs r

  def collectAbindsProjs : List AssocBinding -> List (Prod Ty AssocKey)
    | [] => []
    | .mk _ _ u :: r => collectTyProjs u ++ collectAbindsProjs r

  def collectTysProjs : List Ty -> List (Prod Ty AssocKey)
    | [] => []
    | u :: r => collectTyProjs u ++ collectTysProjs r
end

mutual
  def collectTyOpaqs : Ty -> List OpaqId
    | .prim _ | .tvar _ => []
    | .ref _ _ u | .rawPtr _ u => collectTyOpaqs u
    | .adt _ args | .closureRef _ args => collectArgsOpaqs args
    | .opaqueRef oid args => oid :: collectArgsOpaqs args
    | .proj s _ ta _ ga => collectTyOpaqs s ++ collectArgsOpaqs ta ++ collectArgsOpaqs ga
    | .dynTrait (.mk _ _ ta ab) _ => collectArgsOpaqs ta ++ collectAbindsOpaqs ab
    | .fnPtr _ ps ret => collectTysOpaqs ps ++ collectTyOpaqs ret

  def collectArgsOpaqs : List GenericArg -> List OpaqId
    | [] => []
    | .lt _ :: r | .const _ :: r => collectArgsOpaqs r
    | .ty u :: r => collectTyOpaqs u ++ collectArgsOpaqs r

  def collectAbindsOpaqs : List AssocBinding -> List OpaqId
    | [] => []
    | .mk _ _ u :: r => collectTyOpaqs u ++ collectAbindsOpaqs r

  def collectTysOpaqs : List Ty -> List OpaqId
    | [] => []
    | u :: r => collectTyOpaqs u ++ collectTysOpaqs r
end

def collectPTRProjs : PolyTraitRef -> List (Prod Ty AssocKey)
  | .mk _ _ ta ab => collectArgsProjs ta ++ collectAbindsProjs ab

def collectPTROpaqs : PolyTraitRef -> List OpaqId
  | .mk _ _ ta ab => collectArgsOpaqs ta ++ collectAbindsOpaqs ab

def collectOpaqHiddenProjs (P : Prog) : Nat -> List OpaqId -> List OpaqId -> List AssocKey
  | 0, _, _ => []
  | _, [], _ => []
  | f + 1, oid :: rest, seen =>
    match wcMemNat oid seen with
    | true => collectOpaqHiddenProjs P f rest seen
    | false =>
      let seen' := oid :: seen
      match Nat.blt oid P.opaques.size with
      | false => collectOpaqHiddenProjs P f rest seen'
      | true =>
        let o := opaqAt P oid
        match o.isInline with
        | true => collectOpaqHiddenProjs P f rest seen'
        | false =>
          let ps := (collectTyProjs o.hiddenTy).map Prod.snd
          let more := collectTyOpaqs o.hiddenTy
          ps ++ collectOpaqHiddenProjs P f (more ++ rest) seen'

/- 6. Associated-type dependency graph `AssocDepGraph` & `AssocDepAcyclic` (`C3a`) -/
def assocDepGraphImpl (P : Prog) (im : ImplDef) : List (Prod AssocKey (Prod AssocKey Bool)) :=
  match im.isNeg with
  | true => []
  | false =>
    wcFoldr (fun ab acc =>
      let src : AssocKey := (im.traitId, ab.assoc)
      let direct := (collectTyProjs ab.rhs).map fun p => (src, (p.2, strictSubtermBool p.1 im.selfTy))
      let viaOp := (collectOpaqHiddenProjs P (P.opaques.size + 1) (collectTyOpaqs ab.rhs) []).map fun dst =>
        (src, (dst, false))
      direct ++ viaOp ++ acc) [] im.abinds

def assocDepGraphAux (P : Prog) (i : Nat) : Nat -> List (Prod AssocKey (Prod AssocKey Bool))
  | 0 => []
  | cnt + 1 => assocDepGraphImpl P (implAt P i) ++ assocDepGraphAux P (i + 1) cnt

def assocDepGraph (P : Prog) : List (Prod AssocKey (Prod AssocKey Bool)) :=
  assocDepGraphAux P 0 P.impls.size

def assocFullEdges (P : Prog) : List (Prod AssocKey AssocKey) :=
  (assocDepGraph P).map fun e => (e.1, e.2.1)

def AssocDepEdge (P : Prog) (src dst : AssocKey) (shrink : Bool) : Prop :=
  List.Mem (src, (dst, shrink)) (assocDepGraph P)

def AssocDepGraph (P : Prog) : List (Prod AssocKey (Prod AssocKey Bool)) := assocDepGraph P

def AssocDepReach (P : Prog) (src dst : AssocKey) : Prop :=
  GraphReach (assocFullEdges P) src dst

def AssocDepAcyclic (P : Prog) : Prop :=
  forall src dst, AssocDepEdge P src dst false -> Not (AssocDepReach P dst src)

/- 7. Item-bound dependency graph `ItemBoundDepGraph` & `ItemBoundForbidden` (`C3b`) -/
def wcCollectSuperIds (P : Prog) : Nat -> TraitId -> List TraitId
  | 0, tr => [tr]
  | f + 1, tr =>
    tr :: match Nat.blt tr P.traits.size with
      | false => []
      | true => wcFoldr (fun sup acc => wcCollectSuperIds P f sup.traitId ++ acc) [] (traitAt P tr).supers

def wcPredTraitBounds : Pred -> List (Prod Ty TraitId)
  | .traitBound s (.mk _ tr _ _) => [(s, tr)]
  | .forAll _ body => wcPredTraitBounds body
  | .outlivesLt .. | .outlivesTy .. | .projEq .. | .wf .. | .sized .. | .impossible => []

def wcTraitItemBoundAssocs (P : Prog) (tr : TraitId) : List AssocKey :=
  match Nat.blt tr P.traits.size with
  | false => []
  | true =>
    let rec go (idx : Nat) : List AssocDef -> List AssocKey
      | [] => []
      | ad :: r =>
        match wcListEmpty ad.itemBounds with
        | true => go (idx + 1) r
        | false => (tr, idx) :: go (idx + 1) r
    go 0 (traitAt P tr).assocs

def wcTraitAllItemBoundKeys (P : Prog) (tr : TraitId) : List AssocKey :=
  wcFoldr (fun sid acc => wcTraitItemBoundAssocs P sid ++ acc) [] (wcCollectSuperIds P (P.traits.size + 1) tr)

def ibGraphFromImpl (P : Prog) (im : ImplDef) : List (Prod AssocKey (Prod AssocKey Bool)) :=
  match im.isNeg with
  | true => []
  | false =>
    match Nat.blt im.traitId P.traits.size with
    | false => []
    | true =>
      let td := traitAt P im.traitId
      wcFoldr (fun ab acc =>
        match wcGetOpt td.assocs ab.assoc with
        | none => acc
        | some ad =>
          match wcListEmpty ad.itemBounds with
          | true => acc
          | false =>
            let src : AssocKey := (im.traitId, ab.assoc)
            let cls := im.clauses ++ ad.gatClauses
            let edges := wcFoldr (fun c a1 =>
              wcFoldr (fun st a2 =>
                let sh := strictSubtermBool st.1 im.selfTy
                let keys := wcTraitAllItemBoundKeys P st.2
                (keys.map fun k => (src, (k, sh))) ++ a2) a1 (wcPredTraitBounds c)) [] cls
            edges ++ acc) [] im.abinds

def ibGraphFromTrait (P : Prog) (tr : TraitId) : List (Prod AssocKey (Prod AssocKey Bool)) :=
  match Nat.blt tr P.traits.size with
  | false => []
  | true =>
    let rec go (aid : Nat) : List AssocDef -> List (Prod AssocKey (Prod AssocKey Bool))
      | [] => []
      | ad :: r =>
        let src : AssocKey := (tr, aid)
        let es := wcFoldr (fun ib a1 =>
          wcFoldr (fun st a2 =>
            let keys := wcTraitAllItemBoundKeys P st.2
            (keys.map fun k => (src, (k, false))) ++ a2) a1 (wcPredTraitBounds ib)) [] ad.itemBounds
        es ++ go (aid + 1) r
    go 0 (traitAt P tr).assocs

def ibGraphImplsAux (P : Prog) (i : Nat) : Nat -> List (Prod AssocKey (Prod AssocKey Bool))
  | 0 => []
  | cnt + 1 => ibGraphFromImpl P (implAt P i) ++ ibGraphImplsAux P (i + 1) cnt

def ibGraphTraitsAux (P : Prog) (i : Nat) : Nat -> List (Prod AssocKey (Prod AssocKey Bool))
  | 0 => []
  | cnt + 1 => ibGraphFromTrait P i ++ ibGraphTraitsAux P (i + 1) cnt

def itemBoundDepGraph (P : Prog) : List (Prod AssocKey (Prod AssocKey Bool)) :=
  ibGraphImplsAux P 0 P.impls.size ++ ibGraphTraitsAux P 0 P.traits.size

def ItemBoundDepGraph (P : Prog) : List (Prod AssocKey (Prod AssocKey Bool)) := itemBoundDepGraph P

def ibFullEdges (P : Prog) : List (Prod AssocKey AssocKey) :=
  (itemBoundDepGraph P).map fun e => (e.1, e.2.1)

def ItemBoundForbidden (P : Prog) (im : ImplDef) (aid : AssocId)
    (tr' : TraitId) (aid' : AssocId) (subj : Ty) : Prop :=
  Not (StrictSubterm subj im.selfTy) /\
  ((tr' = im.traitId /\ aid' = aid) \/
   GraphReach (ibFullEdges P) (tr', aid') (im.traitId, aid))

def NoSelfItemBoundElab (P : Prog) (im : ImplDef) (aid : AssocId)
    (allowed : TraitId -> AssocId -> Ty -> Prop) : Prop :=
  forall tr' aid' subj, ItemBoundForbidden P im aid tr' aid' subj -> Not (allowed tr' aid' subj)

def allItemBoundKeysAux (P : Prog) (i : Nat) : Nat -> List AssocKey
  | 0 => []
  | cnt + 1 => wcTraitItemBoundAssocs P i ++ allItemBoundKeysAux P (i + 1) cnt

def buildItemBoundForbidMask (P : Prog) (im : ImplDef) (aid : AssocId) : List AssocKey :=
  let target : AssocKey := (im.traitId, aid)
  let edges := ibFullEdges P
  let allK := allItemBoundKeysAux P 0 P.traits.size
  target :: allK.filter (fun k => wcDecReach beqAssocKey edges k target)

def itemBoundAllowedBool (P : Prog) (im : ImplDef) (aid : AssocId)
    (tr' : TraitId) (aid' : AssocId) (subj : Ty) : Bool :=
  match strictSubtermBool subj im.selfTy with
  | true => true
  | false =>
    let target : AssocKey := (im.traitId, aid)
    let k : AssocKey := (tr', aid')
    wbNot (wbOr (beqAssocKey k target) (wcDecReach beqAssocKey (ibFullEdges P) k target))

/- 8. Unified opaque/assoc dependency graph `OpaqAssocGraph` & `OpaqueDepAcyclic` (`C3c`) -/
inductive OpaqAssocNode where
  | opaq (oid : OpaqId)
  | assoc (tr : TraitId) (aid : AssocId)
  deriving DecidableEq, Repr, BEq, Inhabited

def beqOpaqAssocNode : OpaqAssocNode -> OpaqAssocNode -> Bool
  | .opaq a => fun | .opaq b => Nat.beq a b | .assoc _ _ => false
  | .assoc t1 a1 => fun | .assoc t2 a2 => wbAnd (Nat.beq t1 t2) (Nat.beq a1 a2) | .opaq _ => false

def wcIsTvar : Ty -> Bool
  | .tvar _ => true
  | .prim _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false

def opaqBoundAssocEdges (P : Prog) (oid : OpaqId) (o : OpaqueDef) (pt : PolyTraitRef) :
    List (Prod OpaqAssocNode OpaqAssocNode) :=
  let tr' := pt.traitId
  let hTy := eraseTy o.hiddenTy
  let hArgs := eraseArgs pt.args
  let isTv := wcIsTvar o.hiddenTy
  let rec go (i : Nat) : Nat -> List (Prod OpaqAssocNode OpaqAssocNode)
    | 0 => []
    | cnt + 1 =>
      let im := implAt P i
      let cur := match wbAnd (wbNot im.isNeg) (Nat.beq im.traitId tr') with
        | false => []
        | true =>
          match wbOr isTv (wbQueryMayOverlapImpl im hTy hArgs) with
          | false => []
          | true => im.abinds.map fun ab => (OpaqAssocNode.opaq oid, OpaqAssocNode.assoc tr' ab.assoc)
      cur ++ go (i + 1) cnt
  go 0 P.impls.size

def opaqNodeEdgesAux (P : Prog) (oid : Nat) : Nat -> List (Prod OpaqAssocNode OpaqAssocNode)
  | 0 => []
  | cnt + 1 =>
    let o := opaqAt P oid
    let cur := match o.isInline with
      | true => []
      | false =>
        let oOps := (collectTyOpaqs o.hiddenTy ++ wcFoldr (fun pt acc => collectPTROpaqs pt ++ acc) [] o.bounds).map
          fun oid' => (OpaqAssocNode.opaq oid, OpaqAssocNode.opaq oid')
        let oPrs := (collectTyProjs o.hiddenTy ++ wcFoldr (fun pt acc => collectPTRProjs pt ++ acc) [] o.bounds).map
          fun p => (OpaqAssocNode.opaq oid, OpaqAssocNode.assoc p.2.1 p.2.2)
        let oBnds := wcFoldr (fun pt acc => opaqBoundAssocEdges P oid o pt ++ acc) [] o.bounds
        oOps ++ oPrs ++ oBnds
    cur ++ opaqNodeEdgesAux P (oid + 1) cnt

def assocToOpaqEdgesAux (P : Prog) (i : Nat) : Nat -> List (Prod OpaqAssocNode OpaqAssocNode)
  | 0 => []
  | cnt + 1 =>
    let im := implAt P i
    let cur := match im.isNeg with
      | true => []
      | false =>
        wcFoldr (fun ab acc =>
          ((collectTyOpaqs ab.rhs).map fun oid' =>
            (OpaqAssocNode.assoc im.traitId ab.assoc, OpaqAssocNode.opaq oid')) ++ acc) [] im.abinds
    cur ++ assocToOpaqEdgesAux P (i + 1) cnt

def assocNonShrinkOpaqEdges (P : Prog) : List (Prod OpaqAssocNode OpaqAssocNode) :=
  wcFoldr (fun e acc =>
    match e.2.2 with
    | true => acc
    | false => (OpaqAssocNode.assoc e.1.1 e.1.2, OpaqAssocNode.assoc e.2.1.1 e.2.1.2) :: acc) [] (assocDepGraph P)

def opaqAssocGraph (P : Prog) : List (Prod OpaqAssocNode OpaqAssocNode) :=
  opaqNodeEdgesAux P 0 P.opaques.size ++ assocToOpaqEdgesAux P 0 P.impls.size ++ assocNonShrinkOpaqEdges P

def OpaqAssocGraph (P : Prog) : List (Prod OpaqAssocNode OpaqAssocNode) := opaqAssocGraph P

def OpaqueDepAcyclic (P : Prog) : Prop :=
  forall oid, oid < P.opaques.size -> (opaqAt P oid).isInline = false ->
    forall v, List.Mem (OpaqAssocNode.opaq oid, v) (opaqAssocGraph P) ->
      Not (GraphReach (opaqAssocGraph P) v (OpaqAssocNode.opaq oid))

def OpaqueNoSelfCycle (P : Prog) : Prop :=
  forall oid, oid < P.opaques.size -> (opaqAt P oid).isInline = false ->
    Not (GraphReachPlus (opaqAssocGraph P) (OpaqAssocNode.opaq oid) (OpaqAssocNode.opaq oid))

/- 9. Combined static Wall C well-formedness predicate -/
def WallCStaticOk (P : Prog) : Prop :=
  AutoTraitHygiene P /\ AssocDepAcyclic P /\ OpaqueDepAcyclic P

/- 10. Step-indexed semantic GFP model & productive coinductive derivations (`C4`) -/
def instErasedTy (eargs : List ErasedArg) (t : Ty) : ErasedTy :=
  wbApplyETy (fun k => listGet (wbEArgsTys eargs) k (.tvar k)) (eraseTy t)

def MatchErasedImplHeader (im : ImplDef) (et : ErasedTy) (sigma : Nat -> ErasedTy) : Prop :=
  (forall k, im.arityTy <= k -> sigma k = .tvar k) /\
  wbApplyETy sigma (eraseTy im.selfTy) = et /\
  im.targs = []

abbrev AutoClauseAt (P : Prog) (tr : TraitId) (cur : ErasedTy -> Prop)
    (sigma : Nat -> ErasedTy) (c : Pred) : Prop :=
  (forall s, c = .traitBound s (.mk .empty tr [] []) -> cur (wbApplyETy sigma (eraseTy s))) /\
  (forall s tr', Not (tr' = tr) -> c = .traitBound s (.mk .empty tr' [] []) ->
    erasedEntailsSpecSafe P [] 12 (.traitBound (wbApplyETy sigma (eraseTy s)) tr' []) = true)

inductive DerivesStep (P : Prog) (tr : TraitId) : List ErasedTy -> ErasedTy -> Prop where
  | coindHit {H : List ErasedTy} (et : ErasedTy) :
      List.Mem et H ->
      DerivesStep P tr H et
  | prim {H : List ErasedTy} (pr : Prim) :
      Not (HasMatchingNegImpl P (.prim pr) tr) ->
      Not (HasMatchingPosImpl P (.prim pr) tr) ->
      DerivesStep P tr H (.prim pr)
  | fnPtr {H : List ErasedTy} (ps : List ErasedTy) (ret : ErasedTy) :
      Not (HasMatchingNegImpl P (.fnPtr ps ret) tr) ->
      Not (HasMatchingPosImpl P (.fnPtr ps ret) tr) ->
      DerivesStep P tr H (.fnPtr ps ret)
  | ref {H : List ErasedTy} (m : Mut) (u : ErasedTy) :
      Not (HasMatchingNegImpl P (.ref m u) tr) ->
      Not (HasMatchingPosImpl P (.ref m u) tr) ->
      DerivesStep P tr H u ->
      DerivesStep P tr H (.ref m u)
  | rawPtr {H : List ErasedTy} (m : Mut) (u : ErasedTy) :
      Not (HasMatchingNegImpl P (.rawPtr m u) tr) ->
      Not (HasMatchingPosImpl P (.rawPtr m u) tr) ->
      DerivesStep P tr H u ->
      DerivesStep P tr H (.rawPtr m u)
  | closureRef {H : List ErasedTy} (cid : ClosId) (args : List ErasedArg) (k : ClosureDef) :
      arrGet? P.closures cid = some k ->
      Not (HasMatchingNegImpl P (.closureRef cid args) tr) ->
      Not (HasMatchingPosImpl P (.closureRef cid args) tr) ->
      (forall u, List.Mem u k.captures -> DerivesStep P tr H (instErasedTy args u)) ->
      DerivesStep P tr H (.closureRef cid args)
  | adt {H : List ErasedTy} (id : AdtId) (args : List ErasedArg) (a : AdtDef) :
      arrGet? P.adts id = some a ->
      Not (HasMatchingNegImpl P (.adt id args) tr) ->
      Not (HasMatchingPosImpl P (.adt id args) tr) ->
      (forall f, List.Mem f (a.fields ++ a.phantom) -> DerivesStep P tr H (instErasedTy args f)) ->
      DerivesStep P tr H (.adt id args)
  | manualPos {H : List ErasedTy} (et : ErasedTy) (imIdx : Nat) (im : ImplDef) (sigma : Nat -> ErasedTy) :
      arrGet? P.impls imIdx = some im ->
      im.isNeg = false -> im.traitId = tr ->
      Not (HasMatchingNegImpl P et tr) ->
      MatchErasedImplHeader im et sigma ->
      (forall c s, List.Mem c im.clauses -> c = .traitBound s (.mk .empty tr [] []) ->
        DerivesStep P tr [] (wbApplyETy sigma (eraseTy s))) ->
      (forall c s tr', List.Mem c im.clauses -> Not (tr' = tr) ->
        c = .traitBound s (.mk .empty tr' [] []) ->
        erasedEntailsSpecSafe P [] 12 (.traitBound (wbApplyETy sigma (eraseTy s)) tr' []) = true) ->
      DerivesStep P tr H et
  | dynTrait {H : List ErasedTy} (tr1 : TraitId) (ta : List ErasedArg) (ab : List ErasedAbind) :
      Not (HasMatchingNegImpl P (.dynTrait tr1 ta ab) tr) ->
      Not (HasMatchingPosImpl P (.dynTrait tr1 ta ab) tr) ->
      isSupertrait P tr1 tr ->
      DerivesStep P tr H (.dynTrait tr1 ta ab)

def DerivesAutoClosed (P : Prog) (tr : TraitId) (root : ErasedTy) : Prop :=
  exists H : List ErasedTy,
    (forall h, List.Mem h H ->
      exists id args a,
        h = .adt id args /\
        arrGet? P.adts id = some a /\
        Not (HasMatchingNegImpl P h tr) /\
        Not (HasMatchingPosImpl P h tr) /\
        forall f, List.Mem f (a.fields ++ a.phantom) -> DerivesStep P tr H (instErasedTy args f)) /\
    DerivesStep P tr H root

/-- Single step-level semantic validity at step `n + 1` parameterized by `prev` (step `n`).
    Structural ADT fields step down to `prev` (productive); peels & manual impls stay inductive. -/
inductive AutoValidAt (P : Prog) (tr : TraitId) (prev : ErasedTy -> Prop) : ErasedTy -> Prop where
  | prim (pr : Prim) :
      Not (HasMatchingNegImpl P (.prim pr) tr) ->
      Not (HasMatchingPosImpl P (.prim pr) tr) ->
      AutoValidAt P tr prev (.prim pr)
  | fnPtr (ps : List ErasedTy) (ret : ErasedTy) :
      Not (HasMatchingNegImpl P (.fnPtr ps ret) tr) ->
      Not (HasMatchingPosImpl P (.fnPtr ps ret) tr) ->
      AutoValidAt P tr prev (.fnPtr ps ret)
  | ref (m : Mut) (u : ErasedTy) :
      Not (HasMatchingNegImpl P (.ref m u) tr) ->
      Not (HasMatchingPosImpl P (.ref m u) tr) ->
      AutoValidAt P tr prev u ->
      AutoValidAt P tr prev (.ref m u)
  | rawPtr (m : Mut) (u : ErasedTy) :
      Not (HasMatchingNegImpl P (.rawPtr m u) tr) ->
      Not (HasMatchingPosImpl P (.rawPtr m u) tr) ->
      AutoValidAt P tr prev u ->
      AutoValidAt P tr prev (.rawPtr m u)
  | closureRef (cid : ClosId) (args : List ErasedArg) (k : ClosureDef) :
      arrGet? P.closures cid = some k ->
      Not (HasMatchingNegImpl P (.closureRef cid args) tr) ->
      Not (HasMatchingPosImpl P (.closureRef cid args) tr) ->
      (forall u, List.Mem u k.captures -> AutoValidAt P tr prev (instErasedTy args u)) ->
      AutoValidAt P tr prev (.closureRef cid args)
  | adt (id : AdtId) (args : List ErasedArg) (a : AdtDef) :
      arrGet? P.adts id = some a ->
      Not (HasMatchingNegImpl P (.adt id args) tr) ->
      Not (HasMatchingPosImpl P (.adt id args) tr) ->
      (forall f, List.Mem f (a.fields ++ a.phantom) -> prev (instErasedTy args f)) ->
      AutoValidAt P tr prev (.adt id args)
  | manualPos (et : ErasedTy) (imIdx : Nat) (im : ImplDef) (sigma : Nat -> ErasedTy) :
      arrGet? P.impls imIdx = some im ->
      im.isNeg = false -> im.traitId = tr ->
      Not (HasMatchingNegImpl P et tr) ->
      MatchErasedImplHeader im et sigma ->
      (forall c s, List.Mem c im.clauses -> c = .traitBound s (.mk .empty tr [] []) ->
        AutoValidAt P tr prev (wbApplyETy sigma (eraseTy s))) ->
      (forall c s tr', List.Mem c im.clauses -> Not (tr' = tr) ->
        c = .traitBound s (.mk .empty tr' [] []) ->
        erasedEntailsSpecSafe P [] 12 (.traitBound (wbApplyETy sigma (eraseTy s)) tr' []) = true) ->
      AutoValidAt P tr prev et
  | dynTrait (tr1 : TraitId) (ta : List ErasedArg) (ab : List ErasedAbind) :
      Not (HasMatchingNegImpl P (.dynTrait tr1 ta ab) tr) ->
      Not (HasMatchingPosImpl P (.dynTrait tr1 ta ab) tr) ->
      isSupertrait P tr1 tr ->
      AutoValidAt P tr prev (.dynTrait tr1 ta ab)

/-- Step-indexed semantic greatest fixed point approximants (require `AutoTraitEligible` at `n >= 1`). -/
def AutoValidN (P : Prog) (tr : TraitId) : Nat -> ErasedTy -> Prop
  | 0     => fun _ => True
  | n + 1 => fun et => AutoTraitEligible (traitAt P tr) /\ AutoValidAt P tr (AutoValidN P tr n) et

/-- Semantic greatest fixed point: valid at every finite observation depth `n`. -/
def AutoValidGfp (P : Prog) (tr : TraitId) (et : ErasedTy) : Prop :=
  forall n : Nat, AutoValidN P tr n et

/-- Finite chain of structural ADT field steps (unoverridden by explicit positive impls). -/
inductive AdtFieldChain (P : Prog) (tr : TraitId) : Nat -> ErasedTy -> ErasedTy -> Prop where
  | refl (et : ErasedTy) : AdtFieldChain P tr 0 et et
  | step {d : Nat} {id : AdtId} {args : List ErasedArg} {a : AdtDef} {f : Ty} {etBad : ErasedTy} :
      arrGet? P.adts id = some a ->
      Not (HasMatchingPosImpl P (.adt id args) tr) ->
      List.Mem f (a.fields ++ a.phantom) ->
      AdtFieldChain P tr d (instErasedTy args f) etBad ->
      AdtFieldChain P tr (d + 1) (.adt id args) etBad

/-- Characterization of self-cyclic manual auto-trait impls (#149743 `MyCell`/`MyPin`). -/
def OnlySelfCyclicManualImpl (P : Prog) (tr : TraitId) (et : ErasedTy) : Prop :=
  HasMatchingPosImpl P et tr /\
  forall imIdx im sigma,
    arrGet? P.impls imIdx = some im ->
    im.isNeg = false -> im.traitId = tr ->
    MatchErasedImplHeader im et sigma ->
    exists s, List.Mem (.traitBound s (.mk .empty tr [] [])) im.clauses /\
      wbApplyETy sigma (eraseTy s) = et

/-- Characterization of projection-masked recursive ADTs (#149743 `Weird<Identity>`). -/
def WeirdProjAdt (P : Prog) (tr : TraitId) (et : ErasedTy) : Prop :=
  exists id args a f s tr' ta' aid' ga',
    et = .adt id args /\
    arrGet? P.adts id = some a /\
    Not (HasMatchingPosImpl P et tr) /\
    List.Mem f (a.fields ++ a.phantom) /\
    instErasedTy args f = .proj s tr' ta' aid' ga' /\
    Not (HasMatchingPosImpl P (.proj s tr' ta' aid' ga') tr)

end MiniRustTy
