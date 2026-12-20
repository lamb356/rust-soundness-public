/-
  MiniRustTy.WallC.Checker
  Zero-axiom computable Wall C checker:
  - Static checks (`checkAutoTraitHygiene`, `checkAssocDepAcyclic`,
    `checkOpaqueDepAcyclic`)
  - Erased Wall C resolver (`checkAutoErased`, `wallCResolveErased`,
    `wallCResolve`, `wallCResolver`, `wallCTraitSystem : TraitSystem P`)
  - Wall C judgment engine (`EngCoreWC`, guarded recursive ADT WF, productive
    coinductive auto-trait solving, bounded/self-excluded item-bound
    elaboration, rigid non-self opaque checking)
  - Full program checker (`checkProgWallCDetailed`, `checkProgWallC`)
  Imports ONLY WallC.Productivity, WallB.Checker, and Checker.Engine
  (ZERO proof imports; strictly `[]` axioms on every exported definition!).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallC.Productivity
import MiniRustTy.WallB.Checker
import MiniRustTy.Checker.Engine

namespace MiniRustTy

/- 1. Zero-axiom static Wall C checks (`[]` axioms) -/
def checkAutoTraitHygiene (p : Prog) : Bool :=
  wbAll (fun tid =>
    let td := traitAt p tid
    match td.isAuto with
    | false => true
    | true => autoTraitShapeBool td) (rangeList 0 p.traits.size)

def checkAssocDepAcyclic (p : Prog) : Bool :=
  let g := assocDepGraph p
  let full := assocFullEdges p
  wbAll (fun e =>
    match e.2.2 with
    | true => true
    | false => wbNot (wcDecReach beqAssocKey full e.2.1 e.1)) g

def checkOpaqueDepAcyclic (p : Prog) : Bool :=
  let edges := opaqAssocGraph p
  wbAll (fun e =>
    match e.1 with
    | .assoc _ _ => true
    | .opaq oid =>
      match wbAnd (Nat.blt oid p.opaques.size) (wbNot (opaqAt p oid).isInline) with
      | false => true
      | true => wbNot (wcDecReach beqOpaqAssocNode edges e.2 e.1)) edges

/- 2. Erased Wall C resolution (`wallCResolver`, `wallCTraitSystem`, `[]` axioms) -/
mutual
  def collectETyOpaqs : ErasedTy -> List OpaqId
    | .prim _ | .tvar _ => []
    | .ref _ u | .rawPtr _ u => collectETyOpaqs u
    | .adt _ xs | .closureRef _ xs => collectEArgsOpaqs xs
    | .opaqueRef oid xs => oid :: collectEArgsOpaqs xs
    | .proj s _ ta _ ga => collectETyOpaqs s ++ collectEArgsOpaqs ta ++ collectEArgsOpaqs ga
    | .dynTrait _ ta ab => collectEArgsOpaqs ta ++ collectEAbOpaqs ab
    | .fnPtr ps r => collectETysOpaqs ps ++ collectETyOpaqs r

  def collectEArgsOpaqs : List ErasedArg -> List OpaqId
    | [] => []
    | .const _ :: r => collectEArgsOpaqs r
    | .ty t :: r => collectETyOpaqs t ++ collectEArgsOpaqs r

  def collectEAbOpaqs : List ErasedAbind -> List OpaqId
    | [] => []
    | (_, (_, t)) :: r => collectETyOpaqs t ++ collectEAbOpaqs r

  def collectETysOpaqs : List ErasedTy -> List OpaqId
    | [] => []
    | t :: r => collectETyOpaqs t ++ collectETysOpaqs r
end

def wcOpaqRigidBlocked (p : Prog) (rigidOpaq : Option OpaqId) (oid : OpaqId) : Bool :=
  match rigidOpaq with
  | none => false
  | some rid =>
    wbOr (Nat.beq oid rid)
      (wcDecReach beqOpaqAssocNode (opaqAssocGraph p) (.opaq oid) (.opaq rid))

def wcOpaqImpliesTrait (p : Prog) (rigidOpaq : Option OpaqId) (queryOpaqs : List OpaqId)
    (es : ErasedTy) (tr : TraitId) (ea : List ErasedArg) : Bool :=
  match es with
  | .opaqueRef oid eargs =>
    match wbAnd (wcMemNat oid queryOpaqs)
            (wbAnd (Nat.blt oid p.opaques.size) (wbNot (wcOpaqRigidBlocked p rigidOpaq oid))) with
    | false => false
    | true =>
      let o := opaqAt p oid
      let sig : Nat -> ErasedTy := fun k => listGet (wbEArgsTys eargs) k (.tvar k)
      wbAny (fun pt => match pt with
        | .mk (.mk 0 []) btr bargs _ =>
          wbSuperChain p es tr ea (p.traits.size + 1) btr (wbApplyEArgs sig (eraseArgs bargs))
        | .mk (.mk 0 (_ :: _)) _ _ _ | .mk (.mk (_ + 1) _) _ _ _ => false) o.bounds
  | .prim _ | .ref .. | .rawPtr .. | .adt .. | .tvar _
  | .proj .. | .dynTrait .. | .fnPtr .. | .closureRef .. => false

def wcAutoEligibleAt (p : Prog) (tr : TraitId) : Bool :=
  match Nat.blt tr p.traits.size with
  | false => false
  | true => autoTraitEligibleBool (traitAt p tr)

def checkAutoErasedAux (p : Prog) (eD : List ErasedPred) (rigidOpaq : Option OpaqId)
    (queryOpaqs : List OpaqId) (entFn : ErasedPred -> Bool) (seen : List ErasedTy) :
    Nat -> ErasedTy -> TraitId -> Bool
  | 0, _, _ => false
  | fuel + 1, es, tr =>
    match wbAny (wbEDImpliesTrait p es tr []) eD with
    | true => true
    | false =>
      match hasMatchingNegImplBool p es tr with
      | true => false
      | false =>
        match hasMatchingPosImplBool p es tr with
        | true =>
          wbAny (fun im =>
            match wbAnd (wbNot im.isNeg) (Nat.beq im.traitId tr) with
            | false => false
            | true =>
              match matchErasedTy im.arityTy (eraseTy im.selfTy) es [] with
              | none => false
              | some e1 =>
                match matchErasedArgs im.arityTy (eraseArgs im.targs) [] e1 with
                | none => false
                | some e2 =>
                  wbAll (fun c => entFn (wbApplyEPred (wbEnvLookup im.arityTy e2) (erasePred c))) im.clauses)
            p.impls.toList
        | false =>
          match es with
          | .prim _ | .fnPtr _ _ => true
          | .dynTrait tr1 _ _ => engCheckSupertrait p tr1 tr
          | .ref _ u | .rawPtr _ u => checkAutoErasedAux p eD rigidOpaq queryOpaqs entFn seen fuel u tr
          | .closureRef cid eargs =>
            match engClos p cid with
            | none => false
            | some k => wbAll (fun u => checkAutoErasedAux p eD rigidOpaq queryOpaqs entFn seen fuel (instErasedTy eargs u) tr) k.captures
          | .adt aid eargs =>
            match wcMemETy (.adt aid eargs) seen with
            | true => true
            | false =>
              match engAdt p aid with
              | none => false
              | some a =>
                let seen' := (.adt aid eargs) :: seen
                wbAll (fun f => checkAutoErasedAux p eD rigidOpaq queryOpaqs entFn seen' fuel (instErasedTy eargs f) tr) (a.fields ++ a.phantom)
          | .opaqueRef _ _ => wcOpaqImpliesTrait p rigidOpaq queryOpaqs es tr []
          | .tvar _ | .proj .. => false

def erasedEntailsWallC (p : Prog) (eD : List ErasedPred) (rigidOpaq : Option OpaqId)
    (queryOpaqs : List OpaqId) : Nat -> ErasedPred -> Bool
  | 0, _ => false
  | _ + 1, .other => true
  | fuel + 1, .sized et => erasedEntailsSized p eD (fuel + 1) et
  | fuel + 1, .traitBound es tr ea =>
    match wbOr (wbAny (wbEDImpliesTrait p es tr ea) eD) (wcOpaqImpliesTrait p rigidOpaq queryOpaqs es tr ea) with
    | true => true
    | false =>
      match wbAnd (wcListEmpty ea) (wcAutoEligibleAt p tr) with
      | true => checkAutoErasedAux p eD rigidOpaq queryOpaqs (erasedEntailsWallC p eD rigidOpaq queryOpaqs fuel) [] 32 es tr
      | false =>
        wbAny (fun im =>
          match wbAnd (wbNot im.isNeg) (Nat.beq im.traitId tr) with
          | false => false
          | true =>
            match matchErasedTy im.arityTy (eraseTy im.selfTy) es [] with
            | none => false
            | some e1 =>
              match matchErasedArgs im.arityTy (eraseArgs im.targs) ea e1 with
              | none => false
              | some e2 =>
                wbAll (fun c => erasedEntailsWallC p eD rigidOpaq queryOpaqs fuel
                  (wbApplyEPred (wbEnvLookup im.arityTy e2) (erasePred c))) im.clauses)
          p.impls.toList

def checkAutoErased (p : Prog) (eD : List ErasedPred) (seen : List ErasedTy)
    (es : ErasedTy) (tr : TraitId) : Bool :=
  let qOps := collectETyOpaqs es
  match wcAutoEligibleAt p tr with
  | false => false
  | true => checkAutoErasedAux p eD none qOps (erasedEntailsWallC p eD none qOps 10) seen 32 es tr

def wallCCandClausesOk (p : Prog) (rigidOpaq : Option OpaqId) (queryOpaqs : List OpaqId)
    (eD : List ErasedPred) (im : ImplDef) (e2 : List (Prod Nat ErasedTy)) : Bool :=
  wbAll (fun q =>
    match wbEPredIsSpec (erasePred q) with
    | false => true
    | true => erasedEntailsWallC p eD rigidOpaq queryOpaqs 10 (wbApplyEPred (wbEnvLookup im.arityTy e2) (erasePred q))) im.clauses

def wallCCandidateBool (p : Prog) (rigidOpaq : Option OpaqId) (eD : List ErasedPred)
    (es : ErasedTy) (tr : TraitId) (ea : List ErasedArg) (i : Nat) : Bool :=
  let qOps := collectETyOpaqs es ++ collectEArgsOpaqs ea
  match Nat.blt i p.impls.size with
  | false => false
  | true =>
    let im := implAt p i
    match wbAnd (wbNot im.isNeg) (Nat.beq im.traitId tr) with
    | false => false
    | true =>
      match matchErasedTy im.arityTy (eraseTy im.selfTy) es [] with
      | none => false
      | some e1 =>
        match matchErasedArgs im.arityTy (eraseArgs im.targs) ea e1 with
        | none => false
        | some e2 => wallCCandClausesOk p rigidOpaq qOps eD im e2

def wallCResolveErased (p : Prog) (rigidOpaq : Option OpaqId) (eD : List ErasedPred)
    (es : ErasedTy) (tr : TraitId) (ea : List ErasedArg) : Option Nat :=
  let ms := (rangeList 0 p.impls.size).filter (wallCCandidateBool p rigidOpaq eD es tr ea)
  wallBFindMin p ms ms

def wallCResolve (p : Prog) (G : Ctx) (D : Delta) (b : Bias)
    (selfTy : Ty) (tr : TraitId) (args : List GenericArg) : Option Nat :=
  let _ := b
  wallCResolveErased p G.rigidOpaq (eraseDelta D) (eraseTy selfTy) tr (eraseArgs args)

def wallCResolver (p : Prog) : EngResolver :=
  { resolve := wallCResolve p
    assocOf := fun id s ta aid ga => wallBAssocOf p id (eraseTy s) (eraseArgs ta) aid ga
    assocOwner := fun id aid s ta => wallBAssocOwner p id (eraseTy s) (eraseArgs ta) aid }

def wallCTraitSystem (p : Prog) : TraitSystem p where
  ImplId := Prod Nat (Prod ErasedTy (List ErasedArg))
  resolve := fun G D b selfTy tr args =>
    match wallCResolve p G D b selfTy tr args with
    | none => none
    | some id => some (id, (eraseTy selfTy, eraseArgs args))
  assocOf := fun id aid gargs => wallBAssocOf p id.1 id.2.1 id.2.2 aid gargs
  erasureCompat := fun G D b t1 t2 tr args id1 id2 her h1 h2 => by
    have hEq : wallCResolve p G D b t1 tr args = wallCResolve p G D b t2 tr args :=
      congrArg (fun x => wallCResolveErased p G.rigidOpaq (eraseDelta D) x tr (eraseArgs args)) her
    cases hr : wallCResolve p G D b t1 tr args with
    | none => simp only [hr] at h1; exact nomatch h1
    | some n =>
      simp only [hr] at h1; rw [hr] at hEq; simp only [<- hEq] at h2
      cases h1; cases h2; exact congrArg (fun x => (n, (x, eraseArgs args))) her
  anchorCoherent := fun _ _ _ _ _ _ _ _ aid gargs _ _ hid =>
    congrArg (fun id => wallBAssocOf p id.1 id.2.1 id.2.2 aid gargs) hid

/- 3. Bounded item-bound elaboration & projection-depth helpers (`[]` axioms) -/
mutual
  def wcTyProjDepth : Ty -> Nat
    | .prim _ | .tvar _ => 0
    | .ref _ _ u | .rawPtr _ u => wcTyProjDepth u
    | .adt _ xs | .opaqueRef _ xs | .closureRef _ xs => wcArgsProjDepth xs
    | .proj s _ ta _ ga => 1 + wcNatMax (wcTyProjDepth s) (wcNatMax (wcArgsProjDepth ta) (wcArgsProjDepth ga))
    | .dynTrait (.mk _ _ ta ab) _ => wcNatMax (wcArgsProjDepth ta) (wcAbindsProjDepth ab)
    | .fnPtr _ ps ret => wcNatMax (wcTysProjDepth ps) (wcTyProjDepth ret)

  def wcArgsProjDepth : List GenericArg -> Nat
    | [] => 0
    | .lt _ :: r | .const _ :: r => wcArgsProjDepth r
    | .ty t :: r => wcNatMax (wcTyProjDepth t) (wcArgsProjDepth r)

  def wcAbindsProjDepth : List AssocBinding -> Nat
    | [] => 0
    | .mk _ _ t :: r => wcNatMax (wcTyProjDepth t) (wcAbindsProjDepth r)

  def wcTysProjDepth : List Ty -> Nat
    | [] => 0
    | t :: r => wcNatMax (wcTyProjDepth t) (wcTysProjDepth r)
end

def wcPredProjDepth : Pred -> Nat
  | .outlivesLt _ _ | .impossible => 0
  | .outlivesTy t _ | .wf t | .sized t => wcTyProjDepth t
  | .traitBound s (.mk _ _ ta ab) => wcNatMax (wcTyProjDepth s) (wcNatMax (wcArgsProjDepth ta) (wcAbindsProjDepth ab))
  | .projEq s _ ta _ ga rhs => 1 + wcNatMax (wcTyProjDepth s) (wcNatMax (wcTyProjDepth rhs) (wcNatMax (wcArgsProjDepth ta) (wcArgsProjDepth ga)))
  | .forAll _ body => wcPredProjDepth body

def wcDeltaProjDepth : Delta -> Nat
  | [] => 0
  | q :: r => wcNatMax (wcPredProjDepth q) (wcDeltaProjDepth r)

def wcProjSpineHasKey (tr : TraitId) (aid : AssocId) : Ty -> Bool
  | .proj s tr0 _ aid0 _ =>
    match wbAnd (Nat.beq tr0 tr) (Nat.beq aid0 aid) with
    | true => true
    | false => wcProjSpineHasKey tr aid s
  | .prim _ | .tvar _ | .ref .. | .rawPtr .. | .adt ..
  | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false

def wcAssocItemBoundPreds (p : Prog) (cfg : EngWallCConfig) (capDepth : Nat)
    (s : Ty) (tr : TraitId) (ta : List GenericArg) : List Pred :=
  match engTrait p tr with
  | none => []
  | some td =>
    let rec go (aid : Nat) : List AssocDef -> List Pred
      | [] => []
      | ad :: r =>
        let skipAr := wbNot (wbAnd (Nat.beq ad.arityLt 0) (Nat.beq ad.arityTy 0))
        let skipForbid := match cfg.forbidIB with
          | none => false
          | some (_, (_, (self0, fkeys))) =>
            wbAnd (wcMemAssocKey (tr, aid) fkeys) (wbNot (strictSubtermBool s self0))
        let skipBound := match cfg.boundElab with
          | false => false
          | true => wbOr (wbNot (Nat.blt (wcTyProjDepth s) capDepth)) (wcProjSpineHasKey tr aid s)
        let cur := match wbOr skipAr (wbOr skipForbid skipBound) with
          | true => []
          | false => substItemPreds (engArgsLts ta) (engTraitSubstTys s ta) ad.itemBounds
        cur ++ go (aid + 1) r
    go 0 td.assocs

def wcElabOne (p : Prog) (cfg : EngWallCConfig) (capDepth : Nat) (q : Pred) : List Pred :=
  match q with
  | .traitBound s (.mk (.mk 0 []) tr ta _) =>
    (match engTrait p tr with
      | none => []
      | some td => engMap (fun sup => Pred.traitBound s (substItemPTR (engArgsLts ta) (engTraitSubstTys s ta) sup)) td.supers) ++
    wcAssocItemBoundPreds p cfg capDepth s tr ta
  | .traitBound _ (.mk (.mk 0 (_ :: _)) _ _ _) | .traitBound _ (.mk (.mk (_ + 1) _) _ _ _)
  | .outlivesLt .. | .outlivesTy .. | .projEq .. | .wf .. | .sized .. | .forAll .. | .impossible => []

def wcElabScan (p : Prog) (cfg : EngWallCConfig) (capDepth : Nat) (D : Delta) (added : Bool) :
    List Pred -> Prod Delta Bool
  | [] => (D, added)
  | q :: r => let res := engAddPredsUniq D added (wcElabOne p cfg capDepth q); wcElabScan p cfg capDepth res.1 res.2 r

def wcElabTraits (p : Prog) (cfg : EngWallCConfig) (d capDepth rem : Nat) (D : Delta) :
    Prod Delta (Prod Bool Nat) :=
  match d with
  | 0 => (D, (false, rem))
  | d' + 1 => match rem with
    | 0 => (D, (false, 0))
    | b + 1 =>
      let res := wcElabScan p cfg capDepth D false D
      match res.2 with
      | false => (D, (true, b))
      | true => wcElabTraits p cfg d' capDepth b res.1

def wcSeedOpaqueBounds (p : Prog) (cfg : EngWallCConfig) (G : Ctx) (s : Ty) (D : Delta) : Delta :=
  match s with
  | .opaqueRef oid oa =>
    let blocked := match cfg.enableOpaqueNoSelf with
      | false => false
      | true => match G.rigidOpaq with
        | none => false
        | some rid => wbOr (Nat.beq oid rid) (wcMemNat oid cfg.rigidOpaqBlocked)
    match blocked with
    | true => D
    | false => match engOpaq p oid with
      | none => D
      | some o => (engAddPredsUniq D false (engMap (fun pt => Pred.traitBound s (engInstPTR oa pt)) o.bounds)).1
  | .proj base _ _ _ _ => wcSeedOpaqueBounds p cfg G base D
  | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .dynTrait .. | .fnPtr .. | .closureRef .. => D

/- 4. Wall C core judgment engine (`EngCoreWC`, `[]` axioms) -/
structure EngCoreWC where
  wf      : List Pred -> List Ty -> List Ty -> Ctx -> Delta -> Ty -> Nat -> KRes
  entails : List Pred -> List Ty -> CycleStack -> Nat -> Ctx -> Delta -> Bias -> Pred -> Nat -> KRes
  subTy   : Ctx -> Delta -> Polarity -> Ty -> Ty -> Nat -> KRes
  norm    : List Pred -> List Ty -> Ctx -> Delta -> Ty -> Nat -> NormRes

def EngCoreWC.toEngCoreAt (c : EngCoreWC) (act0 : List Pred) (actN0 : List Ty) : EngCore :=
  { wf := c.wf act0 actN0 []
    entails := fun act cl G D b q rem => c.entails act actN0 [] cl G D b q rem
    subTy := c.subTy
    norm := fun actN G D t rem => c.norm act0 (actN ++ actN0) G D t rem }

def EngCoreWC.toEngCore (c : EngCoreWC) : EngCore :=
  c.toEngCoreAt [] []

def engCoreWCEmpty : EngCoreWC :=
  { wf := fun _ _ _ _ _ _ r => engKUnk r
    entails := fun _ _ _ _ _ _ _ _ r => engKUnk r
    subTy := fun _ _ _ _ _ r => engKUnk r
    norm := fun _ _ _ _ _ r => .unk r }

def wcArgWf (prev : EngCoreWC) (act : List Pred) (actN : List Ty) (seenAdts : List Ty)
    (G : Ctx) (D : Delta) (rem : Nat) : GenericArg -> KRes
  | .lt l => engKBool (engLtWf G l) .outlives rem
  | .ty t => prev.wf act actN seenAdts G D t rem
  | .const _ => engKOk rem

def wcArgsOk (prev : EngCoreWC) (act : List Pred) (actN : List Ty) (seenAdts : List Ty)
    (G : Ctx) (D : Delta) (c : FailCode) (nLt nTy : Nat) (args : List GenericArg) (rem : Nat) : KRes :=
  match engArityEq nLt nTy args with
  | false => engKFail c rem
  | true => engKSetCode c (engKAll (fun a r => wcArgWf prev act actN seenAdts G D r a) rem args)

def wcWfStep (p : Prog) (cfg : EngWallCConfig) (prev : EngCoreWC)
    (act : List Pred) (actN : List Ty) (seenAdts : List Ty) (G : Ctx) (D : Delta) (t : Ty) (rem : Nat) : KRes :=
  match rem with
  | 0 => engKUnk 0
  | b + 1 => match t with
    | .prim _ => engKOk b
    | .ref l _ inner => engKAnd (engKBool (engLtWf G l) .wfRef b) fun r1 =>
      engKAnd (prev.wf act actN seenAdts G D inner r1) fun r2 =>
        engKSetCode .wfRef (prev.entails act actN [] 2 G D .soundness (.outlivesTy inner l) r2)
    | .rawPtr _ inner => prev.wf act actN seenAdts G D inner b
    | .adt id args =>
      match wbAnd cfg.enableGuardedWf (engMemTy (.adt id args) seenAdts) with
      | true => engKOk b
      | false => match engAdt p id with
        | none => engKFail .unboundItem b
        | some a =>
          let seen' := (.adt id args) :: seenAdts
          engKAnd (wcArgsOk prev act actN seen' G D .wfAdt a.arityLt a.arityTy args b) fun r1 =>
          engKAnd (engKAll (fun cl r => prev.entails act actN [] 2 G D .soundness (engInstPred args cl) r) r1 a.clauses) fun r2 =>
            engKSetCode .wfAdt (engKAll (fun ft r => prev.wf act actN seen' G D (engInstTy args ft) r) r2 a.fields)
    | .tvar id => engKBool (memNat id G.freeTys) .unboundItem b
    | .proj s trId ta aid ga => match engTrait p trId with
      | none => engKFail .unboundItem b
      | some tr => match engGetOpt tr.assocs aid with
        | none => engKFail .unboundItem b
        | some ad => engKAnd (wcArgsOk prev act actN seenAdts G D .wfProj tr.arityLt tr.arityTy ta b) fun r1 =>
          engKAnd (wcArgsOk prev act actN seenAdts G D .wfProj ad.arityLt ad.arityTy ga r1) fun r2 =>
          engKAnd (prev.wf act actN seenAdts G D s r2) fun r3 =>
          engKAnd (prev.entails act actN [] 2 G D .soundness (.traitBound s (.mk .empty trId ta [])) r3) fun r4 =>
            engKSetCode .wfProj (engKAll (fun cl r => prev.entails act actN [] 2 G D .soundness
              (substItemPred (engGatSubstLts ta ga) (engGatSubstTys s ta ga) cl) r) r4 (tr.clauses ++ ad.gatClauses))
    | .dynTrait (.mk bd trId ta abinds) l => match engTrait p trId with
      | none => engKFail .unboundItem b
      | some tr => engKAnd (engKBool (engAndB (engLtWf G l) (engArityEq tr.arityLt tr.arityTy ta)) .wfDyn b) fun r1 =>
        let oe := engOpenEnv G D bd; let st := engLtRep bd.arity .static
        engKAnd (engKAll (fun a r => wcArgWf prev act actN seenAdts oe.1 oe.2.1 r a) r1 (openLtArgs oe.2.2 ta)) fun r2 =>
          engKAnd (engKSetCode .wfDyn (engKAll (fun ab r => match ab with
            | .mk qtr _ u => engKAnd (engKBool (engCheckSupertrait p trId qtr) .wfDyn r) fun ra =>
              engKAnd (prev.wf act actN seenAdts oe.1 oe.2.1 (openLtTy oe.2.2 u) ra) fun rb =>
                prev.entails act actN [] 2 oe.1 oe.2.1 .soundness (.outlivesTy (openLtTy st u) l) rb) r2 abinds)) fun r3 =>
            cDynVtable p (prev.toEngCoreAt act actN) G D bd trId ta abinds l r3
    | .fnPtr bd ps ret => let oe := engOpenEnv G D bd
      engKAnd (engKSetCode .wfFn (engKAll (fun pt r => prev.wf act actN seenAdts oe.1 oe.2.1 pt r) b (openLtTys oe.2.2 ps))) fun r1 =>
        engKSetCode .wfFn (prev.wf act actN seenAdts oe.1 oe.2.1 (openLtTy oe.2.2 ret) r1)
    | .opaqueRef oid args => match engOpaq p oid with
      | none => engKFail .unboundItem b
      | some o => engKAnd (wcArgsOk prev act actN seenAdts G D .wfOpaque o.arityLt o.arityTy args b) fun r1 =>
        engKAnd (engKAll (fun pt r => prev.entails act actN [] 2 G D .soundness (.traitBound (.opaqueRef oid args) (engInstPTR args pt)) r) r1 o.bounds) fun r2 =>
          engKSetCode .wfOpaque (engKAll (fun lo r => prev.entails act actN [] 2 G D .soundness (.outlivesTy (.opaqueRef oid args) (engInstLt args lo)) r) r2 o.outlives)
    | .closureRef cid args => match engClos p cid with
      | none => engKFail .unboundItem b
      | some k => engKAnd (wcArgsOk prev act actN seenAdts G D .wfClosure k.arityLt k.arityTy args b) fun r1 =>
        engKSetCode .wfClosure (engKAll (fun u r => prev.wf act actN seenAdts G D (engInstTy args u) r) r1 (k.captures ++ k.sigParams ++ [k.sigRet]))

def wcIsAutoAdtGoal (p : Prog) (q : Pred) : Option (Prod Ty TraitId) :=
  match q with
  | .traitBound (.adt id args) (.mk (.mk 0 []) tr [] []) =>
    match wcAutoEligibleAt p tr with
    | true => some (.adt id args, tr)
    | false => none
  | .traitBound (.prim ..) _ | .traitBound (.ref ..) _ | .traitBound (.rawPtr ..) _
  | .traitBound (.tvar ..) _ | .traitBound (.proj ..) _ | .traitBound (.dynTrait ..) _
  | .traitBound (.fnPtr ..) _ | .traitBound (.opaqueRef ..) _ | .traitBound (.closureRef ..) _
  | .traitBound (.adt ..) (.mk (.mk 0 []) _ (_ :: _) _)
  | .traitBound (.adt ..) (.mk (.mk 0 []) _ [] (_ :: _))
  | .traitBound (.adt ..) (.mk (.mk 0 (_ :: _)) _ _ _)
  | .traitBound (.adt ..) (.mk (.mk (_ + 1) _) _ _ _)
  | .outlivesLt .. | .outlivesTy .. | .projEq .. | .wf .. | .sized .. | .forAll .. | .impossible => none

def wcAutoStructStep (p : Prog) (prev : EngCoreWC) (act : List Pred) (actN : List Ty) (cstack : CycleStack)
    (cl : Nat) (G : Ctx) (D' : Delta) (bias : Bias) (q : Pred) (s : Ty) (tr : TraitId) (r0 : Nat) : KRes :=
  match s with
  | .prim _ | .fnPtr _ _ _ => engKOk r0
  | .dynTrait (.mk _ tr1 _ _) _ => engKBool (engCheckSupertrait p tr1 tr) .traitBound r0
  | .ref _ _ u | .rawPtr _ u =>
    prev.entails act actN cstack cl G D' bias (.traitBound u (.mk .empty tr [] [])) r0
  | .closureRef cid args => match engClos p cid with
    | none => engKFail .unboundItem r0
    | some k => engKAll (fun u r =>
        prev.entails act actN cstack cl G D' bias (.traitBound (engInstTy args u) (.mk .empty tr [] [])) r) r0 k.captures
  | .adt id args => match engAdt p id with
    | none => engKFail .unboundItem r0
    | some a =>
      let cstack' : CycleStack := (q, true) :: markCStackTrue cstack
      engKAll (fun f r =>
        prev.entails act actN cstack' cl G D' bias (.traitBound (engInstTy args f) (.mk .empty tr [] [])) r) r0 (a.fields ++ a.phantom)
  | .proj .. =>
    match prev.norm act actN G D' s r0 with
    | .hit u r1 =>
      match beqTy u s with
      | true => engKFail .traitBound r1
      | false => prev.entails act actN [] cl G D' bias (.traitBound u (.mk .empty tr [] [])) r1
    | .miss r1 => engKFail .traitBound r1
    | .unk r1 => engKUnk r1
  | .tvar _ | .opaqueRef .. => engKFail .traitBound r0

def wcEntailsCoreStep (p : Prog) (cfg : EngWallCConfig) (res : EngResolver) (depth : Nat) (inFn : Bool)
    (prev : EngCoreWC) (act : List Pred) (actN : List Ty) (cstack : CycleStack) (cl : Nat)
    (G : Ctx) (D : Delta) (bias : Bias) (q : Pred) (b : Nat) : KRes :=
  let prevE := prev.toEngCoreAt act actN
  match q with
  | .outlivesLt a c => engKBool (checkLtGe G D a c) .outlives b
  | .outlivesTy t l => engOutlivesTyStep p prevE act cl G D bias t l b
  | .traitBound s (.mk bd tr ta ab) => match engIsEmptyBinder bd with
    | false => let oe := engOpenEnv G D bd
      prev.entails [] actN [] cl oe.1 oe.2.1 bias (.traitBound s (.mk .empty tr (openLtArgs oe.2.2 ta) (openLtABinds oe.2.2 ab))) b
    | true =>
      let seeded := wcSeedOpaqueBounds p cfg G s D
      let cap := wcNatMax (wcDeltaProjDepth seeded) (wcPredProjDepth q) + 4
      let el := match Nat.beq (engLen seeded) (engLen D) with
        | true => (D, (true, b))
        | false => wcElabTraits p cfg (engNatMax depth (p.traits.size + 1)) cap b seeded
      let D' := el.1; let sat := el.2.1; let r0 := el.2.2
      let byDyn : Bool := match s with
        | .dynTrait (.mk (.mk 0 []) tr1 ta1 ab1) _ =>
          engAndB (Nat.beq tr1 tr) (engAndB (beqGenericArgs ta1 ta) (engMatchAbExact (ab1 ++ engSuperAssocEqs p p.traits.size tr1 ta1) ab))
        | .dynTrait (.mk (.mk 0 (_ :: _)) _ _ _) _ | .dynTrait (.mk (.mk (_ + 1) _) _ _ _) _
        | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
      match engOrB (engFindTB s tr ta ab D') byDyn with
      | true => engKOk r0
      | false =>
        let isAutoGoal := wbAnd cfg.enableAutoCoind (wbAnd (wcListEmpty ta) (wbAnd (wcListEmpty ab) (wcAutoEligibleAt p tr)))
        let mainRes : KRes := match isAutoGoal with
          | true =>
            let es := eraseTy s
            match hasMatchingNegImplBool p es tr with
            | true => engKFail .traitBound r0
            | false =>
              match hasMatchingPosImplBool p es tr with
              | true =>
                match res.resolve G D' bias s tr [] with
                | none => engKFail .traitBound r0
                | some imIdx => match engImpl p imIdx with
                  | none => engKFail .traitBound r0
                  | some im => match engMatchImpl prevE act inFn G D' bias s tr [] im r0 with
                    | .hit _ _ r1 => engKOk r1
                    | .miss r1 => engKFail .traitBound r1
                    | .unk r1 => engKUnk r1
              | false => wcAutoStructStep p prev act actN cstack cl G D' bias q s tr r0
          | false =>
            let byImpl := match res.resolve G D' bias s tr ta with
              | none => engKFail .traitBound r0
              | some imIdx => match engImpl p imIdx with
                | none => engKFail .traitBound r0
                | some im => match engMatchImpl prevE act inFn G D' bias s tr ta im r0 with
                  | .hit imLts imTys r1 => engKBool (engCheckImplAb res imIdx s ta im imLts imTys ab) .traitBound r1
                  | .miss r1 => engKFail .traitBound r1
                  | .unk r1 => engKUnk r1
            engKOr byImpl fun r1 =>
              match wbAnd cfg.enableAutoCoind (engIsProj s) with
              | false => engKFail .traitBound r1
              | true => match prev.norm act actN G D' s r1 with
                | .hit u r2 => match beqTy u s with
                  | true => engKFail .traitBound r2
                  | false => prev.entails act actN [] cl G D' bias (.traitBound u (.mk .empty tr ta ab)) r2
                | .miss r2 => engKFail .traitBound r2
                | .unk r2 => engKUnk r2
        engKOr mainRes fun r1 =>
          let after := match Nat.beq (engLen D') (engLen D) with
            | true => engKFail .traitBound r1
            | false => cInstPreds prevE act cl inFn G D' bias q r1
          match after.val with
          | .t | .unknown => after
          | .f => match sat with | true => engKSetCode .traitBound after | false => engKUnk after.rem
  | .projEq s tr ta aid ga rhs => match engMemTy rhs (engFindProjEqIn s tr ta aid ga D) with
    | true => engKOk b
    | false => match prev.norm act actN G D (.proj s tr ta aid ga) b with
      | .hit u r1 => engKBool (beqTy u rhs) .norm r1
      | .miss r1 => engKFail .norm r1
      | .unk r1 => engKUnk r1
  | .wf t => prev.wf act actN [] G D t b
  | .sized t => match engMemPred (.sized t) D with
    | true => engKOk b
    | false => match t with
      | .prim .i32 | .prim .bool | .prim .unit | .ref .. | .rawPtr .. | .fnPtr .. => engKOk b
      | .adt id args => match engAdt p id with
        | none => engKFail .unboundItem b
        | some a => engKAll (fun ft r => prev.entails act actN [] cl G D bias (.sized (engInstTy args ft)) r) b a.fields
      | .closureRef cid args => match engClos p cid with
        | none => engKFail .unboundItem b
        | some k => engKAll (fun u r => prev.entails act actN [] cl G D bias (.sized (engInstTy args u)) r) b k.captures
      | .prim .str | .tvar .. | .proj .. | .dynTrait .. | .opaqueRef .. => engKFail .subTy b
  | .forAll bd body => let oe := engOpenEnv G D bd; prev.entails [] actN [] cl oe.1 oe.2.1 bias (openLtPred oe.2.2 body) b
  | .impossible => engKFail .vacuousAssumption b

def wcEntailsStep (p : Prog) (cfg : EngWallCConfig) (res : EngResolver) (depth : Nat) (inFn : Bool)
    (prev : EngCoreWC) (active : List Pred) (actN : List Ty) (cstack : CycleStack) (cl : Nat)
    (G : Ctx) (D : Delta) (bias : Bias) (q : Pred) (rem : Nat) : KRes :=
  match rem with
  | 0 => engKUnk 0
  | b + 1 => match q with
    | .impossible => engKFail .vacuousAssumption b
    | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .forAll .. =>
      let coindHit : Bool := match cfg.enableAutoCoind with
        | false => false
        | true => match wcIsAutoAdtGoal p q with
          | none => false
          | some (s, tr) =>
            wbAnd (coindStackHit q cstack)
              (wbAnd (wbNot (hasMatchingNegImplBool p (eraseTy s) tr))
                (wbNot (hasMatchingPosImplBool p (eraseTy s) tr)))
      match coindHit with
      | true => engKOk b
      | false =>
        match engMemPred q active with
        | true => engKFail (match cfg.enableAutoCoind with | true => .unproductiveCycle | false => engPredCode q) b
        | false =>
          let cap := wcNatMax (wcDeltaProjDepth D) (wcPredProjDepth q) + 4
          let el := match active with
            | [] => wcElabTraits p cfg (engNatMax depth (p.traits.size + 1)) cap b D
            | _ :: _ => (D, (true, b))
          let D' := el.1; let sat := el.2.1; let r0 := el.2.2; let act' := q :: active
          let resK := engKOr (wcEntailsCoreStep p cfg res depth inFn prev act' actN cstack cl G D' bias q r0) fun r1 =>
            cInstPreds (prev.toEngCoreAt act' actN) act' cl inFn G D' bias q r1
          match resK.val with
          | .t | .unknown => resK
          | .f => match sat with | true => resK | false => engKUnk resK.rem

def wcNormStep (p : Prog) (cfg : EngWallCConfig) (res : EngResolver) (depth : Nat) (inFn : Bool)
    (prev : EngCoreWC) (act : List Pred) (actN : List Ty) (G : Ctx) (D : Delta) (t : Ty) (rem : Nat) : NormRes :=
  match rem with
  | 0 => .unk 0
  | b + 1 => match engMemTy t actN with
    | true => .miss b
    | false =>
      let actN' := t :: actN
      let prevE := prev.toEngCoreAt act actN'
      match t with
      | .proj s tr ta aid ga =>
        let inner : NormRes := match engTyHasProj s with
          | false => .miss b
          | true => match prev.norm act actN' G D s b with
            | .hit s' r1 => match beqTy s s' with | true => .miss r1 | false => prev.norm act actN' G D (.proj s' tr ta aid ga) r1
            | .miss r1 => .miss r1 | .unk r1 => .unk r1
        match inner with
        | .hit u r1 => engNormDeep prevE [] G D u r1 | .unk r1 => .unk r1
        | .miss r1 => let wr := prev.wf act actN' [] G D t r1; match wr.val with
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
                      | true => match engMatchImpl prevE act inFn G D .soundness s tr ta im wr.rem with
                        | .hit imLts imTys r2 => .hit (substItemTy (imLts ++ engArgsLts ga) (imTys ++ engArgsTys ga) iab.rhs) r2
                        | .miss r2 => .miss r2 | .unk r2 => .unk r2
            match byImpl with
            | .hit rhs r2 => engNormDeep prevE [] G D rhs r2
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
              | some rhs => engNormDeep prevE [] G D rhs r2
              | none => match engFindProjEqIn s tr ta aid ga D with
              | rhs :: _ => engNormDeep prevE [] G D rhs r2
              | [] =>
                let cap := wcNatMax (wcDeltaProjDepth D) (wcTyProjDepth t) + 4
                let el := wcElabTraits p cfg (engNatMax depth (p.traits.size + 1)) cap r2 D
                let D' := el.1; let sat := el.2.1; let r2' := el.2.2
                let nr := match engFindProjEqIn s tr ta aid ga D' with
                  | rhs :: _ => engNormDeep prevE [] G D rhs r2'
                  | [] => match engFindGuardedProjEq prevE inFn G D' s tr aid ta ga r2' D' with
                    | .hit rhs r3 => engNormDeep prevE [] G D rhs r3
                    | .miss r3 => .miss r3 | .unk r3 => .unk r3
                match nr with | .hit .. | .unk .. => nr | .miss r3 => match sat with | true => .miss r3 | false => .unk r3
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => .miss b

def engCoreLoopWallC (p : Prog) (cfg : EngWallCConfig) (res : EngResolver)
    (vtbl : AdtVarTable) (inFn : Bool) : Nat -> EngCoreWC
  | 0 => engCoreWCEmpty
  | d + 1 =>
    let prev := engCoreLoopWallC p cfg res vtbl inFn d
    { wf := wcWfStep p cfg prev
      entails := wcEntailsStep p cfg res d inFn prev
      subTy := engSubTyStep p vtbl inFn prev.toEngCore
      norm := wcNormStep p cfg res d inFn prev }

/- 5. Wall C item checkers (`cImplWC`, `cOpaqueWC`, `cFnWC`) & top-level checker (`[]` axioms) -/
def cImplWC (p : Prog) (cfg : EngWallCConfig) (res : EngResolver) (vtbl : AdtVarTable)
    (depth : Nat) (core : EngCoreWC) (im : ImplDef) (rem : Nat) : KRes :=
  let coreE := core.toEngCore
  engNoImp im.clauses rem fun r0 => match engTrait p im.traitId with
    | none => engKFail .unboundItem r0
    | some tr =>
      let G := Ctx.ofArities im.arityLt im.arityTy false
      let D := im.clauses ++ engExtractRefWfTys (im.selfTy :: engArgsTys im.targs)
      engKAnd (coreE.wf G D im.selfTy r0) fun r1 =>
      engKAnd (cArgsOk coreE G D .traitBound tr.arityLt tr.arityTy im.targs r1) fun r2 =>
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
                engKAnd (coreE.wf Ga Da rhs ra) fun rb =>
                  match wcListEmpty ad.itemBounds with
                  | true => engKOk rb
                  | false =>
                    let fmask := buildItemBoundForbidMask p im aid
                    let cfgIB := { cfg with forbidIB := some (im.traitId, (aid, (im.selfTy, fmask))) }
                    let coreIB := engCoreLoopWallC p cfgIB res vtbl false depth
                    engKSetCode .selfItemBoundCycle (engKAll (fun ib rc =>
                      coreIB.entails [] [] [] 2 Ga Da .soundness
                        (replaceProjPred im.selfTy im.traitId im.targs aid rhs (substItemPred gatLts gatTys ib)) rc) rb ad.itemBounds)) r2 im.abinds

def cOpaqueWC (p : Prog) (cfg : EngWallCConfig) (res : EngResolver) (vtbl : AdtVarTable)
    (depth : Nat) (oid : Nat) (o : OpaqueDef) (rem : Nat) : KRes :=
  match o.isInline with
  | true => engKOk rem
  | false =>
    let opEdges := opaqAssocGraph p
    let blocked := (rangeList 0 p.opaques.size).filter fun oid' =>
      wbOr (Nat.beq oid' oid) (wcDecReach beqOpaqAssocNode opEdges (.opaq oid') (.opaq oid))
    let coreOp := (engCoreLoopWallC p { cfg with rigidOpaqBlocked := blocked } res vtbl false depth).toEngCore
    let G := { Ctx.ofArities o.arityLt o.arityTy false with rigidOpaq := some oid }
    let D : Delta := []
    engKAnd (engKSetCode .opaqueCycle (coreOp.wf G D o.hiddenTy rem)) fun r1 =>
    engKAnd (engKSetCode .opaqueCycle (engKAll (fun lo r => coreOp.entails [] 2 G D .soundness (.outlivesTy o.hiddenTy lo) r) r1 o.outlives)) fun r2 =>
      engKSetCode .opaqueCycle (engKAll (fun pt r => coreOp.entails [] 2 G D .soundness (.traitBound o.hiddenTy pt) r) r2 o.bounds)

def wcImpFnLoop (p : Prog) (seen : List AdtId) : Nat -> Ty -> List Pred
  | 0, t => engImpTy (fun _ _ => []) t
  | f + 1, t => engImpTy (fun id args =>
    match wcMemNat id seen with
    | true => []
    | false => match engAdt p id with
      | none => []
      | some a => engFoldr (fun ft acc => wcImpFnLoop p (id :: seen) f (engInstTy args ft) ++ acc) [] a.fields) t

def wcImpliedFnBounds (p : Prog) (tys : List Ty) : List Pred :=
  engFoldr (fun t acc => wcImpFnLoop p [] (p.adts.size + 1) t ++ acc) [] tys

def cFnWC (p : Prog) (coreFn : EngCore) (f : FnDef) (rem : Nat) : KRes :=
  engNoImp f.clauses rem fun r0 =>
    let locs := engCollectBorrowLts f.arityLt f.body; let G0 := Ctx.ofArities f.arityLt f.arityTy true
    let G := { G0 with freeLts := G0.freeLts ++ locs, localLts := locs, nextFresh := engMaxSucc f.arityLt locs }
    let D := wcImpliedFnBounds p (f.params ++ [f.ret]) ++ engFrameDelta f.arityLt f.clauses
    engKAnd (engKSetCode .wfFn (engKAll (fun pt r => coreFn.wf G0 D pt r) r0 f.params)) fun r1 =>
    engKAnd (engKSetCode .wfFn (coreFn.wf G0 D f.ret r1)) fun r2 => cStmts p coreFn G D f.ret (engInitFnLocals 0 [] f.params) r2 f.body

def engWallCOn : EngWallCConfig :=
  { enableAutoCoind := true
    enableGuardedWf := true
    enableOpaqueNoSelf := true
    boundElab := true
    forbidIB := none
    rigidOpaqBlocked := [] }

def checkProgWallCDetailed (fuel : Nat) (p : Prog) : CheckReport :=
  match fuel with
  | 0 => { ok := false, fuelExhausted := true, fuelUsed := 0, reason := some .fuelExhausted, obResults := [] }
  | f + 1 =>
    let budget := f + 1; let depth := engNatMin budget 256; let vtbl := computeAdtVariances p true
    let cfg := engWallCOn
    let res := wallCResolver p
    let coreWC := engCoreLoopWallC p cfg res vtbl false depth
    let coreFnWC := engCoreLoopWallC p cfg res vtbl true depth
    let core := coreWC.toEngCore
    let coreFn := coreFnWC.toEngCore
    let rHyg := engKBool (checkAutoTraitHygiene p) .autoTraitHygiene budget
    let rAssoc := engKAnd rHyg fun r1 => engKBool (checkAssocDepAcyclic p) .assocDepCycle r1
    let rOpaq := engKAnd rAssoc fun r1 => engKBool (checkOpaqueDepAcyclic p) .opaqueCycle r1
    let rCoh := engKAnd rOpaq fun r1 => checkWallBCoherence p core depth r1
    let r1 := engCheckArr p.adts engDAdt (fun _ a r => cAdt core a r) 0 rCoh.rem rCoh p.adts.size
    let r2 := engCheckArr p.traits engDTrait (fun _ t r => cTrait p core t r) 0 r1.rem r1 p.traits.size
    let r3 := engCheckArr p.impls engDImpl (fun _ im r => cImplWC p cfg res vtbl depth coreWC im r) 0 r2.rem r2 p.impls.size
    let r4 := engCheckArr p.opaques engDOpaq (fun i o r => cOpaqueWC p cfg res vtbl depth i o r) 0 r3.rem r3 p.opaques.size
    let r5 := engCheckArr p.consts engDConst (fun _ c r => cConst core c r) 0 r4.rem r4 p.consts.size
    let r6 := engCheckArr p.fns engDFn (fun _ fn r => cFnWC p coreFn fn r) 0 r5.rem r5 p.fns.size
    let fin := engCheckObsWith p res core coreFn rCoh r6.rem r6 [] p.obligations
    let fuelEx := match fin.1.val with | .unknown => true | .t | .f => false
    { ok := K3.collapse .pos fin.1.val, fuelExhausted := fuelEx, fuelUsed := Nat.sub budget fin.1.rem,
      reason := fin.1.code, obResults := fin.2 }

def checkProgWallC (fuel : Nat) (p : Prog) : Except FailCode Unit :=
  match fuel with
  | 0 => .error .fuelExhausted
  | f + 1 =>
    let rep := checkProgWallCDetailed (f + 1) p
    match rep.ok with
    | true => .ok ()
    | false => match rep.fuelExhausted with
      | true => .error .fuelExhausted
      | false => match rep.reason with | some c => .error c | none => .error .stmtErr

end MiniRustTy
