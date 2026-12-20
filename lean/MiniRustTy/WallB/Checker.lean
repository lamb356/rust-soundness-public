/-
  MiniRustTy.WallB.Checker
  Zero-axiom computable Wall B coherence & full program checker
  (`wallBResolver`, `checkWallBCoherence`, `checkProgWallBDetailed`,
  `checkProgWallB`) integrated with `Checker.Engine`.
  Imports ONLY WallB.TraitSystem and Checker.Engine (zero proof imports).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallB.TraitSystem
import MiniRustTy.Checker.Engine

namespace MiniRustTy

/- 1. Wall B `EngResolver` plugin (`[]` axioms) -/
def wallBResolver (p : Prog) : EngResolver :=
  { resolve := wallBResolve p
    assocOf := fun id s ta aid ga => wallBAssocOf p id (eraseTy s) (eraseArgs ta) aid ga
    assocOwner := fun id aid s ta => wallBAssocOwner p id (eraseTy s) (eraseArgs ta) aid }

/- 2. Erased MGU normalization under unification env (`[]` axioms) -/
def wbNormMapArg (f : ErasedTy -> ErasedTy) : ErasedArg -> ErasedArg
  | .const c => .const c | .ty t => .ty (f t)

def wbNormMapArgs (f : ErasedTy -> ErasedTy) : List ErasedArg -> List ErasedArg
  | [] => [] | a :: r => wbNormMapArg f a :: wbNormMapArgs f r

def wbNormMapAb (f : ErasedTy -> ErasedTy) : List ErasedAbind -> List ErasedAbind
  | [] => [] | (tr, (a, t)) :: r => (tr, (a, f t)) :: wbNormMapAb f r

def wbNormMapTys (f : ErasedTy -> ErasedTy) : List ErasedTy -> List ErasedTy
  | [] => [] | t :: r => f t :: wbNormMapTys f r

def wbNormETy (env : List (Prod Nat ErasedTy)) : Nat -> ErasedTy -> ErasedTy
  | 0, t => t
  | d + 1, t =>
    let f := wbNormETy env d
    match wbWalkETy env (d + 1) t with
    | none => t
    | some (.prim p) => .prim p
    | some (.tvar k) => .tvar k
    | some (.ref m u) => .ref m (f u)
    | some (.rawPtr m u) => .rawPtr m (f u)
    | some (.adt i xs) => .adt i (wbNormMapArgs f xs)
    | some (.opaqueRef i xs) => .opaqueRef i (wbNormMapArgs f xs)
    | some (.closureRef i xs) => .closureRef i (wbNormMapArgs f xs)
    | some (.proj s tr ta a ga) => .proj (f s) tr (wbNormMapArgs f ta) a (wbNormMapArgs f ga)
    | some (.dynTrait tr ta ab) => .dynTrait tr (wbNormMapArgs f ta) (wbNormMapAb f ab)
    | some (.fnPtr ps r) => .fnPtr (wbNormMapTys f ps) (f r)

def wbNormEArgs (env : List (Prod Nat ErasedTy)) (d : Nat) : List ErasedArg -> List ErasedArg :=
  wbNormMapArgs (wbNormETy env d)

/- 3. Computable `SubstAlwaysApplicable`, `SpecEdgeOk`, and `MeetClausesOk` (`[]` axioms) -/
def wbFindNonErasedSubst (gen spec : ImplDef) : Option (Prod (List Lt) (List Ty)) :=
  let ex := wbPairApp (wbExtractTy gen.selfTy spec.selfTy) (wbExtractArgs gen.targs spec.targs)
  let thL := wbBuildList ex.1 .static 0 gen.arityLt
  let thT := wbBuildList ex.2 (.prim .unit) 0 gen.arityTy
  match wbAnd (beqTy (substItemTy thL thT gen.selfTy) spec.selfTy)
              (beqGenericArgs (substItemArgs thL thT gen.targs) spec.targs) with
  | true => some (thL, thT)
  | false => none

def checkSubstAlwaysAppWith (gen spec : ImplDef) (thL : List Lt) (thT : List Ty) : Bool :=
  let usedL := wbDedup (wbCollectFvarsTy gen.selfTy ++ wbCollectFvarsArgs gen.targs)
  let usedT := wbDedup (wbCollectTvarsTy gen.selfTy ++ wbCollectTvarsArgs gen.targs)
  let okHdr := wbAnd (wbAnd (wbTyNoProj gen.selfTy) (wbArgsNoProj gen.targs))
    (wbAnd (wbAnd (wbTyNoGuards gen.selfTy) (wbArgsNoGuards gen.targs))
      (wbAnd (wbTyNoProj spec.selfTy) (wbArgsNoProj spec.targs)))
  let okActL := wbAll (fun k => wbLtIsParam spec.arityLt (listGet thL k (.fvar k))) usedL
  let okActT := wbAll (fun v => wbTyAlwaysApp spec.arityLt spec.arityTy 0 (listGet thT v (.tvar v))) usedT
  let okNdL := wbNoDup (wbCollectFvarsLts (wbSelectLtAt thL usedL) ++ wbCollectFvarsTys (wbSelectTyAt thT usedT))
  let okNdT := wbNoDup (wbCollectTvarsTys (wbSelectTyAt thT usedT))
  wbAnd okHdr (wbAnd okActL (wbAnd okActT (wbAnd okNdL okNdT)))

def checkWallBSpecEdge (p : Prog) (specIdx genIdx rem : Nat) : KRes :=
  let spec := implAt p specIdx; let gen := implAt p genIdx
  match gen.isDefault with
  | false => engKFail .coherenceOverlap rem
  | true =>
    match wbNoImpossible spec.clauses with
    | false => engKFail .vacuousAssumption rem
    | true =>
      match wbFindNonErasedSubst gen spec with
      | none => engKFail .specNotAlwaysApp rem
      | some (thL, thT) =>
        match checkSubstAlwaysAppWith gen spec thL thT with
        | false => engKFail .specNotAlwaysApp rem
        | true =>
          match wbAssocOverrideOk gen spec thL thT with
          | false => engKFail .assocItemBound rem
          | true =>
            match wbExtraClausesOk p gen spec thL thT with
            | false => engKFail .specLtDep rem
            | true => engKOk rem

def wbMguClausePool (im : ImplDef) (off mf : Nat) (env : List (Prod Nat ErasedTy)) : List ErasedPred :=
  let sig : Nat -> ErasedTy := fun k => wbNormETy env 32 (.tvar (wbShiftVar im.arityTy off mf k))
  im.clauses.map fun c => wbApplyEPred sig (erasePred c)

def wbMeetClausesOk (im1 im2 imM : ImplDef) (env : List (Prod Nat ErasedTy))
    (eM : List (Prod Nat ErasedTy)) : Bool :=
  let mf := im1.arityTy + im2.arityTy
  let pool := wbMguClausePool im1 0 mf env ++ wbMguClausePool im2 im1.arityTy mf env
  wbAll (fun q =>
    match wbEPredIsSpec (erasePred q) with
    | false => true
    | true => wbEPredIn (wbApplyEPred (wbEnvLookup imM.arityTy eM) (erasePred q)) pool) imM.clauses

def checkWallBMeetCand (p : Prog) (i j m : Nat) (mguS : ErasedTy) (mguA : List ErasedArg)
    (env : List (Prod Nat ErasedTy)) (rem : Nat) : KRes :=
  let im1 := implAt p i; let im2 := implAt p j; let imM := implAt p m
  match wbAnd (checkSpecLt p m i) (checkSpecLt p m j) with
  | false => engKFail .specNoMeet rem
  | true =>
    match matchErasedTy imM.arityTy (eraseTy imM.selfTy) mguS [] with
    | none => engKFail .specNoMeet rem
    | some e1 =>
      match matchErasedArgs imM.arityTy (eraseArgs imM.targs) mguA e1 with
      | none => engKFail .specNoMeet rem
      | some eM =>
        match wbMeetClausesOk im1 im2 imM env eM with
        | false => engKFail .specNoMeet rem
        | true => engKAnd (checkWallBSpecEdge p m i rem) fun r1 => checkWallBSpecEdge p m j r1

def checkWallBMeet (p : Prog) (i j rem : Nat) : KRes :=
  let im1 := implAt p i; let im2 := implAt p j
  match wbAnd im1.isDefault im2.isDefault with
  | false => engKFail .coherenceOverlap rem
  | true =>
    match wbUnifyHdrPair im1.arityTy (eraseTy im1.selfTy) (eraseArgs im1.targs)
                         im2.arityTy (eraseTy im2.selfTy) (eraseArgs im2.targs) 64 with
    | .unk => engKUnk rem
    | .disj => engKFail .specNoMeet rem
    | .ok env =>
      let mf := im1.arityTy + im2.arityTy
      let mguS := wbNormETy env 32 (wbShiftETy im1.arityTy 0 mf (eraseTy im1.selfTy))
      let mguA := wbNormEArgs env 32 (wbShiftEArgs im1.arityTy 0 mf (eraseArgs im1.targs))
      engKAny .specNoMeet (fun m r => checkWallBMeetCand p i j m mguS mguA env r) rem (rangeList 0 p.impls.size)

/- 4. Flag hygiene, raw/norm pair checks, builtin, and synthetic `dyn` checks (`[]` axioms) -/
def checkWallBFlagHygiene (p : Prog) (rem : Nat) : KRes :=
  engKAll (fun i r =>
    let im := implAt p i
    match wbAnd (wbImplFlagsOk im) (wbAnd (wbHeaderClosed im) (wbHeaderCoversClauses im)) with
    | true => engKOk r
    | false => engKFail .implFlagHygiene r) rem (rangeList 0 p.impls.size)

def checkNormHdrDisjoint (core : EngCore) (depth : Nat) (code : FailCode)
    (im1 im2 : ImplDef) (rem : Nat) : KRes :=
  match wbOr (wbOr (engTyHasProj im1.selfTy) (engArgsHasProj im1.targs))
             (wbOr (engTyHasProj im2.selfTy) (engArgsHasProj im2.targs)) with
  | false => engKOk rem
  | true =>
    let ns1 := engNormHdrTy core im1 im1.selfTy rem
    let na1 := engNormHdrArgs core im1 ns1.2 im1.targs
    let ns2 := engNormHdrTy core im2 im2.selfTy na1.2
    let na2 := engNormHdrArgs core im2 ns2.2 im2.targs
    engCheckPairDisjoint depth code im1.arityTy im2.arityTy ns1.1 na1.1 ns2.1 na2.1 na2.2

def checkWallBPairOverlap (p : Prog) (i j rem : Nat) : KRes :=
  let im1 := implAt p i; let im2 := implAt p j
  match wbOr im1.isBuiltin im2.isBuiltin with
  | true => engKFail .coherenceOverlap rem
  | false =>
    match checkSpecLt p i j with
    | true => checkWallBSpecEdge p i j rem
    | false =>
      match checkSpecLt p j i with
      | true => checkWallBSpecEdge p j i rem
      | false => checkWallBMeet p i j rem

def checkWallBPair (p : Prog) (core : EngCore) (depth i j rem : Nat) : KRes :=
  let im1 := implAt p i; let im2 := implAt p j
  match wbOr (wbAnd im1.isNeg im2.isNeg) (wbNot (Nat.beq im1.traitId im2.traitId)) with
  | true => engKOk rem
  | false =>
    let isPN := wbOr im1.isNeg im2.isNeg
    let code := match isPN with | true => FailCode.coherenceNegOverlap | false => .coherenceOverlap
    let raw := engCheckPairDisjoint depth code im1.arityTy im2.arityTy im1.selfTy im1.targs im2.selfTy im2.targs rem
    match raw.val with
    | .unknown => engKUnk raw.rem
    | .t => checkNormHdrDisjoint core depth code im1 im2 raw.rem
    | .f => match isPN with | true => raw | false => checkWallBPairOverlap p i j raw.rem

def checkWallBPairsInner (p : Prog) (core : EngCore) (depth i j rem : Nat) : Nat -> KRes
  | 0 => engKOk rem
  | cnt + 1 =>
    engKAnd (checkWallBPair p core depth i j rem) fun r1 =>
      checkWallBPairsInner p core depth i (j + 1) r1 cnt

def checkWallBPairsOuter (p : Prog) (core : EngCore) (depth i rem : Nat) : Nat -> KRes
  | 0 => engKOk rem
  | cnt + 1 =>
    engKAnd (checkWallBPairsInner p core depth i (i + 1) rem cnt) fun r1 =>
      checkWallBPairsOuter p core depth (i + 1) r1 cnt

def checkWallBSynthDynOne (p : Prog) (core : EngCore) (depth : Nat)
    (sd : ImplDef) (supId : TraitId) (rem : Nat) : KRes :=
  engKAll (fun j r =>
    let im := implAt p j
    match wbAnd (wbNot im.isBuiltin) (wbAnd (Nat.beq im.traitId supId) (wbNot (wbHasSizedSelf im))) with
    | false => engKOk r
    | true =>
      let code := match im.isNeg with | true => FailCode.coherenceNegOverlap | false => .coherenceOverlap
      engKAnd (engCheckPairDisjoint depth code sd.arityTy im.arityTy sd.selfTy sd.targs im.selfTy im.targs r) fun r1 =>
        checkNormHdrDisjoint core depth code sd im r1) rem (rangeList 0 p.impls.size)

def checkWallBSynthDyn (p : Prog) (core : EngCore) (depth rem : Nat) : KRes :=
  engKAll (fun dt r =>
    let sups := engCollectSuperTraits p (p.traits.size + 1) dt.1 dt.2.1
    engKAll (fun sup r1 =>
      checkWallBSynthDynOne p core depth (synthDynImpl dt.1 dt.2.1 dt.2.2 sup.1 sup.2) sup.1 r1) r sups)
    rem (collectDynTraits p)

def checkWallBCoherence (p : Prog) (core : EngCore) (depth rem : Nat) : KRes :=
  engKAnd (checkWallBFlagHygiene p rem) fun r1 =>
  engKAnd (checkWallBPairsOuter p core depth 0 r1 p.impls.size) fun r2 =>
    checkWallBSynthDyn p core depth r2

/- 5. Top-level Wall A+B verified program checker (`[]` axioms) -/
def checkProgWallBDetailed (fuel : Nat) (p : Prog) : CheckReport :=
  match fuel with
  | 0 => { ok := false, fuelExhausted := true, fuelUsed := 0, reason := some .fuelExhausted, obResults := [] }
  | f + 1 =>
    let budget := f + 1; let depth := engNatMin budget 256; let vtbl := computeAdtVariances p true
    let res := wallBResolver p
    let core := engCoreLoopWith p res vtbl false depth
    let coreFn := engCoreLoopWith p res vtbl true depth
    let rCoh := checkWallBCoherence p core depth budget
    let r1 := engCheckArr p.adts engDAdt (fun _ a r => cAdt core a r) 0 rCoh.rem rCoh p.adts.size
    let r2 := engCheckArr p.traits engDTrait (fun _ t r => cTrait p core t r) 0 r1.rem r1 p.traits.size
    let r3 := engCheckArr p.impls engDImpl (fun _ im r => cImpl p core im r) 0 r2.rem r2 p.impls.size
    let r4 := engCheckArr p.opaques engDOpaq (fun i o r => cOpaque core i o r) 0 r3.rem r3 p.opaques.size
    let r5 := engCheckArr p.consts engDConst (fun _ c r => cConst core c r) 0 r4.rem r4 p.consts.size
    let r6 := engCheckArr p.fns engDFn (fun _ fn r => cFn p coreFn fn r) 0 r5.rem r5 p.fns.size
    let fin := engCheckObsWith p res core coreFn rCoh r6.rem r6 [] p.obligations
    let fuelEx := match fin.1.val with | .unknown => true | .t | .f => false
    { ok := K3.collapse .pos fin.1.val, fuelExhausted := fuelEx, fuelUsed := Nat.sub budget fin.1.rem,
      reason := fin.1.code, obResults := fin.2 }

def checkProgWallB (fuel : Nat) (p : Prog) : Except FailCode Unit :=
  match fuel with
  | 0 => .error .fuelExhausted
  | f + 1 =>
    let rep := checkProgWallBDetailed (f + 1) p
    match rep.ok with
    | true => .ok ()
    | false => match rep.fuelExhausted with
      | true => .error .fuelExhausted
      | false => match rep.reason with | some c => .error c | none => .error .stmtErr

end MiniRustTy
