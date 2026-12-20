/-
  MiniRustTy.WallD.Semantics
  Concrete operational CFG machine for Wall D (`rust_cfg_v1`):
  - Tagged runtime borrows (`CfgRuntimeBorrow`, Miri / Stacked Borrows style)
  - Concrete state (`CfgState`), stuck reasons (`StuckReason`), outcomes (`StepOutcome`)
  - Pure concrete single-step transition `stepCfg` and `n`-step runner `runSteps`
    (zero references to static liveness or abstract analysis, strictly `[]` axioms!)
  - Soundness certificate predicate `ValidAnalysis` / `ValidCfgProg`
  - Concrete-to-abstract simulation relation `StateRel`.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.Polonius

namespace MiniRustTy.WallD

inductive StuckReason where
  | useAfterFree
  | aliasingMut
  | uninitDeref
  | danglingOrigin
  deriving Repr

structure CfgRuntimeBorrow where
  tag      : Nat
  loanId   : LoanId
  origin   : OriginId
  place    : ConcretePlace
  kind     : LoanKind
  isActive : Bool
  poisoned : Option StuckReason
  deriving Repr

structure CfgState where
  bb           : BlockId
  stmtIdx      : Nat
  initLocals   : NatSet
  uninitPlaces : List ConcretePlace
  cellVal      : LocalId -> Nat
  oracle       : Nat -> Nat
  stepCount    : Nat
  nextTag      : Nat
  borrows      : List CfgRuntimeBorrow
  localBorrows : List NatSet
  twoPhaseCur  : List (Prod LoanId Nat)
  escapedTags  : NatSet
  originLoans  : OriginMap
  originReach  : OriginMap
  halted       : Bool

inductive StepOutcome where
  | stepped (st : CfgState)
  | halted
  | stuck (reason : StuckReason)

def initCfgState (cfg : CfgProg) (initEnv : LocalId -> Nat) (oracle : Nat -> Nat) : CfgState :=
  { bb := cfg.entry
    stmtIdx := 0
    initLocals := initEntryLocals cfg
    uninitPlaces := []
    cellVal := initEnv
    oracle := oracle
    stepCount := 0
    nextTag := 0
    borrows := []
    localBorrows := initEmptyMap cfg.locals.length
    twoPhaseCur := []
    escapedTags := []
    originLoans := initEmptyMap cfg.origins.length
    originReach := initReflMap cfg.origins.length
    halted := false }

/- Concrete operational helpers (strictly `[]` axioms) -/
def concreteIsDefInit (st : CfgState) (p : Place) : Bool :=
  let cp := evalPlace st.cellVal p
  wdAnd (memNat p.localId st.initLocals)
        (wdNot (wdAny (fun cu => concretePlaceOverlaps cu cp) st.uninitPlaces))

def findPoisonedInTags (borrows : List CfgRuntimeBorrow) (tags : NatSet) : Option StuckReason :=
  match borrows with
  | [] => none
  | b :: bs =>
    match memNat b.tag tags with
    | false => findPoisonedInTags bs tags
    | true =>
      match b.poisoned with
      | some r => some r
      | none => findPoisonedInTags bs tags

def checkLocalUnpoisoned (st : CfgState) (loc : LocalId) : Option StuckReason :=
  findPoisonedInTags st.borrows (getMapSet st.localBorrows loc)

def checkEscapedUnpoisoned (st : CfgState) : Option StuckReason :=
  findPoisonedInTags st.borrows st.escapedTags

def checkLocalsUnpoisoned (st : CfgState) : List LocalId -> Option StuckReason
  | [] => none
  | x :: xs =>
    match checkLocalUnpoisoned st x with
    | some r => some r
    | none => checkLocalsUnpoisoned st xs

def concreteBorrowConflicts (b : CfgRuntimeBorrow) (ak : AccessKind) (cp : ConcretePlace) : Bool :=
  match b.isActive with
  | true =>
    match b.kind with
    | .shared =>
      match ak with
      | .read => false
      | .sharedBorrow => false
      | .write => concretePlaceOverlaps b.place cp
      | .mutBorrow => concretePlaceOverlaps b.place cp
      | .dropOrDead => concretePlaceOverlaps b.place cp
    | .mutLoan => concretePlaceOverlaps b.place cp
    | .twoPhase => concretePlaceOverlaps b.place cp
  | false =>
    match ak with
    | .read => false
    | .sharedBorrow => false
    | .write => wdOr (concretePlaceOverlaps b.place cp) (concreteIsStrictPrefix cp b.place)
    | .mutBorrow => wdOr (concretePlaceOverlaps b.place cp) (concreteIsStrictPrefix cp b.place)
    | .dropOrDead => wdOr (concretePlaceOverlaps b.place cp) (concreteIsStrictPrefix cp b.place)

def poisonReasonFor : AccessKind -> StuckReason
  | .dropOrDead => .useAfterFree
  | .read => .aliasingMut
  | .sharedBorrow => .aliasingMut
  | .write => .aliasingMut
  | .mutBorrow => .aliasingMut

def poisonBorrowOne (skipLoan : Option LoanId) (ak : AccessKind) (cp : ConcretePlace)
    (b : CfgRuntimeBorrow) : CfgRuntimeBorrow :=
  match b.poisoned with
  | some _ => b
  | none =>
    match skipMatch skipLoan b.loanId with
    | true => b
    | false =>
      match concreteBorrowConflicts b ak cp with
      | true => { b with poisoned := some (poisonReasonFor ak) }
      | false => b

def poisonBorrows (borrows : List CfgRuntimeBorrow) (skipLoan : Option LoanId)
    (ak : AccessKind) (cp : ConcretePlace) : List CfgRuntimeBorrow :=
  wdMap (poisonBorrowOne skipLoan ak cp) borrows

def poisonTwoPhaseResOne (lid : LoanId) (cp : ConcretePlace)
    (b : CfgRuntimeBorrow) : CfgRuntimeBorrow :=
  match b.poisoned with
  | some _ => b
  | none =>
    match b.isActive with
    | true =>
      match wdEqNat b.loanId lid with
      | true => { b with poisoned := some .aliasingMut }
      | false =>
        match b.kind with
        | .shared => b
        | .mutLoan =>
          match concretePlaceOverlaps b.place cp with
          | true => { b with poisoned := some .aliasingMut }
          | false => b
        | .twoPhase =>
          match concretePlaceOverlaps b.place cp with
          | true => { b with poisoned := some .aliasingMut }
          | false => b
    | false =>
      match wdOr (concretePlaceOverlaps b.place cp) (concreteIsStrictPrefix cp b.place) with
      | true => { b with poisoned := some .aliasingMut }
      | false => b

def poisonForTwoPhaseReserve (borrows : List CfgRuntimeBorrow) (lid : LoanId)
    (cp : ConcretePlace) : List CfgRuntimeBorrow :=
  wdMap (poisonTwoPhaseResOne lid cp) borrows

def assocLoanTag (lid : LoanId) : List (Prod LoanId Nat) -> Option Nat
  | [] => none
  | (l, t) :: rs =>
    match wdEqNat l lid with
    | true => some t
    | false => assocLoanTag lid rs

def setLoanTag (lid : LoanId) (t : Nat) : List (Prod LoanId Nat) -> List (Prod LoanId Nat)
  | [] => [(lid, t)]
  | (l, t0) :: rs =>
    match wdEqNat l lid with
    | true => (lid, t) :: rs
    | false => (l, t0) :: setLoanTag lid t rs

def activateBorrowTag (targetTag : Nat) (b : CfgRuntimeBorrow) : CfgRuntimeBorrow :=
  match wdEqNat b.tag targetTag with
  | false => b
  | true =>
    match b.poisoned with
    | some _ => b
    | none =>
      match b.isActive with
      | true => { b with poisoned := some .aliasingMut }
      | false => { b with isActive := true }

def markConcreteUninit (st : CfgState) (p : Place) : CfgState :=
  let cp := evalPlace st.cellVal p
  let il := match p.projs with
    | [] => removeNat p.localId st.initLocals
    | _ :: _ => st.initLocals
  { st with initLocals := il, uninitPlaces := cp :: st.uninitPlaces }

def markConcreteLocalInit (st : CfgState) (loc : LocalId) : CfgState :=
  { st with
      initLocals := insertNat loc st.initLocals
      uninitPlaces := wdFilter (fun cu => wdNot (wdEqNat cu.localId loc)) st.uninitPlaces }

def markConcreteInit (st : CfgState) (p : Place) : CfgState :=
  match p.projs with
  | [] => markConcreteLocalInit st p.localId
  | _ :: _ =>
    match hasDynamicIndex p with
    | true => st
    | false =>
      let cp := evalPlace st.cellVal p
      { st with uninitPlaces := wdFilter (fun cu => wdNot (concreteIsPrefix cp cu)) st.uninitPlaces }

def propagateConcreteEdges (cfg : CfgProg) (st : CfgState) (edges : List OutlivesEdge) : CfgState :=
  let r0 := wdFoldl (fun m e => addEdgeRaw m e.sub e.sup) st.originReach edges
  let r := closeReach cfg.origins.length r0
  let l := propagateLoansAlongReach st.originLoans r
  { st with originLoans := l, originReach := r }

def checkConcreteOriginGate (cfg : CfgProg) (st : CfgState) : Bool :=
  let univ := univClosureOf cfg
  let dummy : AbsState :=
    { initLocals := [], uninitSubpaths := [], reserved := [], active := [],
      originLoans := st.originLoans, originReach := st.originReach }
  match checkOriginGate cfg univ dummy with
  | .ok () => true
  | .error _ => false

def tagFitsOrigins (borrows : List CfgRuntimeBorrow) (originLoans : OriginMap)
    (origs : List OriginId) (t : Nat) : Bool :=
  wdAll (fun b =>
    match wdEqNat b.tag t with
    | false => true
    | true => wdAny (fun o => memNat b.loanId (getMapSet originLoans o)) origs) borrows

def filterTagsForLocal (cfg : CfgProg) (st : CfgState) (dst : LocalId) (tags : NatSet) : NatSet :=
  wdFilter (tagFitsOrigins st.borrows st.originLoans (localAt cfg dst).origins) tags

def addEscapedFromTags (cfg : CfgProg) (st : CfgState) (tags : NatSet) : CfgState :=
  let nonLocs := nonLocalOrigins cfg
  let addTags := wdFilter (fun t =>
    wdAll (fun b =>
      match wdEqNat b.tag t with
      | false => true
      | true => wdAny (fun u => memNat b.loanId (getMapSet st.originLoans u)) nonLocs) st.borrows) tags
  { st with escapedTags := unionNat st.escapedTags addTags }

def checkPlaceInitConcrete (st : CfgState) (p : Place) : Bool :=
  wdAnd (wdAll (fun idx => concreteIsDefInit st (mkLocalPlace idx)) (indexReads p))
        (wdAll (fun q => concreteIsDefInit st q) (derefPrefixes p))

def checkPlaceUnpoisonedConcrete (st : CfgState) (p : Place) : Option StuckReason :=
  match checkLocalsUnpoisoned st (indexReads p) with
  | some r => some r
  | none =>
    match placeDerefNonEmpty p with
    | false => none
    | true => checkLocalUnpoisoned st p.localId

def poisonPlaceAuxConcrete (st : CfgState) (skipLoan : Option LoanId) (p : Place) : CfgState :=
  let b1 := wdFoldl (fun bs idx =>
    poisonBorrows bs skipLoan .read (evalPlace st.cellVal (mkLocalPlace idx))) st.borrows (indexReads p)
  let b2 := wdFoldl (fun bs q =>
    poisonBorrows bs skipLoan .read (evalPlace st.cellVal q)) b1 (derefPrefixes p)
  { st with borrows := b2 }

def stepCallArgsConcrete (st : CfgState) (accTags : NatSet) :
    List Place -> List Bool -> Except StuckReason (Prod CfgState NatSet)
  | [], _ => .ok (st, accTags)
  | _, [] => .ok (st, accTags)
  | a :: ra, m :: rm =>
    match checkPlaceInitConcrete st a with
    | false => .error .uninitDeref
    | true =>
      match concreteIsDefInit st a with
      | false => .error .uninitDeref
      | true =>
        match checkPlaceUnpoisonedConcrete st a with
        | some r => .error r
        | none =>
          match checkLocalUnpoisoned st a.localId with
          | some r => .error r
          | none =>
            let acc' := unionNat accTags (getMapSet st.localBorrows a.localId)
            let st1 := poisonPlaceAuxConcrete st none a
            let cp := evalPlace st1.cellVal a
            let st2 := match m with
              | true =>
                markConcreteUninit { st1 with borrows := poisonBorrows st1.borrows none .write cp } a
              | false =>
                { st1 with borrows := poisonBorrows st1.borrows none .read cp }
            match checkEscapedUnpoisoned st2 with
            | some r => .error r
            | none => stepCallArgsConcrete st2 acc' ra rm

def stepBindsConcrete (cfg : CfgProg) (st : CfgState) (srcTags : NatSet)
    (valStep : Nat) : List LocalId -> Except StuckReason CfgState
  | [] => .ok st
  | b :: bs =>
    let st1 := { st with borrows := poisonBorrows st.borrows none .write (evalPlace st.cellVal (mkLocalPlace b)) }
    match checkEscapedUnpoisoned st1 with
    | some r => .error r
    | none =>
      let st2 := markConcreteLocalInit st1 b
      let kept := filterTagsForLocal cfg st2 b srcTags
      let lb' := wdSet st2.localBorrows b kept
      let cv' := fun l => match wdEqNat l b with | true => st2.oracle valStep | false => st2.cellVal l
      stepBindsConcrete cfg { st2 with localBorrows := lb', cellVal := cv' } srcTags (valStep + 1) bs

def stepStmtConcrete (cfg : CfgProg) (st : CfgState) (stmt : CfgStmt) : Except StuckReason CfgState :=
  match stmt with
  | .storageLive x =>
    let st1 := { st with borrows := poisonBorrows st.borrows none .dropOrDead (evalPlace st.cellVal (mkLocalPlace x)) }
    match checkEscapedUnpoisoned st1 with
    | some r => .error r
    | none =>
      .ok { st1 with
        initLocals := removeNat x st1.initLocals
        uninitPlaces := wdFilter (fun cu => wdNot (wdEqNat cu.localId x)) st1.uninitPlaces
        localBorrows := wdSet st1.localBorrows x [] }
  | .storageDead x =>
    let st1 := { st with borrows := poisonBorrows st.borrows none .dropOrDead (evalPlace st.cellVal (mkLocalPlace x)) }
    match checkEscapedUnpoisoned st1 with
    | some r => .error r
    | none =>
      .ok { st1 with
        initLocals := removeNat x st1.initLocals
        uninitPlaces := evalPlace st1.cellVal (mkLocalPlace x) :: st1.uninitPlaces
        localBorrows := wdSet st1.localBorrows x [] }
  | .drop x =>
    match checkLocalUnpoisoned st x with
    | some r => .error r
    | none =>
      let st1 := { st with borrows := poisonBorrows st.borrows none .dropOrDead (evalPlace st.cellVal (mkLocalPlace x)) }
      match checkEscapedUnpoisoned st1 with
      | some r => .error r
      | none =>
        .ok { st1 with
          initLocals := removeNat x st1.initLocals
          uninitPlaces := evalPlace st1.cellVal (mkLocalPlace x) :: st1.uninitPlaces
          localBorrows := wdSet st1.localBorrows x [] }
  | .assign lhs rhs outs =>
    match checkPlaceInitConcrete st lhs with
    | false => .error .uninitDeref
    | true =>
      match checkPlaceUnpoisonedConcrete st lhs with
      | some r => .error r
      | none =>
        let st1 := poisonPlaceAuxConcrete st none lhs
        let rhsRes : Except StuckReason (Prod CfgState (Prod NatSet Nat)) := match rhs with
          | .constVal v => .ok (st1, ([], v))
          | .copy p =>
            match checkPlaceInitConcrete st1 p with
            | false => .error .uninitDeref
            | true =>
              match concreteIsDefInit st1 p with
              | false => .error .uninitDeref
              | true =>
                match checkPlaceUnpoisonedConcrete st1 p with
                | some r => .error r
                | none =>
                  match checkLocalUnpoisoned st1 p.localId with
                  | some r => .error r
                  | none =>
                    let sTags := getMapSet st1.localBorrows p.localId
                    let v := st1.cellVal p.localId
                    let st2a := poisonPlaceAuxConcrete st1 none p
                    let st2b := { st2a with borrows := poisonBorrows st2a.borrows none .read (evalPlace st2a.cellVal p) }
                    .ok (st2b, (sTags, v))
          | .move p =>
            match checkPlaceInitConcrete st1 p with
            | false => .error .uninitDeref
            | true =>
              match concreteIsDefInit st1 p with
              | false => .error .uninitDeref
              | true =>
                match checkPlaceUnpoisonedConcrete st1 p with
                | some r => .error r
                | none =>
                  match checkLocalUnpoisoned st1 p.localId with
                  | some r => .error r
                  | none =>
                    let sTags := getMapSet st1.localBorrows p.localId
                    let v := st1.cellVal p.localId
                    let st2a := poisonPlaceAuxConcrete st1 none p
                    let st2b := { st2a with borrows := poisonBorrows st2a.borrows none .write (evalPlace st2a.cellVal p) }
                    .ok (markConcreteUninit st2b p, (sTags, v))
        match rhsRes with
        | .error r => .error r
        | .ok (st2, (srcTags, newVal)) =>
          let st3 := { st2 with borrows := poisonBorrows st2.borrows none .write (evalPlace st2.cellVal lhs) }
          let st4 := propagateConcreteEdges cfg (markConcreteInit st3 lhs) outs
          match checkConcreteOriginGate cfg st4 with
          | false => .error .danglingOrigin
          | true =>
            let kept := filterTagsForLocal cfg st4 lhs.localId srcTags
            let lb' := match lhs.projs with
              | [] => wdSet st4.localBorrows lhs.localId kept
              | _ :: _ => wdSet st4.localBorrows lhs.localId (unionNat (getMapSet st4.localBorrows lhs.localId) kept)
            let cv' := match lhs.projs with
              | [] => fun l => match wdEqNat l lhs.localId with | true => newVal | false => st4.cellVal l
              | _ :: _ => st4.cellVal
            let st5 := addEscapedFromTags cfg { st4 with localBorrows := lb', cellVal := cv' } srcTags
            match checkEscapedUnpoisoned st5 with
            | some r => .error r
            | none => .ok st5
  | .borrow dst lid outs =>
    let ln := loanAt cfg lid
    match checkPlaceInitConcrete st ln.place with
    | false => .error .uninitDeref
    | true =>
      match concreteIsDefInit st ln.place with
      | false => .error .uninitDeref
      | true =>
        match checkPlaceUnpoisonedConcrete st ln.place with
        | some r => .error r
        | none =>
          match checkLocalUnpoisoned st ln.place.localId with
          | some r => .error r
          | none =>
            let cp := evalPlace st.cellVal ln.place
            let st1 := poisonPlaceAuxConcrete st none ln.place
            let b2 := match ln.kind with
              | .shared => poisonBorrows st1.borrows none .sharedBorrow cp
              | .mutLoan => poisonBorrows st1.borrows none .mutBorrow cp
              | .twoPhase => poisonForTwoPhaseReserve st1.borrows lid cp
            let b3 := poisonBorrows b2 none .write (evalPlace st1.cellVal (mkLocalPlace dst))
            let newTag := st1.nextTag
            let isAct := match ln.kind with | .twoPhase => false | .shared => true | .mutLoan => true
            let nb : CfgRuntimeBorrow :=
              { tag := newTag, loanId := lid, origin := ln.origin,
                place := cp, kind := ln.kind, isActive := isAct, poisoned := none }
            let ol' := wdSet st1.originLoans ln.origin (insertNat lid (getMapSet st1.originLoans ln.origin))
            let dstEdges := wdMap (fun o => OutlivesEdge.mk ln.origin o) (localAt cfg dst).origins
            let st2 := propagateConcreteEdges cfg
              { st1 with borrows := nb :: b3, nextTag := newTag + 1, originLoans := ol' }
              (wdAppend dstEdges outs)
            match checkConcreteOriginGate cfg st2 with
            | false => .error .danglingOrigin
            | true =>
              let dstTags := match (localAt cfg dst).origins with | [] => [] | _ :: _ => [newTag]
              let lb' := wdSet st2.localBorrows dst dstTags
              let tp' := match ln.kind with
                | .twoPhase => setLoanTag lid newTag st2.twoPhaseCur
                | .shared => st2.twoPhaseCur
                | .mutLoan => st2.twoPhaseCur
              let st3 := markConcreteLocalInit { st2 with localBorrows := lb', twoPhaseCur := tp' } dst
              let st4 := addEscapedFromTags cfg st3 [newTag]
              match checkEscapedUnpoisoned st4 with
              | some r => .error r
              | none => .ok st4
  | .activateTwoPhase lid =>
    let ln := loanAt cfg lid
    match ln.kind with
    | .shared => .error .aliasingMut
    | .mutLoan => .error .aliasingMut
    | .twoPhase =>
      match checkPlaceInitConcrete st ln.place with
      | false => .error .uninitDeref
      | true =>
        match checkPlaceUnpoisonedConcrete st ln.place with
        | some r => .error r
        | none =>
          let st1 := poisonPlaceAuxConcrete st (some lid) ln.place
          let cp := evalPlace st1.cellVal ln.place
          let b2 := poisonBorrows st1.borrows (some lid) .write cp
          let b3 := match assocLoanTag lid st1.twoPhaseCur with
            | none => b2
            | some t => wdMap (activateBorrowTag t) b2
          let st2 := { st1 with borrows := b3 }
          match checkEscapedUnpoisoned st2 with
          | some r => .error r
          | none => .ok st2
  | .placeMention p =>
    match checkPlaceInitConcrete st p with
    | false => .error .uninitDeref
    | true =>
      match checkPlaceUnpoisonedConcrete st p with
      | some r => .error r
      | none =>
        let st1 := poisonPlaceAuxConcrete st none p
        match checkEscapedUnpoisoned st1 with
        | some r => .error r
        | none => .ok st1
  | .matchPattern p binds outs rd =>
    match checkPlaceInitConcrete st p with
    | false => .error .uninitDeref
    | true =>
      match checkPlaceUnpoisonedConcrete st p with
      | some r => .error r
      | none =>
        let rdInitOk := match rd with | false => true | true => concreteIsDefInit st p
        match rdInitOk with
        | false => .error .uninitDeref
        | true =>
          let rdUnp := match rd with | false => none | true => checkLocalUnpoisoned st p.localId
          match rdUnp with
          | some r => .error r
          | none =>
            let srcTags := match wdOr rd (placeDerefNonEmpty p) with
              | true => getMapSet st.localBorrows p.localId
              | false => []
            let st1 := poisonPlaceAuxConcrete st none p
            let st2 := match rd with
              | false => st1
              | true => { st1 with borrows := poisonBorrows st1.borrows none .read (evalPlace st1.cellVal p) }
            let st3 := propagateConcreteEdges cfg st2 outs
            match checkConcreteOriginGate cfg st3 with
            | false => .error .danglingOrigin
            | true =>
              match stepBindsConcrete cfg st3 srcTags st.stepCount binds with
              | .error r => .error r
              | .ok st4 =>
                let st5 := addEscapedFromTags cfg st4 srcTags
                match checkEscapedUnpoisoned st5 with
                | some r => .error r
                | none => .ok st5
  | .call _ args moves retLoc subs caps hrtb =>
    match stepCallArgsConcrete st [] args moves with
    | .error r => .error r
    | .ok (st1, argTags) =>
      let st2 := { st1 with borrows := poisonBorrows st1.borrows none .write (evalPlace st1.cellVal (mkLocalPlace retLoc)) }
      let st3 := propagateConcreteEdges cfg (markConcreteLocalInit st2 retLoc) (callAllEdges subs caps hrtb)
      match checkConcreteOriginGate cfg st3 with
      | false => .error .danglingOrigin
      | true =>
        let kept := filterTagsForLocal cfg st3 retLoc argTags
        let lb' := wdSet st3.localBorrows retLoc kept
        let cv' := fun l => match wdEqNat l retLoc with | true => st3.oracle st.stepCount | false => st3.cellVal l
        let st4 := addEscapedFromTags cfg { st3 with localBorrows := lb', cellVal := cv' } argTags
        match checkEscapedUnpoisoned st4 with
        | some r => .error r
        | none => .ok st4
  | .usePlace p =>
    match checkPlaceInitConcrete st p with
    | false => .error .uninitDeref
    | true =>
      match concreteIsDefInit st p with
      | false => .error .uninitDeref
      | true =>
        match checkPlaceUnpoisonedConcrete st p with
        | some r => .error r
        | none =>
          match checkLocalUnpoisoned st p.localId with
          | some r => .error r
          | none =>
            let st1 := poisonPlaceAuxConcrete st none p
            let st2 := { st1 with borrows := poisonBorrows st1.borrows none .read (evalPlace st1.cellVal p) }
            match checkEscapedUnpoisoned st2 with
            | some r => .error r
            | none => .ok st2

def stepTermConcrete (cfg : CfgProg) (st : CfgState) (term : CfgTerm) : StepOutcome :=
  match term with
  | .goto t =>
    .stepped { st with bb := t, stmtIdx := 0, stepCount := st.stepCount + 1 }
  | .branch c t e =>
    match concreteIsDefInit st (mkLocalPlace c) with
    | false => .stuck .uninitDeref
    | true =>
      match checkLocalUnpoisoned st c with
      | some r => .stuck r
      | none =>
        let st1 := { st with borrows := poisonBorrows st.borrows none .read (evalPlace st.cellVal (mkLocalPlace c)) }
        match checkEscapedUnpoisoned st1 with
        | some r => .stuck r
        | none =>
          let nxt := match wdEqNat (st1.cellVal c) 0 with | true => e | false => t
          .stepped { st1 with bb := nxt, stmtIdx := 0, stepCount := st1.stepCount + 1 }
  | .ret r outs =>
    match concreteIsDefInit st (mkLocalPlace r) with
    | false => .stuck .uninitDeref
    | true =>
      match checkLocalUnpoisoned st r with
      | some rsn => .stuck rsn
      | none =>
        let st1 := { st with borrows := poisonBorrows st.borrows none .read (evalPlace st.cellVal (mkLocalPlace r)) }
        let st2 := propagateConcreteEdges cfg st1 outs
        match checkConcreteOriginGate cfg st2 with
        | false => .stuck .danglingOrigin
        | true =>
          let st3 := addEscapedFromTags cfg st2 (getMapSet st2.localBorrows r)
          match checkEscapedUnpoisoned st3 with
          | some rsn => .stuck rsn
          | none => .halted

def stepCfg (cfg : CfgProg) (st : CfgState) : StepOutcome :=
  match st.halted with
  | true => .halted
  | false =>
    let blk := blockAt cfg st.bb
    match wdGetOpt blk.stmts st.stmtIdx with
    | some stmt =>
      match stepStmtConcrete cfg st stmt with
      | .error r => .stuck r
      | .ok st' => .stepped { st' with stmtIdx := st.stmtIdx + 1, stepCount := st.stepCount + 1 }
    | none => stepTermConcrete cfg st blk.term

def runSteps (cfg : CfgProg) : Nat -> CfgState -> StepOutcome
  | 0, st =>
    match st.halted with
    | true => .halted
    | false => .stepped st
  | n + 1, st =>
    match st.halted with
    | true => .halted
    | false =>
      match stepCfg cfg st with
      | .stepped st' => runSteps cfg n st'
      | .halted => .halted
      | .stuck r => .stuck r

/- Certificate validity & concrete-to-abstract simulation relation -/
def ValidAnalysis (cfg : CfgProg) (ann : CfgAnalysis) : Prop :=
  verifyAnalysis cfg ann = .ok ()

def ValidCfgProg (cfg : CfgProg) : Prop :=
  Exists fun ann => ValidAnalysis cfg ann

def absAt (cfg : CfgProg) (ann : CfgAnalysis) (bb : BlockId) (stmtIdx : Nat) : AbsState :=
  wdFoldl (transferStmtAbs cfg) (blockEntryAt cfg ann bb) ((blockAt cfg bb).stmts.take stmtIdx)

def liveAt (cfg : CfgProg) (ann : CfgAnalysis) (bb : BlockId) (stmtIdx : Nat) : NatSet :=
  liveStmtsBefore cfg ((blockAt cfg bb).stmts.drop stmtIdx)
    (liveTerm ann.liveEntry (blockAt cfg bb).term)

def StateRel (cfg : CfgProg) (ann : CfgAnalysis) (st : CfgState) : Prop :=
  st.halted = false /\
  memNat st.bb ann.reachable = true /\
  st.stmtIdx <= (blockAt cfg st.bb).stmts.length /\
  st.localBorrows.length = cfg.locals.length /\
  st.originLoans.length = cfg.origins.length /\
  st.originReach.length = cfg.origins.length /\
  subsetNat (absAt cfg ann st.bb st.stmtIdx).initLocals st.initLocals = true /\
  (forall cu, List.Mem cu st.uninitPlaces ->
    Exists fun u => Exists fun env0 =>
      List.Mem u (absAt cfg ann st.bb st.stmtIdx).uninitSubpaths /\ cu = evalPlace env0 u) /\
  subsetMap st.originLoans (absAt cfg ann st.bb st.stmtIdx).originLoans = true /\
  subsetMap st.originReach (absAt cfg ann st.bb st.stmtIdx).originReach = true /\
  (forall b, List.Mem b st.borrows ->
    b.tag < st.nextTag /\
    b.loanId < cfg.loans.length /\
    b.origin = (loanAt cfg b.loanId).origin /\
    b.kind = (loanAt cfg b.loanId).kind /\
    (b.isActive = false -> b.kind = .twoPhase) /\
    (Exists fun env0 => b.place = evalPlace env0 (loanAt cfg b.loanId).place) /\
    (b.poisoned = none ->
      (b.isActive = true -> memNat b.loanId (absAt cfg ann st.bb st.stmtIdx).active = true) /\
      (b.isActive = false -> memNat b.loanId (absAt cfg ann st.bb st.stmtIdx).reserved = true))) /\
  (forall x b, x < cfg.locals.length -> List.Mem b st.borrows ->
    memNat b.tag (getMapSet st.localBorrows x) = true ->
    (Exists fun o =>
      List.Mem o (localAt cfg x).origins /\
      memNat b.loanId (getMapSet (absAt cfg ann st.bb st.stmtIdx).originLoans o) = true) /\
    (memNat x (liveAt cfg ann st.bb st.stmtIdx) = true -> b.poisoned = none)) /\
  (forall b, List.Mem b st.borrows ->
    memNat b.tag st.escapedTags = true ->
    (Exists fun u =>
      u < cfg.origins.length /\
      isNonLocalOrigin cfg u = true /\
      memNat b.loanId (getMapSet (absAt cfg ann st.bb st.stmtIdx).originLoans u) = true) /\
    b.poisoned = none) /\
  (forall lid t b, List.Mem (lid, t) st.twoPhaseCur -> List.Mem b st.borrows ->
    b.tag = t -> b.loanId = lid) /\
  ((forall x t, x < cfg.locals.length -> memNat t (getMapSet st.localBorrows x) = true -> t < st.nextTag) /\
   (forall t, memNat t st.escapedTags = true -> t < st.nextTag) /\
   (forall lid t, List.Mem (lid, t) st.twoPhaseCur -> t < st.nextTag))

end MiniRustTy.WallD
