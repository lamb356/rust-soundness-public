/-
  MiniRustTy.WallD.Polonius
  Zero-axiom computable Wall D CFG / NLL / Polonius borrow checker (`D1`--`D4`):
  - Canonical sorted deduplicated `NatSet` and `PlaceSet`, `OriginMap`
  - Reachability (`computeReachable`), universal outlives closure (`computeUnivOutlives`),
    backwards liveness (`computeLiveLocals`)
  - Forward monotone dataflow fixed point (`analyzeCfg`) over
    `(initLocals, uninitSubpaths, reserved, active, originLoans, originReach)`
  - Single-pass certificate verifier (`verifyAnalysis`), `checkCfgProgDetailed`,
    and fuel-bounded fail-closed `checkCfgProg` (`fuel = 0 -> .error .fuelExhausted`).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, strictly [] axioms).
-/
import MiniRustTy.WallD.Place

namespace MiniRustTy.WallD

abbrev NatSet    := List Nat
abbrev PlaceSet  := List Place
abbrev OriginMap := List NatSet

/- Canonical NatSet operations (strictly `[]` axioms) -/
def memNat (x : Nat) : NatSet -> Bool
  | [] => false
  | y :: ys =>
    match wdEqNat x y with
    | true => true
    | false => memNat x ys

def insertNat (x : Nat) : NatSet -> NatSet
  | [] => [x]
  | y :: ys =>
    match wdEqNat x y with
    | true => y :: ys
    | false =>
      match wdLtNat x y with
      | true => x :: y :: ys
      | false => y :: insertNat x ys

def removeNat (x : Nat) : NatSet -> NatSet
  | [] => []
  | y :: ys =>
    match wdEqNat x y with
    | true => removeNat x ys
    | false => y :: removeNat x ys

def unionNat (a b : NatSet) : NatSet :=
  wdFoldl (fun acc x => insertNat x acc) a b

def interNat (a b : NatSet) : NatSet :=
  wdFilter (fun x => memNat x b) a

def diffNat (a b : NatSet) : NatSet :=
  wdFilter (fun x => wdNot (memNat x b)) a

def subsetNat (a b : NatSet) : Bool :=
  wdAll (fun x => memNat x b) a

def eqNatSet (a b : NatSet) : Bool :=
  wdAnd (subsetNat a b) (subsetNat b a)

def natSetOfList (xs : List Nat) : NatSet :=
  wdFoldl (fun acc x => insertNat x acc) [] xs

/- Canonical PlaceSet operations (strictly `[]` axioms) -/
def memPlace (p : Place) : PlaceSet -> Bool
  | [] => false
  | q :: qs =>
    match placeEq p q with
    | true => true
    | false => memPlace p qs

def insertPlace (p : Place) : PlaceSet -> PlaceSet
  | [] => [p]
  | q :: qs =>
    match placeEq p q with
    | true => q :: qs
    | false =>
      match placeLt p q with
      | true => p :: q :: qs
      | false => q :: insertPlace p qs

def unionPlace (a b : PlaceSet) : PlaceSet :=
  wdFoldl (fun acc p => insertPlace p acc) a b

def subsetPlace (a b : PlaceSet) : Bool :=
  wdAll (fun p => memPlace p b) a

def eqPlaceSet (a b : PlaceSet) : Bool :=
  wdAnd (subsetPlace a b) (subsetPlace b a)

def removeLocalPlaces (loc : LocalId) (ps : PlaceSet) : PlaceSet :=
  wdFilter (fun p => wdNot (wdEqNat p.localId loc)) ps

def removePrefixPlaces (pfx : Place) (ps : PlaceSet) : PlaceSet :=
  wdFilter (fun p => wdNot (isPrefix pfx p)) ps

/- OriginMap operations (strictly `[]` axioms) -/
def getMapSet (m : OriginMap) (i : Nat) : NatSet :=
  wdGetD m i []

def initEmptyMap (n : Nat) : OriginMap :=
  wdReplicate n []

def initReflMap (n : Nat) : OriginMap :=
  wdMap (fun i => [i]) (wdRange 0 n)

def unionMap : OriginMap -> OriginMap -> OriginMap
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => unionNat x y :: unionMap xs ys

def subsetMapAux (a b : OriginMap) : List Nat -> Bool
  | [] => true
  | i :: is => wdAnd (subsetNat (getMapSet a i) (getMapSet b i)) (subsetMapAux a b is)

def subsetMap (a b : OriginMap) : Bool :=
  wdAnd (wdEqNat a.length b.length) (subsetMapAux a b (wdRange 0 a.length))

def eqMap (a b : OriginMap) : Bool :=
  wdAnd (subsetMap a b) (subsetMap b a)

def addEdgeRaw (m : OriginMap) (sub sup : OriginId) : OriginMap :=
  wdSet m sub (insertNat sup (getMapSet m sub))

def closeReachStep (m : OriginMap) : OriginMap :=
  let n := m.length
  wdMap (fun i =>
    let cur := getMapSet m i
    wdFoldl (fun acc mid => unionNat acc (getMapSet m mid)) cur cur) (wdRange 0 n)

def closeReachAux : Nat -> OriginMap -> OriginMap
  | 0, m => m
  | f + 1, m =>
    let m' := closeReachStep m
    match eqMap m m' with
    | true => m
    | false => closeReachAux f m'

def closeReach (n : Nat) (m : OriginMap) : OriginMap :=
  closeReachAux (n + 1) m

def propagateLoansAlongReach (loans reach : OriginMap) : OriginMap :=
  let n := reach.length
  let idxs := wdRange 0 n
  wdMap (fun y =>
    wdFoldl (fun acc x =>
      match memNat y (getMapSet reach x) with
      | true => unionNat acc (getMapSet loans x)
      | false => acc) (getMapSet loans y) idxs) idxs

/- Reachability, Universal Outlives, and Backwards Liveness -/
def termSuccs : CfgTerm -> List BlockId
  | .goto t => [t]
  | .branch _ t e => [t, e]
  | .ret _ _ => []

def reachStep (cfg : CfgProg) (reach : NatSet) : NatSet :=
  wdFoldl (fun acc bb =>
    wdFoldl (fun a s => insertNat s a) acc (termSuccs (blockAt cfg bb).term)) reach reach

def computeReachableAux (cfg : CfgProg) : Nat -> NatSet -> Except CfgFailCode (Prod NatSet Nat)
  | 0, _ => .error .fuelExhausted
  | f + 1, cur =>
    let nxt := reachStep cfg cur
    match eqNatSet cur nxt with
    | true => .ok (cur, f)
    | false => computeReachableAux cfg f nxt

def computeReachable (fuel : Nat) (cfg : CfgProg) : Except CfgFailCode (Prod NatSet Nat) :=
  computeReachableAux cfg fuel [cfg.entry]

def isNonLocalKind : OriginKind -> Bool
  | .fnLocal => false
  | .universal => true
  | .static => true
  | .placeholder => true

def isStaticKind : OriginKind -> Bool
  | .static => true
  | .fnLocal => false
  | .universal => false
  | .placeholder => false

def isNonLocalOrigin (cfg : CfgProg) (o : OriginId) : Bool :=
  isNonLocalKind (originAt cfg o).kind

def isStaticOrigin (cfg : CfgProg) (o : OriginId) : Bool :=
  isStaticKind (originAt cfg o).kind

def initUnivMap (cfg : CfgProg) : OriginMap :=
  let n := cfg.origins.length
  let base := initReflMap n
  wdFoldl (fun m e => addEdgeRaw m e.sub e.sup) base cfg.universalAssumptions

def computeUnivAux : Nat -> OriginMap -> Except CfgFailCode (Prod OriginMap Nat)
  | 0, _ => .error .fuelExhausted
  | f + 1, m =>
    let m' := closeReachStep m
    match eqMap m m' with
    | true => .ok (m, f)
    | false => computeUnivAux f m'

def computeUnivOutlives (fuel : Nat) (cfg : CfgProg) : Except CfgFailCode (Prod OriginMap Nat) :=
  computeUnivAux fuel (initUnivMap cfg)

def univClosureOf (cfg : CfgProg) : OriginMap :=
  closeReach cfg.origins.length (initUnivMap cfg)

def univOutlives (cfg : CfgProg) (univ : OriginMap) (u1 u2 : OriginId) : Bool :=
  wdOr (wdEqNat u1 u2) (wdOr (isStaticOrigin cfg u1) (memNat u2 (getMapSet univ u1)))

def rhsLocals : Rvalue -> NatSet
  | .constVal _ => []
  | .copy p => insertNat p.localId (natSetOfList (indexReads p))
  | .move p => insertNat p.localId (natSetOfList (indexReads p))

def placeDerefNonEmpty (p : Place) : Bool :=
  match derefPrefixes p with
  | [] => false
  | _ :: _ => true

def argsLocals (args : List Place) : NatSet :=
  wdFoldl (fun acc a => unionNat acc (insertNat a.localId (natSetOfList (indexReads a)))) [] args

def liveTerm (liveEntry : List NatSet) : CfgTerm -> NatSet
  | .goto t => getMapSet liveEntry t
  | .branch c t e => insertNat c (unionNat (getMapSet liveEntry t) (getMapSet liveEntry e))
  | .ret r _ => [r]

def liveStmtBefore (cfg : CfgProg) (stmt : CfgStmt) (liveAfter : NatSet) : NatSet :=
  match stmt with
  | .storageLive x => removeNat x liveAfter
  | .storageDead x => removeNat x liveAfter
  | .drop x => insertNat x liveAfter
  | .assign lhs rhs _ =>
    let killed := match lhs.projs with | [] => [lhs.localId] | _ :: _ => []
    let u0 := unionNat (natSetOfList (indexReads lhs)) (rhsLocals rhs)
    let u := match placeDerefNonEmpty lhs with | true => insertNat lhs.localId u0 | false => u0
    unionNat (diffNat liveAfter killed) u
  | .borrow dst lid _ =>
    let lp := (loanAt cfg lid).place
    unionNat (removeNat dst liveAfter) (insertNat lp.localId (natSetOfList (indexReads lp)))
  | .activateTwoPhase lid =>
    let lp := (loanAt cfg lid).place
    unionNat liveAfter (insertNat lp.localId (natSetOfList (indexReads lp)))
  | .placeMention p =>
    let u0 := natSetOfList (indexReads p)
    let u := match placeDerefNonEmpty p with | true => insertNat p.localId u0 | false => u0
    unionNat liveAfter u
  | .matchPattern p binds _ rd =>
    let base := diffNat liveAfter (natSetOfList binds)
    let u0 := natSetOfList (indexReads p)
    let u := match wdOr rd (placeDerefNonEmpty p) with | true => insertNat p.localId u0 | false => u0
    unionNat base u
  | .call _ args _ retLoc _ _ _ =>
    unionNat (removeNat retLoc liveAfter) (argsLocals args)
  | .usePlace p =>
    unionNat liveAfter (insertNat p.localId (natSetOfList (indexReads p)))

def liveStmtsBefore (cfg : CfgProg) : List CfgStmt -> NatSet -> NatSet
  | [], endLive => endLive
  | s :: rs, endLive => liveStmtBefore cfg s (liveStmtsBefore cfg rs endLive)

def liveBlockBefore (cfg : CfgProg) (liveEntry : List NatSet) (blk : CfgBlock) : NatSet :=
  liveStmtsBefore cfg blk.stmts (liveTerm liveEntry blk.term)

def liveStep (cfg : CfgProg) (reach : NatSet) (liveEntry : List NatSet) : List NatSet :=
  let nBlk := cfg.blocks.length
  wdMap (fun bb =>
    let cur := getMapSet liveEntry bb
    match memNat bb reach with
    | false => cur
    | true => unionNat cur (liveBlockBefore cfg liveEntry (blockAt cfg bb))) (wdRange 0 nBlk)

def computeLiveAux (cfg : CfgProg) (reach : NatSet) :
    Nat -> List NatSet -> Except CfgFailCode (Prod (List NatSet) Nat)
  | 0, _ => .error .fuelExhausted
  | f + 1, cur =>
    let nxt := liveStep cfg reach cur
    match eqMap cur nxt with
    | true => .ok (cur, f)
    | false => computeLiveAux cfg reach f nxt

def computeLiveLocals (fuel : Nat) (cfg : CfgProg) (reach : NatSet) :
    Except CfgFailCode (Prod (List NatSet) Nat) :=
  computeLiveAux cfg reach fuel (initEmptyMap cfg.blocks.length)

/- Abstract state, lattice, and transfer (`D1`--`D4`) -/
structure AbsState where
  initLocals     : NatSet
  uninitSubpaths : PlaceSet
  reserved       : NatSet
  active         : NatSet
  originLoans    : OriginMap
  originReach    : OriginMap
  deriving Repr

def initEntryLocals (cfg : CfgProg) : NatSet :=
  wdFoldl (fun acc loc =>
    match loc.initAtEntry with
    | true => insertNat loc.id acc
    | false => acc) [] cfg.locals

def initAbsState (cfg : CfgProg) : AbsState :=
  { initLocals := initEntryLocals cfg
    uninitSubpaths := []
    reserved := []
    active := []
    originLoans := initEmptyMap cfg.origins.length
    originReach := initReflMap cfg.origins.length }

def closeAbsOrigins (cfg : CfgProg) (st : AbsState) : AbsState :=
  let r := closeReach cfg.origins.length st.originReach
  let l := propagateLoansAlongReach st.originLoans r
  { st with originLoans := l, originReach := r }

def joinAbsState (cfg : CfgProg) (a b : AbsState) : AbsState :=
  closeAbsOrigins cfg
    { initLocals := interNat a.initLocals b.initLocals
      uninitSubpaths := unionPlace a.uninitSubpaths b.uninitSubpaths
      reserved := unionNat a.reserved b.reserved
      active := unionNat a.active b.active
      originLoans := unionMap a.originLoans b.originLoans
      originReach := unionMap a.originReach b.originReach }

def absLe (a b : AbsState) : Bool :=
  wdAnd (subsetNat b.initLocals a.initLocals)
    (wdAnd (subsetPlace a.uninitSubpaths b.uninitSubpaths)
      (wdAnd (subsetNat a.reserved b.reserved)
        (wdAnd (subsetNat a.active b.active)
          (wdAnd (subsetMap a.originLoans b.originLoans)
                 (subsetMap a.originReach b.originReach)))))

def eqAbsState (a b : AbsState) : Bool :=
  wdAnd (absLe a b) (absLe b a)

def propagateEdgesAbs (cfg : CfgProg) (st : AbsState) (edges : List OutlivesEdge) : AbsState :=
  let r := wdFoldl (fun m e => addEdgeRaw m e.sub e.sup) st.originReach edges
  closeAbsOrigins cfg { st with originReach := r }

def markPlaceUninit (st : AbsState) (p : Place) : AbsState :=
  let il := match p.projs with
    | [] => removeNat p.localId st.initLocals
    | _ :: _ => st.initLocals
  { st with initLocals := il, uninitSubpaths := insertPlace p st.uninitSubpaths }

def markLocalInit (st : AbsState) (loc : LocalId) : AbsState :=
  { st with
      initLocals := insertNat loc st.initLocals
      uninitSubpaths := removeLocalPlaces loc st.uninitSubpaths }

def markPlaceInit (st : AbsState) (p : Place) : AbsState :=
  match p.projs with
  | [] => markLocalInit st p.localId
  | _ :: _ =>
    match hasDynamicIndex p with
    | true => st
    | false => { st with uninitSubpaths := removePrefixPlaces p st.uninitSubpaths }

def callAllEdges (subs : List OutlivesEdge) (caps : List OpaqueCapture)
    (hrtb : List OutlivesEdge) : List OutlivesEdge :=
  wdAppend subs (wdAppend (wdMap (fun c => OutlivesEdge.mk c.srcOrigin c.opaqueOrigin) caps) hrtb)

def transferCallArgs (st : AbsState) : List Place -> List Bool -> AbsState
  | [], _ => st
  | _, [] => st
  | a :: ra, m :: rm =>
    let st' := match m with | true => markPlaceUninit st a | false => st
    transferCallArgs st' ra rm

def transferStmtAbs (cfg : CfgProg) (st : AbsState) (stmt : CfgStmt) : AbsState :=
  match stmt with
  | .storageLive x =>
    { st with
        initLocals := removeNat x st.initLocals
        uninitSubpaths := removeLocalPlaces x st.uninitSubpaths }
  | .storageDead x =>
    { st with
        initLocals := removeNat x st.initLocals
        uninitSubpaths := insertPlace (mkLocalPlace x) st.uninitSubpaths }
  | .drop x =>
    { st with
        initLocals := removeNat x st.initLocals
        uninitSubpaths := insertPlace (mkLocalPlace x) st.uninitSubpaths }
  | .assign lhs rhs outs =>
    let st2 := match rhs with
      | .constVal _ => st
      | .copy _ => st
      | .move p => markPlaceUninit st p
    propagateEdgesAbs cfg (markPlaceInit st2 lhs) outs
  | .borrow dst lid outs =>
    let ln := loanAt cfg lid
    let (res', act') := match ln.kind with
      | .shared => (removeNat lid st.reserved, insertNat lid st.active)
      | .mutLoan => (removeNat lid st.reserved, insertNat lid st.active)
      | .twoPhase => (insertNat lid st.reserved, removeNat lid st.active)
    let ol' := wdSet st.originLoans ln.origin (insertNat lid (getMapSet st.originLoans ln.origin))
    let dstEdges := wdMap (fun o => OutlivesEdge.mk ln.origin o) (localAt cfg dst).origins
    let st1 := propagateEdgesAbs cfg
      { st with reserved := res', active := act', originLoans := ol' }
      (wdAppend dstEdges outs)
    markLocalInit st1 dst
  | .activateTwoPhase lid =>
    { st with active := insertNat lid st.active }
  | .placeMention _ => st
  | .matchPattern _ binds outs _ =>
    let st1 := propagateEdgesAbs cfg st outs
    wdFoldl (fun a b => markLocalInit a b) st1 binds
  | .call _ args moves retLoc subs caps hrtb =>
    let st2 := transferCallArgs st args moves
    propagateEdgesAbs cfg (markLocalInit st2 retLoc) (callAllEdges subs caps hrtb)
  | .usePlace _ => st

def transferBlockAbs (cfg : CfgProg) (st : AbsState) (blk : CfgBlock) : AbsState :=
  wdFoldl (transferStmtAbs cfg) st blk.stmts

/- Safety checks (`D1`--`D4`) -/
def isEntryParamReborrow (cfg : CfgProg) (lid : LoanId) : Bool :=
  let ln := loanAt cfg lid
  let loc := localAt cfg ln.place.localId
  let startsDeref := match ln.place.projs with
    | .deref :: _ => true
    | [] => false
    | .field _ :: _ => false
    | .index _ :: _ => false
    | .constIndex _ :: _ => false
    | .subslice _ _ :: _ => false
  wdAnd loc.initAtEntry (wdAnd loc.isRef startsDeref)

def isFrameLocalLoan (cfg : CfgProg) (lid : LoanId) : Bool :=
  wdNot (isEntryParamReborrow cfg lid)

def checkOriginGateUniv (cfg : CfgProg) (univ : OriginMap) (reach : OriginMap) :
    List OriginId -> Except CfgFailCode Unit
  | [] => .ok ()
  | u1 :: rs =>
    match isNonLocalOrigin cfg u1 with
    | false => checkOriginGateUniv cfg univ reach rs
    | true =>
      let bad := wdAny (fun u2 =>
        wdAnd (isNonLocalOrigin cfg u2) (wdNot (univOutlives cfg univ u1 u2))) (getMapSet reach u1)
      match bad with
      | true => .error .illegalUnivOutlives
      | false => checkOriginGateUniv cfg univ reach rs

def checkOriginGateLoans (cfg : CfgProg) (univ : OriginMap) (loans : OriginMap) :
    List OriginId -> Except CfgFailCode Unit
  | [] => .ok ()
  | u :: rs =>
    match isNonLocalOrigin cfg u with
    | false => checkOriginGateLoans cfg univ loans rs
    | true =>
      let rec chkL : List LoanId -> Except CfgFailCode Unit
        | [] => .ok ()
        | lid :: ls =>
          match isEntryParamReborrow cfg lid with
          | false => .error .escapedLocalLoan
          | true =>
            let baseOs := (localAt cfg (loanAt cfg lid).place.localId).origins
            match baseOs with
            | [] => .error .danglingReborrow
            | _ :: _ =>
              match wdAll (fun oB => univOutlives cfg univ oB u) baseOs with
              | false => .error .danglingReborrow
              | true => chkL ls
      match chkL (getMapSet loans u) with
      | .error e => .error e
      | .ok () => checkOriginGateLoans cfg univ loans rs

def checkOriginGate (cfg : CfgProg) (univ : OriginMap) (st : AbsState) : Except CfgFailCode Unit :=
  let allOs := wdRange 0 cfg.origins.length
  match checkOriginGateUniv cfg univ st.originReach allOs with
  | .error e => .error e
  | .ok () => checkOriginGateLoans cfg univ st.originLoans allOs

inductive AccessKind where
  | read
  | sharedBorrow
  | write
  | mutBorrow
  | dropOrDead
  deriving Repr

def nonLocalOrigins (cfg : CfgProg) : NatSet :=
  wdFilter (fun o => isNonLocalOrigin cfg o) (wdRange 0 cfg.origins.length)

def liveOrigins (cfg : CfgProg) (liveLocs : NatSet) : NatSet :=
  wdFoldl (fun acc x => unionNat acc (natSetOfList (localAt cfg x).origins))
    (nonLocalOrigins cfg) liveLocs

def liveLoans (cfg : CfgProg) (originLoans : OriginMap) (liveLocs : NatSet) : NatSet :=
  wdFoldl (fun acc o => unionNat acc (getMapSet originLoans o))
    [] (liveOrigins cfg liveLocs)

def isDefInit (st : AbsState) (p : Place) : Bool :=
  wdAnd (memNat p.localId st.initLocals)
        (wdNot (wdAny (fun u => placeOverlaps u p) st.uninitSubpaths))

def loanConflicts (ln : LoanDecl) (isActive : Bool) (ak : AccessKind) (accessPlace : Place) : Bool :=
  match isActive with
  | true =>
    match ln.kind with
    | .shared =>
      match ak with
      | .read => false
      | .sharedBorrow => false
      | .write => placeOverlaps ln.place accessPlace
      | .mutBorrow => placeOverlaps ln.place accessPlace
      | .dropOrDead => placeOverlaps ln.place accessPlace
    | .mutLoan => placeOverlaps ln.place accessPlace
    | .twoPhase => placeOverlaps ln.place accessPlace
  | false =>
    match ak with
    | .read => false
    | .sharedBorrow => false
    | .write => wdOr (placeOverlaps ln.place accessPlace) (isStrictPrefix accessPlace ln.place)
    | .mutBorrow => wdOr (placeOverlaps ln.place accessPlace) (isStrictPrefix accessPlace ln.place)
    | .dropOrDead => wdOr (placeOverlaps ln.place accessPlace) (isStrictPrefix accessPlace ln.place)

def skipMatch (skipLoan : Option LoanId) (lid : LoanId) : Bool :=
  match skipLoan with
  | none => false
  | some s => wdEqNat s lid

def accessErrCode (ak : AccessKind) (isResPfx : Bool) : CfgFailCode :=
  match isResPfx with
  | true => .reservedPrefixWrite
  | false =>
    match ak with
    | .dropOrDead => .dropLoanConflict
    | .read => .loanConflict
    | .sharedBorrow => .loanConflict
    | .write => .loanConflict
    | .mutBorrow => .loanConflict

def checkAccessList (cfg : CfgProg) (st : AbsState) (skipLoan : Option LoanId)
    (ak : AccessKind) (accessPlace : Place) : List LoanId -> Except CfgFailCode Unit
  | [] => .ok ()
  | lid :: ls =>
    match skipMatch skipLoan lid with
    | true => checkAccessList cfg st skipLoan ak accessPlace ls
    | false =>
      let ln := loanAt cfg lid
      let actHit := wdAnd (memNat lid st.active) (loanConflicts ln true ak accessPlace)
      let resHit := wdAnd (memNat lid st.reserved) (loanConflicts ln false ak accessPlace)
      match actHit with
      | true => .error (accessErrCode ak false)
      | false =>
        match resHit with
        | true => .error (accessErrCode ak (isStrictPrefix accessPlace ln.place))
        | false => checkAccessList cfg st skipLoan ak accessPlace ls

def checkAccess (cfg : CfgProg) (st : AbsState) (liveLocs : NatSet)
    (skipLoan : Option LoanId) (ak : AccessKind) (accessPlace : Place) : Except CfgFailCode Unit :=
  checkAccessList cfg st skipLoan ak accessPlace (liveLoans cfg st.originLoans liveLocs)

def checkTwoPhaseReserveList (cfg : CfgProg) (st : AbsState) (accessPlace : Place) :
    List LoanId -> Except CfgFailCode Unit
  | [] => .ok ()
  | lid :: ls =>
    let ln := loanAt cfg lid
    let actHit := match memNat lid st.active with
      | false => false
      | true =>
        match ln.kind with
        | .shared => false
        | .mutLoan => placeOverlaps ln.place accessPlace
        | .twoPhase => placeOverlaps ln.place accessPlace
    let resHit := wdAnd (memNat lid st.reserved)
      (wdOr (placeOverlaps ln.place accessPlace) (isStrictPrefix accessPlace ln.place))
    match wdOr actHit resHit with
    | true => .error .loanConflict
    | false => checkTwoPhaseReserveList cfg st accessPlace ls

def checkTwoPhaseReserve (cfg : CfgProg) (st : AbsState) (liveLocs : NatSet)
    (accessPlace : Place) : Except CfgFailCode Unit :=
  checkTwoPhaseReserveList cfg st accessPlace (liveLoans cfg st.originLoans liveLocs)

def localOrigLoans (cfg : CfgProg) (originLoans : OriginMap) (loc : LocalId) : NatSet :=
  wdFoldl (fun acc o => unionNat acc (getMapSet originLoans o)) [] (localAt cfg loc).origins

def rvalueOrigLoans (cfg : CfgProg) (originLoans : OriginMap) : Rvalue -> NatSet
  | .constVal _ => []
  | .copy p => localOrigLoans cfg originLoans p.localId
  | .move p => localOrigLoans cfg originLoans p.localId

def argsOrigLoans (cfg : CfgProg) (originLoans : OriginMap) (args : List Place) : NatSet :=
  wdFoldl (fun acc a => unionNat acc (localOrigLoans cfg originLoans a.localId)) [] args

def checkAccessWith (cfg : CfgProg) (st : AbsState) (liveLocs : NatSet) (extraLoans : NatSet)
    (skipLoan : Option LoanId) (ak : AccessKind) (accessPlace : Place) : Except CfgFailCode Unit :=
  checkAccessList cfg st skipLoan ak accessPlace
    (unionNat (liveLoans cfg st.originLoans liveLocs) extraLoans)

def checkIndexReads (cfg : CfgProg) (st : AbsState) (liveLocs : NatSet) (extraLoans : NatSet)
    (skipLoan : Option LoanId) (doRead : Bool) : List LocalId -> Except CfgFailCode Unit
  | [] => .ok ()
  | idx :: rs =>
    match isDefInit st (mkLocalPlace idx) with
    | false => .error .uninitIndex
    | true =>
      match doRead with
      | false => checkIndexReads cfg st liveLocs extraLoans skipLoan doRead rs
      | true =>
        match checkAccessWith cfg st liveLocs extraLoans skipLoan .read (mkLocalPlace idx) with
        | .error e => .error e
        | .ok () => checkIndexReads cfg st liveLocs extraLoans skipLoan doRead rs

def checkDerefPrefixes (cfg : CfgProg) (st : AbsState) (liveLocs : NatSet) (extraLoans : NatSet)
    (skipLoan : Option LoanId) (doRead : Bool) : List Place -> Except CfgFailCode Unit
  | [] => .ok ()
  | q :: qs =>
    match isDefInit st q with
    | false => .error .uninitDeref
    | true =>
      match doRead with
      | false => checkDerefPrefixes cfg st liveLocs extraLoans skipLoan doRead qs
      | true =>
        match checkAccessWith cfg st liveLocs extraLoans skipLoan .read q with
        | .error e => .error e
        | .ok () => checkDerefPrefixes cfg st liveLocs extraLoans skipLoan doRead qs

def checkPlaceAux (cfg : CfgProg) (st : AbsState) (liveLocs : NatSet) (extraLoans : NatSet)
    (skipLoan : Option LoanId) (doRead : Bool) (p : Place) : Except CfgFailCode Unit :=
  match checkIndexReads cfg st liveLocs extraLoans skipLoan doRead (indexReads p) with
  | .error e => .error e
  | .ok () => checkDerefPrefixes cfg st liveLocs extraLoans skipLoan doRead (derefPrefixes p)

def checkBindsWrite (cfg : CfgProg) (st : AbsState) (liveLocs : NatSet) (extraLoans : NatSet) :
    List LocalId -> Except CfgFailCode Unit
  | [] => .ok ()
  | b :: bs =>
    match checkAccessWith cfg st liveLocs extraLoans none .write (mkLocalPlace b) with
    | .error e => .error e
    | .ok () => checkBindsWrite cfg st liveLocs extraLoans bs

def checkCallArgs (cfg : CfgProg) (st : AbsState) (baseLive : NatSet) (extraLoans : NatSet) :
    List Place -> List Bool -> Except CfgFailCode AbsState
  | [], _ => .ok st
  | _, [] => .ok st
  | a :: ra, m :: rm =>
    let liveI := unionNat baseLive (argsLocals ra)
    match checkPlaceAux cfg st liveI extraLoans none true a with
    | .error e => .error e
    | .ok () =>
      match isDefInit st a with
      | false => .error .uninitRead
      | true =>
        match m with
        | true =>
          match checkAccessWith cfg st liveI extraLoans none .write a with
          | .error e => .error e
          | .ok () => checkCallArgs cfg (markPlaceUninit st a) baseLive extraLoans ra rm
        | false =>
          match checkAccessWith cfg st liveI extraLoans none .read a with
          | .error e => .error e
          | .ok () => checkCallArgs cfg st baseLive extraLoans ra rm

def checkStmtAbs (cfg : CfgProg) (univ : OriginMap) (st : AbsState)
    (liveAfter : NatSet) (stmt : CfgStmt) : Except CfgFailCode AbsState :=
  match stmt with
  | .storageLive x =>
    match checkAccess cfg st liveAfter none .dropOrDead (mkLocalPlace x) with
    | .error _ => .error .storageLiveLoanConflict
    | .ok () => .ok (transferStmtAbs cfg st stmt)
  | .storageDead x =>
    match checkAccess cfg st liveAfter none .dropOrDead (mkLocalPlace x) with
    | .error e => .error e
    | .ok () => .ok (transferStmtAbs cfg st stmt)
  | .drop x =>
    match checkAccess cfg st liveAfter none .dropOrDead (mkLocalPlace x) with
    | .error e => .error e
    | .ok () => .ok (transferStmtAbs cfg st stmt)
  | .assign lhs rhs outs =>
    let stPost := propagateEdgesAbs cfg st outs
    let escLoans := interNat (rvalueOrigLoans cfg st.originLoans rhs)
                             (liveLoans cfg stPost.originLoans liveAfter)
    let liveLhs := unionNat liveAfter (rhsLocals rhs)
    let liveRhs := match lhs.projs with
      | [] => removeNat lhs.localId liveAfter
      | _ :: _ => liveAfter
    match checkPlaceAux cfg st liveLhs escLoans none true lhs with
    | .error e => .error e
    | .ok () =>
      let rRes : Except CfgFailCode AbsState := match rhs with
        | .constVal _ => .ok st
        | .copy p =>
          match checkPlaceAux cfg st liveRhs escLoans none true p with
          | .error e => .error e
          | .ok () =>
            match isDefInit st p with
            | false => .error .uninitRead
            | true =>
              match checkAccessWith cfg st liveRhs escLoans none .read p with
              | .error e => .error e
              | .ok () => .ok st
        | .move p =>
          match checkPlaceAux cfg st liveRhs escLoans none true p with
          | .error e => .error e
          | .ok () =>
            match isDefInit st p with
            | false => .error .uninitRead
            | true =>
              match checkAccessWith cfg st liveRhs escLoans none .write p with
              | .error e => .error e
              | .ok () => .ok (markPlaceUninit st p)
      match rRes with
      | .error e => .error e
      | .ok st2 =>
        match checkAccessWith cfg st2 liveRhs escLoans none .write lhs with
        | .error e => .error e
        | .ok () =>
          let st3 := propagateEdgesAbs cfg (markPlaceInit st2 lhs) outs
          match checkOriginGate cfg univ st3 with
          | .error e => .error e
          | .ok () => .ok st3
  | .borrow dst lid _ =>
    let ln := loanAt cfg lid
    let liveBorrow := removeNat dst liveAfter
    let liveBefore := liveStmtBefore cfg stmt liveAfter
    match checkPlaceAux cfg st liveBorrow [] none true ln.place with
    | .error e => .error e
    | .ok () =>
      match isDefInit st ln.place with
      | false => .error .uninitRead
      | true =>
        let kindChk : Except CfgFailCode Unit := match ln.kind with
          | .shared => checkAccess cfg st liveBorrow none .sharedBorrow ln.place
          | .mutLoan => checkAccess cfg st liveBorrow none .mutBorrow ln.place
          | .twoPhase =>
            match wdAnd (memNat lid st.active) (memNat lid (liveLoans cfg st.originLoans liveBefore)) with
            | true => .error .twoPhaseBackEdgeActive
            | false => checkTwoPhaseReserve cfg st liveBorrow ln.place
        match kindChk with
        | .error e => .error e
        | .ok () =>
          match checkAccess cfg st liveBorrow none .write (mkLocalPlace dst) with
          | .error e => .error e
          | .ok () =>
            let st' := transferStmtAbs cfg st stmt
            match checkOriginGate cfg univ st' with
            | .error e => .error e
            | .ok () => .ok st'
  | .activateTwoPhase lid =>
    let ln := loanAt cfg lid
    match ln.kind with
    | .shared => .error .twoPhaseKindMismatch
    | .mutLoan => .error .twoPhaseKindMismatch
    | .twoPhase =>
      match memNat lid st.reserved with
      | false => .error .twoPhaseNotReserved
      | true =>
        match wdAnd (memNat lid st.active) (memNat lid (liveLoans cfg st.originLoans liveAfter)) with
        | true => .error .twoPhaseAlreadyActive
        | false =>
          match checkPlaceAux cfg st liveAfter [] (some lid) true ln.place with
          | .error e => .error e
          | .ok () =>
            match checkAccess cfg st liveAfter (some lid) .write ln.place with
            | .error e => .error e
            | .ok () => .ok (transferStmtAbs cfg st stmt)
  | .placeMention p =>
    match checkPlaceAux cfg st liveAfter [] none true p with
    | .error e => .error e
    | .ok () => .ok st
  | .matchPattern p binds outs rd =>
    let livePat := diffNat liveAfter (natSetOfList binds)
    let stPost := propagateEdgesAbs cfg st outs
    let patSrc := match wdOr rd (placeDerefNonEmpty p) with
      | true => localOrigLoans cfg st.originLoans p.localId
      | false => []
    let escLoans := interNat patSrc (liveLoans cfg stPost.originLoans liveAfter)
    match checkPlaceAux cfg st livePat escLoans none true p with
    | .error e => .error e
    | .ok () =>
      let rdChk : Except CfgFailCode Unit := match rd with
        | false => .ok ()
        | true =>
          match isDefInit st p with
          | false => .error .uninitRead
          | true => checkAccessWith cfg st livePat escLoans none .read p
      match rdChk with
      | .error e => .error e
      | .ok () =>
        match checkOriginGate cfg univ stPost with
        | .error e => .error e
        | .ok () =>
          match checkBindsWrite cfg st livePat escLoans binds with
          | .error e => .error e
          | .ok () => .ok (wdFoldl (fun a b => markLocalInit a b) stPost binds)
  | .call _ args moves retLoc subs caps hrtb =>
    let baseLive := removeNat retLoc liveAfter
    let stPost := propagateEdgesAbs cfg st (callAllEdges subs caps hrtb)
    let escLoans := interNat (argsOrigLoans cfg st.originLoans args)
                             (liveLoans cfg stPost.originLoans liveAfter)
    match checkCallArgs cfg st baseLive escLoans args moves with
    | .error e => .error e
    | .ok st2 =>
      match checkAccessWith cfg st2 baseLive escLoans none .write (mkLocalPlace retLoc) with
      | .error e => .error e
      | .ok () =>
        let st3 := propagateEdgesAbs cfg (markLocalInit st2 retLoc) (callAllEdges subs caps hrtb)
        match checkOriginGate cfg univ st3 with
        | .error e => .error e
        | .ok () => .ok st3
  | .usePlace p =>
    match checkPlaceAux cfg st liveAfter [] none true p with
    | .error e => .error e
    | .ok () =>
      match isDefInit st p with
      | false => .error .uninitRead
      | true =>
        match checkAccess cfg st liveAfter none .read p with
        | .error e => .error e
        | .ok () => .ok st

def checkStmtsAbs (cfg : CfgProg) (univ : OriginMap) (endLive : NatSet)
    (st : AbsState) : List CfgStmt -> Except CfgFailCode AbsState
  | [] => .ok st
  | s :: rs =>
    let liveAfter := liveStmtsBefore cfg rs endLive
    match checkStmtAbs cfg univ st liveAfter s with
    | .error e => .error e
    | .ok st' => checkStmtsAbs cfg univ endLive st' rs

def checkTermAbs (cfg : CfgProg) (univ : OriginMap) (liveEntry : List NatSet)
    (st : AbsState) (term : CfgTerm) : Except CfgFailCode AbsState :=
  match term with
  | .goto _ => .ok st
  | .branch c t e =>
    let liveNext := unionNat (getMapSet liveEntry t) (getMapSet liveEntry e)
    match isDefInit st (mkLocalPlace c) with
    | false => .error .uninitRead
    | true =>
      match checkAccess cfg st liveNext none .read (mkLocalPlace c) with
      | .error err => .error err
      | .ok () => .ok st
  | .ret r outs =>
    let st1 := propagateEdgesAbs cfg st outs
    match checkOriginGate cfg univ st1 with
    | .error err => .error err
    | .ok () =>
      match isDefInit st1 (mkLocalPlace r) with
      | false => .error .uninitRead
      | true =>
        match checkAccess cfg st1 [r] none .read (mkLocalPlace r) with
        | .error err => .error err
        | .ok () => .ok st1

/- Full forward fixed-point analysis + single-pass certificate verifier -/
structure CfgAnalysis where
  reachable  : NatSet
  univ       : OriginMap
  liveEntry  : List NatSet
  blockEntry : List AbsState
  deriving Repr

def blockEntryAt (cfg : CfgProg) (ann : CfgAnalysis) (bb : BlockId) : AbsState :=
  wdGetD ann.blockEntry bb (initAbsState cfg)

private def updateSuccs (cfg : CfgProg) (sOut : AbsState) :
    List BlockId -> List (Option AbsState) -> Bool -> Prod (List (Option AbsState)) Bool
  | [], ents, ch => (ents, ch)
  | succ :: rs, ents, ch =>
    match wdGetD ents succ none with
    | none => updateSuccs cfg sOut rs (wdSet ents succ (some sOut)) true
    | some sOld =>
      let sNew := joinAbsState cfg sOld sOut
      match eqAbsState sOld sNew with
      | true => updateSuccs cfg sOut rs ents ch
      | false => updateSuccs cfg sOut rs (wdSet ents succ (some sNew)) true

private def forwardPass (cfg : CfgProg) :
    List BlockId -> List (Option AbsState) -> Bool -> Prod (List (Option AbsState)) Bool
  | [], ents, ch => (ents, ch)
  | bb :: rs, ents, ch =>
    match wdGetD ents bb none with
    | none => forwardPass cfg rs ents ch
    | some sIn =>
      let blk := blockAt cfg bb
      let sOut := transferBlockAbs cfg sIn blk
      let (ents', ch') := updateSuccs cfg sOut (termSuccs blk.term) ents ch
      forwardPass cfg rs ents' ch'

private def forwardFixAux (cfg : CfgProg) (reach : NatSet) :
    Nat -> List (Option AbsState) -> Except CfgFailCode (Prod (List (Option AbsState)) Nat)
  | 0, _ => .error .fuelExhausted
  | f + 1, ents =>
    let (ents', ch) := forwardPass cfg reach ents false
    match ch with
    | false => .ok (ents', f)
    | true => forwardFixAux cfg reach f ents'

def verifyReachClosed (cfg : CfgProg) (reach : NatSet) : Bool :=
  wdAnd (memNat cfg.entry reach)
    (wdAnd (wdAll (fun bb => wdLtNat bb cfg.blocks.length) reach)
      (wdAll (fun bb => wdAll (fun s => memNat s reach) (termSuccs (blockAt cfg bb).term)) reach))

def verifyUnivValid (cfg : CfgProg) (univ : OriginMap) : Bool :=
  let n := cfg.origins.length
  let allOs := wdRange 0 n
  wdAnd (wdEqNat univ.length n)
    (wdAnd (wdAll (fun o => memNat o (getMapSet univ o)) allOs)
      (wdAnd (wdAll (fun e => memNat e.sup (getMapSet univ e.sub)) cfg.universalAssumptions)
        (wdAnd (eqMap univ (closeReachStep univ))
               (eqMap univ (univClosureOf cfg)))))

def verifyLiveValid (cfg : CfgProg) (reach : NatSet) (liveEntry : List NatSet) : Bool :=
  wdAnd (wdEqNat liveEntry.length cfg.blocks.length)
    (wdAll (fun bb =>
      subsetNat (liveBlockBefore cfg liveEntry (blockAt cfg bb)) (getMapSet liveEntry bb)) reach)

def verifyBlock (cfg : CfgProg) (ann : CfgAnalysis) (bb : BlockId) : Except CfgFailCode Unit :=
  let blk := blockAt cfg bb
  let sIn := blockEntryAt cfg ann bb
  match wdAnd (wdEqNat sIn.originLoans.length cfg.origins.length)
              (wdEqNat sIn.originReach.length cfg.origins.length) with
  | false => .error .invalidCfg
  | true =>
    match checkOriginGate cfg ann.univ sIn with
    | .error e => .error e
    | .ok () =>
      let endLive := liveTerm ann.liveEntry blk.term
      match checkStmtsAbs cfg ann.univ endLive sIn blk.stmts with
      | .error e => .error e
      | .ok sEnd =>
        match checkTermAbs cfg ann.univ ann.liveEntry sEnd blk.term with
        | .error e => .error e
        | .ok _ =>
          match wdAll (fun succ => absLe sEnd (blockEntryAt cfg ann succ)) (termSuccs blk.term) with
          | false => .error .invalidCfg
          | true => .ok ()

def verifyBlocks (cfg : CfgProg) (ann : CfgAnalysis) : List BlockId -> Except CfgFailCode Unit
  | [] => .ok ()
  | bb :: rs =>
    match verifyBlock cfg ann bb with
    | .error e => .error e
    | .ok () => verifyBlocks cfg ann rs

def verifyAnalysis (cfg : CfgProg) (ann : CfgAnalysis) : Except CfgFailCode Unit :=
  match wfCfgBool cfg with
  | false => .error .invalidCfg
  | true =>
    match verifyReachClosed cfg ann.reachable with
    | false => .error .invalidCfg
    | true =>
      match verifyUnivValid cfg ann.univ with
      | false => .error .invalidCfg
      | true =>
        match verifyLiveValid cfg ann.reachable ann.liveEntry with
        | false => .error .invalidCfg
        | true =>
          match wdAnd (wdEqNat ann.blockEntry.length cfg.blocks.length)
                      (absLe (initAbsState cfg) (blockEntryAt cfg ann cfg.entry)) with
          | false => .error .invalidCfg
          | true => verifyBlocks cfg ann ann.reachable

def analyzeCfgFuel (fuel : Nat) (cfg : CfgProg) : Except CfgFailCode (Prod CfgAnalysis Nat) :=
  match fuel with
  | 0 => .error .fuelExhausted
  | f0 + 1 =>
    match wfCfgBool cfg with
    | false => .error .invalidCfg
    | true =>
      match computeReachable (f0 + 1) cfg with
      | .error e => .error e
      | .ok (reach, f1) =>
        match computeUnivOutlives f1 cfg with
        | .error e => .error e
        | .ok (univ, f2) =>
          match computeLiveLocals f2 cfg reach with
          | .error e => .error e
          | .ok (liveEntry, f3) =>
            let ents0 := wdSet (wdReplicate cfg.blocks.length none) cfg.entry (some (initAbsState cfg))
            match forwardFixAux cfg reach f3 ents0 with
            | .error e => .error e
            | .ok (entsFin, f4) =>
              let dflt := initAbsState cfg
              let bEnt := wdMap (fun opt => match opt with | some s => s | none => dflt) entsFin
              .ok ({ reachable := reach, univ, liveEntry, blockEntry := bEnt }, f4)

def analyzeCfg (fuel : Nat) (cfg : CfgProg) : Except CfgFailCode CfgAnalysis :=
  match analyzeCfgFuel fuel cfg with
  | .error e => .error e
  | .ok (ann, _) => .ok ann

structure CfgCheckReport where
  ok            : Bool
  fuelExhausted : Bool
  fuelUsed      : Nat
  reason        : Option CfgFailCode
  deriving Repr

def isFuelExhaustedCode : CfgFailCode -> Bool
  | .fuelExhausted => true
  | .invalidCfg => false
  | .uninitRead => false
  | .uninitDeref => false
  | .uninitIndex => false
  | .loanConflict => false
  | .reservedPrefixWrite => false
  | .twoPhaseNotReserved => false
  | .twoPhaseAlreadyActive => false
  | .twoPhaseKindMismatch => false
  | .twoPhaseBackEdgeActive => false
  | .illegalUnivOutlives => false
  | .escapedLocalLoan => false
  | .danglingReborrow => false
  | .storageLiveLoanConflict => false
  | .dropLoanConflict => false

def checkCfgProgDetailed (fuel : Nat) (cfg : CfgProg) : CfgCheckReport :=
  match fuel with
  | 0 => { ok := false, fuelExhausted := true, fuelUsed := 0, reason := some .fuelExhausted }
  | _ + 1 =>
    match analyzeCfgFuel fuel cfg with
    | .error e =>
      { ok := false, fuelExhausted := isFuelExhaustedCode e, fuelUsed := fuel, reason := some e }
    | .ok (ann, rem) =>
      let used := fuel - rem
      match verifyAnalysis cfg ann with
      | .ok () =>
        { ok := true, fuelExhausted := false, fuelUsed := used, reason := none }
      | .error e =>
        { ok := false, fuelExhausted := isFuelExhaustedCode e, fuelUsed := used, reason := some e }

def checkCfgProg (fuel : Nat) (cfg : CfgProg) : Except CfgFailCode Unit :=
  match fuel with
  | 0 => .error .fuelExhausted
  | _ + 1 =>
    match analyzeCfgFuel fuel cfg with
    | .error e => .error e
    | .ok (ann, _) => verifyAnalysis cfg ann

theorem checkCfgProg_zero_err (cfg : CfgProg) :
    checkCfgProg 0 cfg = .error .fuelExhausted := rfl

end MiniRustTy.WallD
