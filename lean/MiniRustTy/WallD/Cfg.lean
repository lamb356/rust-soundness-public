/-
  MiniRustTy.WallD.Cfg
  Wall D canonical CFG IR (`rust_cfg_v1`) AST, zero-axiom utility helpers,
  structural well-formedness checker (`wfCfgBool`), and strict pure-ASCII
  zero-float JSON parser (`parseCfgValNoSha`, `parseCfgVal`, `parseCfgNoSha`,
  `parseCfg`).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, strictly [] axioms).
-/
import MiniRustTy.Checker.Json
import MiniRustTy.Checker.Sha256

namespace MiniRustTy.WallD

open MiniRustTy.Checker
open MiniRustTy.Checker.Json

abbrev LocalId  := Nat
abbrev OriginId := Nat
abbrev LoanId   := Nat
abbrev BlockId  := Nat

/- Zero-axiom Bool/Nat/List primitives -/
def wdAnd (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => false

def wdOr (a b : Bool) : Bool :=
  match a with
  | true => true
  | false => b

def wdNot (a : Bool) : Bool :=
  match a with
  | true => false
  | false => true

def wdEqNat (a b : Nat) : Bool := Nat.beq a b
def wdLeNat (a b : Nat) : Bool := Nat.ble a b
def wdLtNat (a b : Nat) : Bool := Nat.blt a b

def wdGetOpt {a : Type} : List a -> Nat -> Option a
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => wdGetOpt xs n

def wdGetD {a : Type} (xs : List a) (i : Nat) (d : a) : a :=
  match wdGetOpt xs i with
  | some x => x
  | none => d

def wdSet {a : Type} : List a -> Nat -> a -> List a
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: wdSet xs n v

def wdReplicate {a : Type} (n : Nat) (v : a) : List a :=
  match n with
  | 0 => []
  | k + 1 => v :: wdReplicate k v

def wdRange (start : Nat) : Nat -> List Nat
  | 0 => []
  | k + 1 => start :: wdRange (start + 1) k

def wdAll {a : Type} (p : a -> Bool) : List a -> Bool
  | [] => true
  | x :: xs => wdAnd (p x) (wdAll p xs)

def wdAny {a : Type} (p : a -> Bool) : List a -> Bool
  | [] => false
  | x :: xs => wdOr (p x) (wdAny p xs)

def wdMap {a b : Type} (f : a -> b) : List a -> List b
  | [] => []
  | x :: xs => f x :: wdMap f xs

def wdFilter {a : Type} (p : a -> Bool) : List a -> List a
  | [] => []
  | x :: xs =>
    match p x with
    | true => x :: wdFilter p xs
    | false => wdFilter p xs

def wdFoldl {s a : Type} (f : s -> a -> s) : s -> List a -> s
  | acc, [] => acc
  | acc, x :: xs => wdFoldl f (f acc x) xs

def wdAppend {a : Type} : List a -> List a -> List a
  | [], ys => ys
  | x :: xs, ys => x :: wdAppend xs ys

def wdRevAux {a : Type} : List a -> List a -> List a
  | [], acc => acc
  | x :: xs, acc => wdRevAux xs (x :: acc)

def wdRev {a : Type} (xs : List a) : List a := wdRevAux xs []

/- Wall D CFG AST (`rust_cfg_v1`) -/
inductive OriginKind where
  | fnLocal
  | universal
  | static
  | placeholder
  deriving Repr

structure OriginDecl where
  id   : OriginId
  name : String
  kind : OriginKind
  deriving Repr

structure OutlivesEdge where
  sub : OriginId
  sup : OriginId
  deriving Repr

inductive LoanKind where
  | shared
  | mutLoan
  | twoPhase
  deriving Repr

inductive ProjElem where
  | field (idx : Nat)
  | deref
  | index (indexLocal : LocalId)
  | constIndex (offset : Nat)
  | subslice (fromIdx : Nat) (toIdx : Nat)
  deriving Repr

structure Place where
  localId : LocalId
  projs   : List ProjElem
  deriving Repr

def mkLocalPlace (loc : LocalId) : Place := { localId := loc, projs := [] }

structure LocalDecl where
  id          : LocalId
  name        : String
  isCopy      : Bool
  origins     : List OriginId
  isRef       : Bool
  isMutRef    : Bool
  isOpaque    : Bool
  hasHrtb     : Bool
  initAtEntry : Bool
  deriving Repr

structure LoanDecl where
  id     : LoanId
  origin : OriginId
  place  : Place
  kind   : LoanKind
  deriving Repr

inductive Rvalue where
  | constVal (val : Nat)
  | copy (place : Place)
  | move (place : Place)
  deriving Repr

structure OpaqueCapture where
  srcOrigin    : OriginId
  opaqueOrigin : OriginId
  deriving Repr

inductive CalleeKind where
  | fnDef
  | fnPtr
  | hrtbFnPtr
  | closure
  | opaque
  deriving Repr

inductive CfgStmt where
  | storageLive (localId : LocalId)
  | storageDead (localId : LocalId)
  | drop (localId : LocalId)
  | assign (lhs : Place) (rhs : Rvalue) (outlives : List OutlivesEdge)
  | borrow (dst : LocalId) (loan : LoanId) (outlives : List OutlivesEdge)
  | activateTwoPhase (loan : LoanId)
  | placeMention (place : Place)
  | matchPattern (place : Place) (bindLocals : List LocalId)
      (patOutlives : List OutlivesEdge) (readsDiscriminant : Bool)
  | call (calleeKind : CalleeKind) (args : List Place) (argMoves : List Bool)
      (retLocal : LocalId) (subsetEdges : List OutlivesEdge)
      (opaqueCaptures : List OpaqueCapture) (hrtbCheck : List OutlivesEdge)
  | usePlace (place : Place)
  deriving Repr

inductive CfgTerm where
  | goto (target : BlockId)
  | branch (cond : LocalId) (thenBb : BlockId) (elseBb : BlockId)
  | ret (retLocal : LocalId) (retOutlives : List OutlivesEdge)
  deriving Repr

structure CfgBlock where
  id    : BlockId
  stmts : List CfgStmt
  term  : CfgTerm
  deriving Repr

structure CfgProg where
  name                 : String
  locals               : List LocalDecl
  origins              : List OriginDecl
  universalAssumptions : List OutlivesEdge
  loans                : List LoanDecl
  entry                : BlockId
  blocks               : List CfgBlock
  deriving Repr

structure ParsedCfg where
  name    : String
  cfg     : CfgProg
  progSha : String
  deriving Repr

inductive CfgFailCode where
  | fuelExhausted
  | invalidCfg
  | uninitRead
  | uninitDeref
  | uninitIndex
  | loanConflict
  | reservedPrefixWrite
  | twoPhaseNotReserved
  | twoPhaseAlreadyActive
  | twoPhaseKindMismatch
  | twoPhaseBackEdgeActive
  | illegalUnivOutlives
  | escapedLocalLoan
  | danglingReborrow
  | storageLiveLoanConflict
  | dropLoanConflict
  deriving Repr

def defaultLocalDecl : LocalDecl :=
  { id := 0, name := "", isCopy := false, origins := [],
    isRef := false, isMutRef := false, isOpaque := false,
    hasHrtb := false, initAtEntry := false }

def defaultOriginDecl : OriginDecl :=
  { id := 0, name := "", kind := .fnLocal }

def defaultLoanDecl : LoanDecl :=
  { id := 0, origin := 0, place := mkLocalPlace 0, kind := .shared }

def defaultCfgBlock : CfgBlock :=
  { id := 0, stmts := [], term := .goto 0 }

def localAt (cfg : CfgProg) (i : LocalId) : LocalDecl :=
  wdGetD cfg.locals i defaultLocalDecl

def originAt (cfg : CfgProg) (i : OriginId) : OriginDecl :=
  wdGetD cfg.origins i defaultOriginDecl

def loanAt (cfg : CfgProg) (i : LoanId) : LoanDecl :=
  wdGetD cfg.loans i defaultLoanDecl

def blockAt (cfg : CfgProg) (i : BlockId) : CfgBlock :=
  wdGetD cfg.blocks i defaultCfgBlock

/- Structural CFG well-formedness check (`wfCfgBool`, strictly `[]` axioms) -/
def wfProjElem (nLoc : Nat) : ProjElem -> Bool
  | .field _ => true
  | .deref => true
  | .index idxLoc => wdLtNat idxLoc nLoc
  | .constIndex _ => true
  | .subslice lo hi => wdLeNat lo hi

def wfPlace (nLoc : Nat) (p : Place) : Bool :=
  wdAnd (wdLtNat p.localId nLoc) (wdAll (wfProjElem nLoc) p.projs)

def wfEdge (nOrg : Nat) (e : OutlivesEdge) : Bool :=
  wdAnd (wdLtNat e.sub nOrg) (wdLtNat e.sup nOrg)

def wfCapture (nOrg : Nat) (c : OpaqueCapture) : Bool :=
  wdAnd (wdLtNat c.srcOrigin nOrg) (wdLtNat c.opaqueOrigin nOrg)

def wfRvalue (nLoc : Nat) : Rvalue -> Bool
  | .constVal _ => true
  | .copy p => wfPlace nLoc p
  | .move p => wfPlace nLoc p

def wfStmt (nLoc nOrg nLoans : Nat) : CfgStmt -> Bool
  | .storageLive x => wdLtNat x nLoc
  | .storageDead x => wdLtNat x nLoc
  | .drop x => wdLtNat x nLoc
  | .assign lhs rhs outs =>
    wdAnd (wfPlace nLoc lhs) (wdAnd (wfRvalue nLoc rhs) (wdAll (wfEdge nOrg) outs))
  | .borrow dst lid outs =>
    wdAnd (wdLtNat dst nLoc) (wdAnd (wdLtNat lid nLoans) (wdAll (wfEdge nOrg) outs))
  | .activateTwoPhase lid => wdLtNat lid nLoans
  | .placeMention p => wfPlace nLoc p
  | .matchPattern p binds outs _ =>
    wdAnd (wfPlace nLoc p)
      (wdAnd (wdAll (fun b => wdLtNat b nLoc) binds) (wdAll (wfEdge nOrg) outs))
  | .call _ args moves retLoc subs caps hrtb =>
    wdAnd (wdEqNat args.length moves.length)
      (wdAnd (wdAll (wfPlace nLoc) args)
        (wdAnd (wdLtNat retLoc nLoc)
          (wdAnd (wdAll (wfEdge nOrg) subs)
            (wdAnd (wdAll (wfCapture nOrg) caps) (wdAll (wfEdge nOrg) hrtb)))))
  | .usePlace p => wfPlace nLoc p

def wfTerm (nLoc nOrg nBlk : Nat) : CfgTerm -> Bool
  | .goto t => wdLtNat t nBlk
  | .branch c t e => wdAnd (wdLtNat c nLoc) (wdAnd (wdLtNat t nBlk) (wdLtNat e nBlk))
  | .ret r outs => wdAnd (wdLtNat r nLoc) (wdAll (wfEdge nOrg) outs)

def wfIndexed {a : Type} (idOf : a -> Nat) (okOf : a -> Bool) (idx : Nat) : List a -> Bool
  | [] => true
  | x :: xs =>
    wdAnd (wdAnd (wdEqNat (idOf x) idx) (okOf x)) (wfIndexed idOf okOf (idx + 1) xs)

def wfCfgBool (cfg : CfgProg) : Bool :=
  let nLoc := cfg.locals.length
  let nOrg := cfg.origins.length
  let nLoans := cfg.loans.length
  let nBlk := cfg.blocks.length
  wdAnd (wdLtNat 0 nBlk)
    (wdAnd (wdLtNat cfg.entry nBlk)
      (wdAnd (wfIndexed (fun o => o.id) (fun _ => true) 0 cfg.origins)
        (wdAnd (wfIndexed (fun l => l.id) (fun l => wdAll (fun o => wdLtNat o nOrg) l.origins) 0 cfg.locals)
          (wdAnd (wdAll (wfEdge nOrg) cfg.universalAssumptions)
            (wdAnd (wfIndexed (fun ln => ln.id)
                      (fun ln => wdAnd (wdLtNat ln.origin nOrg) (wfPlace nLoc ln.place)) 0 cfg.loans)
              (wfIndexed (fun b => b.id)
                (fun b => wdAnd (wdAll (wfStmt nLoc nOrg nLoans) b.stmts)
                                (wfTerm nLoc nOrg nBlk b.term)) 0 cfg.blocks))))))

/- Zero-axiom strict `rust_cfg_v1` JSON parser helpers -/
private abbrev JObj := List (Prod String JsonVal)

private def bAt (bs : Array UInt8) (i : Nat) : Nat := (bs.getD i 0).toNat

private def foldBytes {a : Type} (bs : Array UInt8) (f : a -> Nat -> a) (init : a) : a :=
  let rec go (acc : a) (i : Nat) : Nat -> a
    | 0 => acc
    | r + 1 => go (f acc (bAt bs i)) (i + 1) r
  go init 0 bs.size

private def pushStr (s : String) (acc : List Char) : List Char :=
  foldBytes s.toUTF8.data (fun a b => Char.ofNat b :: a) acc

private def cat (xs : List String) : String :=
  String.ofList (wdRev (wdFoldl (fun a s => pushStr s a) [] xs))

private def strIsEmpty (s : String) : Bool := Nat.beq s.toUTF8.data.size 0

private def assocJ (k : String) : JObj -> Option JsonVal
  | [] => none
  | (k', v) :: rs => if k == k' then some v else assocJ k rs

private def memStr (k : String) : List String -> Bool
  | [] => false
  | x :: xs => if k == x then true else memStr k xs

private def errC {a : Type} (xs : List String) : Except String a := .error (cat xs)

private def mapMC {a b : Type} (f : a -> Except String b) (xs : List a) : Except String (List b) :=
  let rec go (acc : List b) : List a -> Except String (List b)
    | [] => .ok (wdRev acc)
    | x :: rs =>
      match f x with
      | .error e => .error e
      | .ok y => go (y :: acc) rs
  go [] xs

private def mapIdxMC {a b : Type} (f : Nat -> a -> Except String b) (xs : List a) : Except String (List b) :=
  let rec go (idx : Nat) (acc : List b) : List a -> Except String (List b)
    | [] => .ok (wdRev acc)
    | x :: rs =>
      match f idx x with
      | .error e => .error e
      | .ok y => go (idx + 1) (y :: acc) rs
  go 0 [] xs

private def asObjC (c : String) : JsonVal -> Except String JObj
  | .obj kvs => .ok kvs
  | .null | .bool _ | .int _ | .str _ | .arr _ => errC [c, ": expected object"]

private def asArrC (c : String) : JsonVal -> Except String (List JsonVal)
  | .arr xs => .ok xs
  | .null | .bool _ | .int _ | .str _ | .obj _ => errC [c, ": expected array"]

private def asStrC (c : String) : JsonVal -> Except String String
  | .str s => .ok s
  | .null | .bool _ | .int _ | .arr _ | .obj _ => errC [c, ": expected string"]

private def asBoolC (c : String) : JsonVal -> Except String Bool
  | .bool b => .ok b
  | .null | .int _ | .str _ | .arr _ | .obj _ => errC [c, ": expected bool"]

private def asNatC (c : String) : JsonVal -> Except String Nat
  | .int (.ofNat k) => .ok k
  | .int (.negSucc _) | .null | .bool _ | .str _ | .arr _ | .obj _ =>
    errC [c, ": expected non-negative integer"]

private def chkExactKeys (c : String) (req : List String) (o : JObj) : Except String Unit :=
  let rec chkNoExtra : JObj -> Except String Unit
    | [] => .ok ()
    | (k, _) :: rs =>
      if memStr k req then chkNoExtra rs else errC [c, ": unknown key '", k, "'"]
  let rec chkAllPresent : List String -> Except String Unit
    | [] => .ok ()
    | k :: ks =>
      match assocJ k o with
      | some _ => chkAllPresent ks
      | none => errC [c, ": missing required key '", k, "'"]
  match chkNoExtra o with
  | .error e => .error e
  | .ok () => chkAllPresent req

private def reqValC (c : String) (o : JObj) (k : String) : Except String JsonVal :=
  match assocJ k o with
  | some v => .ok v
  | none => errC [c, ": missing '", k, "'"]

private def reqStrC (c : String) (o : JObj) (k : String) : Except String String :=
  reqValC c o k >>= asStrC c

private def reqBoolC (c : String) (o : JObj) (k : String) : Except String Bool :=
  reqValC c o k >>= asBoolC c

private def reqNatC (c : String) (o : JObj) (k : String) : Except String Nat :=
  reqValC c o k >>= asNatC c

private def reqArrC (c : String) (o : JObj) (k : String) : Except String (List JsonVal) :=
  reqValC c o k >>= asArrC c

private def reqBoundedNat (c what : String) (o : JObj) (k : String) (lim : Nat) : Except String Nat := do
  let v <- reqNatC c o k
  if wdLtNat v lim then .ok v else errC [c, ": ", what, " out of range (", toString v, ")"]

private def parseOriginKind (c : String) (s : String) : Except String OriginKind :=
  if s == "local" then .ok .fnLocal
  else if s == "universal" then .ok .universal
  else if s == "static" then .ok .static
  else if s == "placeholder" then .ok .placeholder
  else errC [c, ": unknown origin kind '", s, "'"]

private def parseLoanKind (c : String) (s : String) : Except String LoanKind :=
  if s == "shared" then .ok .shared
  else if s == "mut" then .ok .mutLoan
  else if s == "two_phase" then .ok .twoPhase
  else errC [c, ": unknown loan kind '", s, "'"]

private def parseCalleeKind (c : String) (s : String) : Except String CalleeKind :=
  if s == "fn_def" then .ok .fnDef
  else if s == "fn_ptr" then .ok .fnPtr
  else if s == "hrtb_fn_ptr" then .ok .hrtbFnPtr
  else if s == "closure" then .ok .closure
  else if s == "opaque" then .ok .opaque
  else errC [c, ": unknown callee_kind '", s, "'"]

private def parseEdgeC (c : String) (nOrg : Nat) (jv : JsonVal) : Except String OutlivesEdge := do
  let o <- asObjC c jv
  chkExactKeys c ["sub", "sup"] o
  let sub <- reqBoundedNat c "sub origin" o "sub" nOrg
  let sup <- reqBoundedNat c "sup origin" o "sup" nOrg
  .ok { sub, sup }

private def parseCaptureC (c : String) (nOrg : Nat) (jv : JsonVal) : Except String OpaqueCapture := do
  let o <- asObjC c jv
  chkExactKeys c ["src_origin", "opaque_origin"] o
  let srcOrigin <- reqBoundedNat c "src_origin" o "src_origin" nOrg
  let opaqueOrigin <- reqBoundedNat c "opaque_origin" o "opaque_origin" nOrg
  .ok { srcOrigin, opaqueOrigin }

private def parseProjElemC (c : String) (nLoc : Nat) (jv : JsonVal) : Except String ProjElem := do
  let o <- asObjC c jv
  let k <- reqStrC c o "kind"
  if k == "field" then
    chkExactKeys c ["kind", "idx"] o
    .ok (.field (<- reqNatC c o "idx"))
  else if k == "deref" then
    chkExactKeys c ["kind"] o
    .ok .deref
  else if k == "index" then
    chkExactKeys c ["kind", "index_local"] o
    .ok (.index (<- reqBoundedNat c "index_local" o "index_local" nLoc))
  else if k == "const_index" then
    chkExactKeys c ["kind", "offset"] o
    .ok (.constIndex (<- reqNatC c o "offset"))
  else if k == "subslice" then
    chkExactKeys c ["kind", "from", "to"] o
    let lo <- reqNatC c o "from"
    let hi <- reqNatC c o "to"
    if wdLeNat lo hi then .ok (.subslice lo hi)
    else errC [c, ": subslice requires from <= to"]
  else errC [c, ": unknown proj kind '", k, "'"]

private def parsePlaceC (c : String) (nLoc : Nat) (jv : JsonVal) : Except String Place := do
  let o <- asObjC c jv
  chkExactKeys c ["local", "projs"] o
  let localId <- reqBoundedNat c "local" o "local" nLoc
  let projs <- reqArrC c o "projs" >>= mapMC (parseProjElemC c nLoc)
  .ok { localId, projs }

private def parseRvalueC (c : String) (nLoc : Nat) (jv : JsonVal) : Except String Rvalue := do
  let o <- asObjC c jv
  let k <- reqStrC c o "kind"
  if k == "const_val" then
    chkExactKeys c ["kind", "val"] o
    .ok (.constVal (<- reqNatC c o "val"))
  else if k == "copy" then
    chkExactKeys c ["kind", "place"] o
    .ok (.copy (<- reqValC c o "place" >>= parsePlaceC c nLoc))
  else if k == "move" then
    chkExactKeys c ["kind", "place"] o
    .ok (.move (<- reqValC c o "place" >>= parsePlaceC c nLoc))
  else errC [c, ": unknown rvalue kind '", k, "'"]

private def parseStmtC (c : String) (nLoc nOrg nLoans : Nat) (jv : JsonVal) : Except String CfgStmt := do
  let o <- asObjC c jv
  let k <- reqStrC c o "kind"
  if k == "storage_live" then
    chkExactKeys c ["kind", "local"] o
    .ok (.storageLive (<- reqBoundedNat c "local" o "local" nLoc))
  else if k == "storage_dead" then
    chkExactKeys c ["kind", "local"] o
    .ok (.storageDead (<- reqBoundedNat c "local" o "local" nLoc))
  else if k == "drop" then
    chkExactKeys c ["kind", "local"] o
    .ok (.drop (<- reqBoundedNat c "local" o "local" nLoc))
  else if k == "assign" then
    chkExactKeys c ["kind", "lhs", "rhs", "outlives"] o
    let lhs <- reqValC c o "lhs" >>= parsePlaceC c nLoc
    let rhs <- reqValC c o "rhs" >>= parseRvalueC c nLoc
    let outs <- reqArrC c o "outlives" >>= mapMC (parseEdgeC c nOrg)
    .ok (.assign lhs rhs outs)
  else if k == "borrow" then
    chkExactKeys c ["kind", "dst", "loan", "outlives"] o
    let dst <- reqBoundedNat c "dst" o "dst" nLoc
    let loan <- reqBoundedNat c "loan" o "loan" nLoans
    let outs <- reqArrC c o "outlives" >>= mapMC (parseEdgeC c nOrg)
    .ok (.borrow dst loan outs)
  else if k == "activate_two_phase" then
    chkExactKeys c ["kind", "loan"] o
    .ok (.activateTwoPhase (<- reqBoundedNat c "loan" o "loan" nLoans))
  else if k == "place_mention" then
    chkExactKeys c ["kind", "place"] o
    .ok (.placeMention (<- reqValC c o "place" >>= parsePlaceC c nLoc))
  else if k == "match_pattern" then
    chkExactKeys c ["kind", "place", "bind_locals", "pat_outlives", "reads_discriminant"] o
    let p <- reqValC c o "place" >>= parsePlaceC c nLoc
    let binds <- reqArrC c o "bind_locals" >>= mapMC fun v => do
      let b <- asNatC c v
      if wdLtNat b nLoc then .ok b else errC [c, ": bind_local out of range"]
    let outs <- reqArrC c o "pat_outlives" >>= mapMC (parseEdgeC c nOrg)
    let rd <- reqBoolC c o "reads_discriminant"
    .ok (.matchPattern p binds outs rd)
  else if k == "call" then
    chkExactKeys c ["kind", "callee_kind", "args", "arg_moves", "ret_local",
                    "subset_edges", "opaque_captures", "hrtb_check"] o
    let ck <- reqStrC c o "callee_kind" >>= parseCalleeKind c
    let args <- reqArrC c o "args" >>= mapMC (parsePlaceC c nLoc)
    let moves <- reqArrC c o "arg_moves" >>= mapMC (asBoolC c)
    if wdNot (wdEqNat args.length moves.length) then
      errC [c, ": call args/arg_moves length mismatch"]
    else
      let retLoc <- reqBoundedNat c "ret_local" o "ret_local" nLoc
      let subs <- reqArrC c o "subset_edges" >>= mapMC (parseEdgeC c nOrg)
      let caps <- reqArrC c o "opaque_captures" >>= mapMC (parseCaptureC c nOrg)
      let hrtb <- reqArrC c o "hrtb_check" >>= mapMC (parseEdgeC c nOrg)
      .ok (.call ck args moves retLoc subs caps hrtb)
  else if k == "use_place" then
    chkExactKeys c ["kind", "place"] o
    .ok (.usePlace (<- reqValC c o "place" >>= parsePlaceC c nLoc))
  else errC [c, ": unknown stmt kind '", k, "'"]

private def parseTermC (c : String) (nLoc nOrg nBlk : Nat) (jv : JsonVal) : Except String CfgTerm := do
  let o <- asObjC c jv
  let k <- reqStrC c o "kind"
  if k == "goto" then
    chkExactKeys c ["kind", "target"] o
    .ok (.goto (<- reqBoundedNat c "target" o "target" nBlk))
  else if k == "branch" then
    chkExactKeys c ["kind", "cond", "then_bb", "else_bb"] o
    let cond <- reqBoundedNat c "cond" o "cond" nLoc
    let t <- reqBoundedNat c "then_bb" o "then_bb" nBlk
    let e <- reqBoundedNat c "else_bb" o "else_bb" nBlk
    .ok (.branch cond t e)
  else if k == "return" then
    chkExactKeys c ["kind", "ret_local", "ret_outlives"] o
    let r <- reqBoundedNat c "ret_local" o "ret_local" nLoc
    let outs <- reqArrC c o "ret_outlives" >>= mapMC (parseEdgeC c nOrg)
    .ok (.ret r outs)
  else errC [c, ": unknown term kind '", k, "'"]

private def parseOriginDeclC (idx : Nat) (jv : JsonVal) : Except String OriginDecl := do
  let c := "$.origins"
  let o <- asObjC c jv
  chkExactKeys c ["id", "name", "kind"] o
  let id <- reqNatC c o "id"
  if wdNot (wdEqNat id idx) then errC [c, ": non-contiguous origin id"]
  else
    let name <- reqStrC c o "name"
    if strIsEmpty name then errC [c, ": origin name must be non-empty"]
    else
      let kind <- reqStrC c o "kind" >>= parseOriginKind c
      .ok { id, name, kind }

private def parseLocalDeclC (nOrg idx : Nat) (jv : JsonVal) : Except String LocalDecl := do
  let c := "$.locals"
  let o <- asObjC c jv
  chkExactKeys c ["id", "name", "is_copy", "origins", "is_ref", "is_mut_ref",
                  "is_opaque", "has_hrtb", "init_at_entry"] o
  let id <- reqNatC c o "id"
  if wdNot (wdEqNat id idx) then errC [c, ": non-contiguous local id"]
  else
    let name <- reqStrC c o "name"
    if strIsEmpty name then errC [c, ": local name must be non-empty"]
    else
      let isCopy <- reqBoolC c o "is_copy"
      let origins <- reqArrC c o "origins" >>= mapMC fun v => do
        let oid <- asNatC c v
        if wdLtNat oid nOrg then .ok oid else errC [c, ": origin id out of range"]
      let isRef <- reqBoolC c o "is_ref"
      let isMutRef <- reqBoolC c o "is_mut_ref"
      let isOpaque <- reqBoolC c o "is_opaque"
      let hasHrtb <- reqBoolC c o "has_hrtb"
      let initAtEntry <- reqBoolC c o "init_at_entry"
      .ok { id, name, isCopy, origins, isRef, isMutRef, isOpaque, hasHrtb, initAtEntry }

private def parseLoanDeclC (nLoc nOrg idx : Nat) (jv : JsonVal) : Except String LoanDecl := do
  let c := "$.loans"
  let o <- asObjC c jv
  chkExactKeys c ["id", "origin", "place", "kind"] o
  let id <- reqNatC c o "id"
  if wdNot (wdEqNat id idx) then errC [c, ": non-contiguous loan id"]
  else
    let origin <- reqBoundedNat c "origin" o "origin" nOrg
    let place <- reqValC c o "place" >>= parsePlaceC c nLoc
    let kind <- reqStrC c o "kind" >>= parseLoanKind c
    .ok { id, origin, place, kind }

private def parseBlockC (nLoc nOrg nLoans nBlk idx : Nat) (jv : JsonVal) : Except String CfgBlock := do
  let c := "$.blocks"
  let o <- asObjC c jv
  chkExactKeys c ["id", "stmts", "term"] o
  let id <- reqNatC c o "id"
  if wdNot (wdEqNat id idx) then errC [c, ": non-contiguous block id"]
  else
    let stmts <- reqArrC c o "stmts" >>= mapMC (parseStmtC "$.blocks.stmts" nLoc nOrg nLoans)
    let term <- reqValC c o "term" >>= parseTermC "$.blocks.term" nLoc nOrg nBlk
    .ok { id, stmts, term }

def parseCfgValNoSha (jv : JsonVal) : Except String ParsedCfg := do
  let o <- asObjC "$" jv
  chkExactKeys "$" ["schema", "name", "locals", "origins", "universal_assumptions",
                    "loans", "entry", "blocks"] o
  let schema <- reqStrC "$" o "schema"
  if schema != "rust_cfg_v1" then
    errC ["$.schema: expected 'rust_cfg_v1', got '", schema, "'"]
  else
    let name <- reqStrC "$" o "name"
    if strIsEmpty name then errC ["$.name: must be non-empty ASCII string"]
    else
      let origins <- reqArrC "$" o "origins" >>= mapIdxMC parseOriginDeclC
      let nOrg := origins.length
      let locals <- reqArrC "$" o "locals" >>= mapIdxMC (parseLocalDeclC nOrg)
      let nLoc := locals.length
      let univs <- reqArrC "$" o "universal_assumptions" >>= mapMC (parseEdgeC "$.universal_assumptions" nOrg)
      let loans <- reqArrC "$" o "loans" >>= mapIdxMC (parseLoanDeclC nLoc nOrg)
      let nLoans := loans.length
      let rawBlocks <- reqArrC "$" o "blocks"
      let nBlk := rawBlocks.length
      if wdEqNat nBlk 0 then errC ["$.blocks: must be non-empty"]
      else
        let entry <- reqBoundedNat "$" "entry block" o "entry" nBlk
        let blocks <- mapIdxMC (parseBlockC nLoc nOrg nLoans nBlk) rawBlocks
        let cfg : CfgProg :=
          { name, locals, origins, universalAssumptions := univs, loans, entry, blocks }
        .ok { name, cfg, progSha := "" }

def parseCfgNoSha (s : String) : Except String ParsedCfg :=
  parseStrict s >>= parseCfgValNoSha

def parseCfgVal (jv : JsonVal) : Except String ParsedCfg :=
  match parseCfgValNoSha jv with
  | .error e => .error e
  | .ok pc => .ok { pc with progSha := Sha256.sha256Str (toCanon jv) }

def parseCfg (s : String) : Except String ParsedCfg :=
  parseStrict s >>= parseCfgVal

end MiniRustTy.WallD
