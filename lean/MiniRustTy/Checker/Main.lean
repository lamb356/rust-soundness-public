/-
  MiniRustTy.Checker.Main
  CLI entrypoint for `lake exe minirustty-check`.
  Modes:
    minirustty-check [--fuel N] <prog.json>     -- single-file minirustty_check_v1
    minirustty-check --batch [--fuel N] <zoo>   -- batch JSON (entries/probes/array)
    minirustty-check --jsonl [--fuel N] [file]  -- streaming JSONL (stdin or file)
    minirustty-check [--fuel N]                 -- default JSONL stdin
  Exit codes (single-file): 0 accept, 1 reject, 2 input_error, 3 fuel_exhausted.
  Pure ASCII, LF-only, deterministic canonical sorted-key JSON output.
-/
import MiniRustTy.WallB.Checker
import MiniRustTy.WallC.Checker
import MiniRustTy.WallD.Cfg
import MiniRustTy.WallD.Polonius
import MiniRustTy.Checker.Json
import MiniRustTy.Checker.Sha256

namespace MiniRustTy.Checker.Main

open MiniRustTy
open MiniRustTy.Checker
open MiniRustTy.Checker.Json
open MiniRustTy.WallD

def defaultFuel : Nat := 50000
def schemaVersion : String := "1.0.0"

inductive Verdict where
  | accept
  | reject
  | inputError
  | fuelExhausted

def Verdict.asStr : Verdict -> String
  | .accept => "accept"
  | .reject => "reject"
  | .inputError => "input_error"
  | .fuelExhausted => "fuel_exhausted"

def Verdict.exitCode : Verdict -> UInt32
  | .accept => 0
  | .reject => 1
  | .inputError => 2
  | .fuelExhausted => 3

structure ObReport where
  id     : String
  status : String
  detail : String

structure CheckOut where
  verdict  : Verdict
  fuelUsed : Nat
  reason   : String
  obs      : List ObReport

private def bAt (bs : Array UInt8) (i : Nat) : Nat := (bs.getD i 0).toNat
private def isWs (b : Nat) : Bool := b == 32 || b == 9 || b == 10 || b == 13

private def isBlank (s : String) : Bool :=
  let bs := s.toUTF8.data
  let rec go (i : Nat) : Nat -> Bool
    | 0 => true
    | r + 1 => if isWs (bAt bs i) then go (i + 1) r else false
  go 0 bs.size

private def sanitize (s : String) (maxLen : Nat := 512) : String :=
  let bs := s.toUTF8.data
  let lim := if bs.size < maxLen then bs.size else maxLen
  let rec go (i : Nat) (acc : List Char) : Nat -> String
    | 0 => String.ofList acc.reverse
    | r + 1 =>
      let b := bAt bs i
      let ch := if 32 <= b && b < 127 then Char.ofNat b else ' '
      go (i + 1) (ch :: acc) r
  go 0 [] lim

private def parseNatStrict (s : String) : Option Nat :=
  let bs := s.toUTF8.data
  if bs.size == 0 then none
  else
    let rec go (i acc : Nat) : Nat -> Option Nat
      | 0 => some acc
      | r + 1 =>
        let b := bAt bs i
        if 48 <= b && b <= 57 then go (i + 1) (acc * 10 + (b - 48)) r else none
    go 0 0 bs.size

private def dropPrefix? (s pfx : String) : Option String :=
  let bs := s.toUTF8.data
  let ps := pfx.toUTF8.data
  if bs.size < ps.size then none
  else
    let rec eq (i : Nat) : Nat -> Bool
      | 0 => true
      | r + 1 => if bAt bs i == bAt ps i then eq (i + 1) r else false
    if !eq 0 ps.size then none
    else
      let rec tail (i : Nat) (acc : List Char) : Nat -> String
        | 0 => String.ofList acc.reverse
        | r + 1 => tail (i + 1) (Char.ofNat (bAt bs i) :: acc) r
      some (tail ps.size [] (bs.size - ps.size))

private def assocStr (k : String) : List (Prod String JsonVal) -> Option String
  | [] => none
  | (k', v) :: rs =>
    if k == k' then
      match v with
      | .str s => some s
      | .null | .bool _ | .int _ | .arr _ | .obj _ => none
    else assocStr k rs

private def assocVal (k : String) : List (Prod String JsonVal) -> Option JsonVal
  | [] => none
  | (k', v) :: rs => if k == k' then some v else assocVal k rs

private def fallbackId (line dflt : String) : String :=
  let bs := line.toUTF8.data
  let n := bs.size
  let rec skip (p : Nat) : Nat -> Nat
    | 0 => p
    | r + 1 => if p < n && isWs (bAt bs p) then skip (p + 1) r else p
  let rec readStr (p : Nat) (acc : List Char) : Nat -> Option String
    | 0 => none
    | r + 1 =>
      if p >= n then none
      else
        let b := bAt bs p
        if b == 34 then some (String.ofList acc.reverse)
        else if b == 92 then
          if p + 1 < n then
            let e := bAt bs (p + 1)
            let ch := if e == 34 then '"' else if e == 92 then '\\' else '?'
            readStr (p + 2) (ch :: acc) r
          else none
        else if 32 <= b && b < 127 then readStr (p + 1) (Char.ofNat b :: acc) r
        else none
  let rec scan (i : Nat) : Nat -> String
    | 0 => dflt
    | r + 1 =>
      if i + 4 <= n && bAt bs i == 34 && bAt bs (i + 1) == 105 &&
         bAt bs (i + 2) == 100 && bAt bs (i + 3) == 34 then
        let p1 := skip (i + 4) (n - (i + 4))
        if p1 < n && bAt bs p1 == 58 then
          let p2 := skip (p1 + 1) (n - (p1 + 1))
          if p2 < n && bAt bs p2 == 34 then
            match readStr (p2 + 1) [] (n - (p2 + 1)) with
            | some id => id
            | none => scan (i + 1) r
          else scan (i + 1) r
        else scan (i + 1) r
      else scan (i + 1) r
  scan 0 n

private def signObj (kvs : List (Prod String JsonVal)) : String :=
  let sha := Sha256.sha256Str (toCanon (.obj kvs))
  toCanon (.obj (("report_sha256", .str sha) :: kvs))

private def singleReport (fuelLimit fuelUsed : Nat) (progName progSha reason : String)
    (v : Verdict) (obs : List ObReport) : String :=
  let obVals := obs.map fun o => JsonVal.obj [
    ("detail", .str (sanitize o.detail)),
    ("id", .str (sanitize o.id)),
    ("status", .str (sanitize o.status))
  ]
  signObj [
    ("fuel_limit", .int (.ofNat fuelLimit)),
    ("fuel_used", .int (.ofNat fuelUsed)),
    ("obligations", .arr obVals),
    ("program_name", .str (sanitize progName)),
    ("program_sha256", .str progSha),
    ("reason", .str (sanitize reason)),
    ("schema", .str "minirustty_check_v1"),
    ("verdict", .str v.asStr),
    ("version", .str schemaVersion)
  ]

private def singleCfgReport (fuelLimit fuelUsed : Nat) (progName progSha reason : String)
    (v : Verdict) : String :=
  signObj [
    ("fuel_limit", .int (.ofNat fuelLimit)),
    ("fuel_used", .int (.ofNat fuelUsed)),
    ("program_name", .str (sanitize progName)),
    ("program_sha256", .str progSha),
    ("reason", .str (sanitize reason)),
    ("schema", .str "minirustty_cfg_check_v1"),
    ("verdict", .str v.asStr),
    ("version", .str schemaVersion)
  ]

private def cfgFailCodeStr : CfgFailCode -> String
  | .fuelExhausted => "fuel_exhausted"
  | .invalidCfg => "invalid_cfg"
  | .uninitRead => "uninit_read"
  | .uninitDeref => "uninit_deref"
  | .uninitIndex => "uninit_index"
  | .loanConflict => "loan_conflict"
  | .reservedPrefixWrite => "reserved_prefix_write"
  | .twoPhaseNotReserved => "two_phase_not_reserved"
  | .twoPhaseAlreadyActive => "two_phase_already_active"
  | .twoPhaseKindMismatch => "two_phase_kind_mismatch"
  | .twoPhaseBackEdgeActive => "two_phase_back_edge_active"
  | .illegalUnivOutlives => "illegal_univ_outlives"
  | .escapedLocalLoan => "escaped_local_loan"
  | .danglingReborrow => "dangling_reborrow"
  | .storageLiveLoanConflict => "storage_live_loan_conflict"
  | .dropLoanConflict => "drop_loan_conflict"

private def isCfgSchemaVal : JsonVal -> Bool
  | .obj o => assocStr "schema" o == some "rust_cfg_v1"
  | .null | .bool _ | .int _ | .str _ | .arr _ => false

private def evalParsedCfg (fuel : Nat) (pc : ParsedCfg) : CheckOut :=
  let rep := checkCfgProgDetailed fuel pc.cfg
  if rep.ok then
    { verdict := .accept, fuelUsed := rep.fuelUsed, reason := "", obs := [] }
  else if rep.fuelExhausted then
    { verdict := .fuelExhausted, fuelUsed := rep.fuelUsed, reason := "fuel_exhausted", obs := [] }
  else
    let rsn := match rep.reason with | none => "rejected" | some c => cfgFailCodeStr c
    { verdict := .reject, fuelUsed := rep.fuelUsed, reason := rsn, obs := [] }

private def rowVal (id : String) (v : Verdict) (fuelUsed : Nat) (detail : String) : JsonVal :=
  .obj [
    ("detail", .str (sanitize detail)),
    ("fuel_used", .int (.ofNat fuelUsed)),
    ("id", .str (sanitize id)),
    ("verdict", .str v.asStr)
  ]

private def rowStr (id : String) (v : Verdict) (fuelUsed : Nat) (detail : String) : String :=
  toCanon (rowVal id v fuelUsed detail)

private def failCodeStr : FailCode -> String
  | .fuelExhausted => "fuel_exhausted"
  | .wfRef => "wf_ref"
  | .wfAdt => "wf_adt"
  | .wfProj => "wf_proj"
  | .wfDyn => "wf_dyn"
  | .wfFn => "wf_fn"
  | .wfOpaque => "wf_opaque"
  | .wfClosure => "wf_closure"
  | .outlives => "outlives"
  | .traitBound => "trait_bound"
  | .norm => "norm"
  | .subTy => "sub_ty"
  | .anchor => "anchor"
  | .coherenceOverlap => "coherence_overlap"
  | .coherenceNegOverlap => "pos_overlaps_neg"
  | .dropWf => "drop_wf"
  | .stmtErr => "stmt_err"
  | .vacuousAssumption => "vacuous_assumption"
  | .unboundItem => "unbound_item"
  | .selectImpl => "select_impl"
  | .specNotAlwaysApp => "spec_not_always_app"
  | .specLtDep => "spec_lt_dep"
  | .specNoMeet => "spec_no_meet"
  | .specNotStrict => "spec_not_strict"
  | .assocItemBound => "assoc_item_bound"
  | .dynVtableUnsat => "dyn_vtable_unsat"
  | .implFlagHygiene => "impl_flag_hygiene"
  | .unproductiveCycle => "unproductive_cycle"
  | .assocDepCycle => "assoc_dep_cycle"
  | .opaqueCycle => "opaque_cycle"
  | .autoTraitHygiene => "auto_trait_hygiene"
  | .selfItemBoundCycle => "self_item_bound_cycle"

private def zipObs (idx : Nat) : List String -> List ObResult -> List ObReport
  | [], [] => []
  | id :: ids, r :: rs =>
    let det := match r.code with | none => "" | some c => failCodeStr c
    { id, status := r.status, detail := det } :: zipObs (idx + 1) ids rs
  | id :: ids, [] =>
    { id, status := "fuel_exhausted", detail := "fuel_exhausted" } :: zipObs (idx + 1) ids []
  | [], r :: rs =>
    let det := match r.code with | none => "" | some c => failCodeStr c
    { id := "ob_" ++ toString idx, status := r.status, detail := det } :: zipObs (idx + 1) [] rs

private def evalParsed (fuel : Nat) (pp : ParsedProg) : CheckOut :=
  let rep := checkProgWallCDetailed fuel pp.prog
  let obs :=
    if rep.fuelExhausted && rep.obResults.isEmpty then []
    else zipObs 0 pp.obIds rep.obResults
  if rep.ok then
    { verdict := .accept, fuelUsed := rep.fuelUsed, reason := "", obs }
  else if rep.fuelExhausted then
    { verdict := .fuelExhausted, fuelUsed := rep.fuelUsed, reason := "fuel_exhausted", obs }
  else
    let rsn := match rep.reason with | none => "rejected" | some c => failCodeStr c
    { verdict := .reject, fuelUsed := rep.fuelUsed, reason := rsn, obs }

private def evalPayloadVal (wallD : Bool) (fuel : Nat) (jv : JsonVal) : Except String CheckOut :=
  if wallD || isCfgSchemaVal jv then
    (parseCfgValNoSha jv).map (evalParsedCfg fuel)
  else
    (parseProgValNoSha jv).map (evalParsed fuel)

private def evalPayloadField (wallD : Bool) (fuel : Nat) (fld : String) (v : JsonVal) :
    Except String CheckOut :=
  match v with
  | .null => .error ("batch item has null '" ++ fld ++ "'")
  | .str s => parseStrict s >>= evalPayloadVal wallD fuel
  | .bool _ | .int _ | .arr _ | .obj _ => evalPayloadVal wallD fuel v

private def evalJsonlLine (wallD : Bool) (fuel idx : Nat) (line : String) : String :=
  let dflt := "line_" ++ toString idx
  match parseStrict line with
  | .error e => rowStr (fallbackId line dflt) .inputError 0 e
  | .ok jv =>
    match jv with
    | .obj o =>
      let id := Option.getD (assocStr "id" o) dflt
      let res : Except String (Prod String CheckOut) :=
        match assocVal "ir" o with
        | some v => (evalPayloadField wallD fuel "ir" v).map fun out => (id, out)
        | none =>
          match assocVal "source" o with
          | some v => (evalPayloadField wallD fuel "source" v).map fun out => (id, out)
          | none =>
            match assocVal "cfg" o with
            | some v => (evalPayloadField wallD fuel "cfg" v).map fun out => (id, out)
            | none =>
              match assocStr "schema" o with
              | some "rust_cfg_v1" =>
                let id' := Option.getD (assocStr "name" o) id
                (parseCfgValNoSha jv).map fun pc => (id', evalParsedCfg fuel pc)
              | some "rust_ir_v1" =>
                if wallD then .error "$.schema: expected 'rust_cfg_v1', got 'rust_ir_v1'"
                else
                  let id' := Option.getD (assocStr "name" o) id
                  (parseProgValNoSha jv).map fun pp => (id', evalParsed fuel pp)
              | _ => .error "JSONL line missing 'ir', 'source', or 'cfg'"
      match res with
      | .error e => rowStr id .inputError 0 e
      | .ok (rid, out) => rowStr rid out.verdict out.fuelUsed out.reason
    | .null | .bool _ | .int _ | .str _ | .arr _ =>
      rowStr dflt .inputError 0 "JSONL line must be a JSON object"

private def bytesToAscii (ba : ByteArray) : Except String String :=
  let bs := ba.data
  let rec scan (i : Nat) : Nat -> Except String Unit
    | 0 => .ok ()
    | r + 1 =>
      if bAt bs i >= 128 then .error ("non-ASCII byte at offset " ++ toString i)
      else scan (i + 1) r
  match scan 0 bs.size with
  | .error e => .error e
  | .ok () =>
    match String.fromUTF8? ba with
    | some s => .ok s
    | none => .error "invalid UTF-8"

private def readAsciiFile (path : String) : IO (Except String String) := do
  try
    let ba <- IO.FS.readBinFile path
    pure (bytesToAscii ba)
  catch e =>
    pure (.error ("read error: " ++ sanitize (toString e) 256))

private def splitLines (s : String) : List String :=
  let bs := s.toUTF8.data
  let rec go (i : Nat) (cur : List Char) (acc : List String) : Nat -> List String
    | 0 => (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse
    | r + 1 =>
      let b := bAt bs i
      if b == 10 then
        let c' := match cur with | [] => [] | ch :: t => if ch == '\r' then t else cur
        go (i + 1) [] (String.ofList c'.reverse :: acc) r
      else go (i + 1) (Char.ofNat b :: cur) acc r
  go 0 [] [] bs.size

private def runJsonlStream (wallD : Bool) (fuel : Nat) : IO UInt32 := do
  let stdin <- IO.getStdin
  let stdout <- IO.getStdout
  let mut idx : Nat := 0
  while true do
    let res <- try
        pure (Except.ok (<- stdin.getLine))
      catch e =>
        pure (Except.error (sanitize (toString e) 256))
    match res with
    | .error e =>
      stdout.putStrLn (rowStr ("line_" ++ toString idx) .inputError 0 e)
      stdout.flush
      break
    | .ok line =>
      if line.isEmpty then break
      if !isBlank line then
        stdout.putStrLn (evalJsonlLine wallD fuel idx line)
        stdout.flush
        idx := idx + 1
  pure 0

private def runJsonlFile (wallD : Bool) (fuel : Nat) (path : String) : IO UInt32 := do
  let stdout <- IO.getStdout
  match <- readAsciiFile path with
  | .error e =>
    stdout.putStrLn (if wallD then singleCfgReport fuel 0 "" "" e .inputError
                     else singleReport fuel 0 "" "" e .inputError [])
    pure 2
  | .ok txt =>
    let mut idx : Nat := 0
    for ln in splitLines txt do
      if !isBlank ln then
        stdout.putStrLn (evalJsonlLine wallD fuel idx ln)
        idx := idx + 1
    stdout.flush
    pure 0

private def extractBatchItem (idx : Nat) (jv : JsonVal) : Except String (Option (Prod String JsonVal)) :=
  match jv with
  | .obj o =>
    let dflt := "item_" ++ toString idx
    let id := Option.getD (assocStr "id" o) dflt
    let pickField (v? : Option JsonVal) : Option (Option JsonVal) :=
      match v? with
      | none => none
      | some .null => some none
      | some v => some (some v)
    match pickField (assocVal "ir" o) with
    | some none => .ok none
    | some (some v) => .ok (some (id, v))
    | none =>
      match pickField (assocVal "source" o) with
      | some none => .ok none
      | some (some v) => .ok (some (id, v))
      | none =>
        match pickField (assocVal "cfg" o) with
        | some none => .ok none
        | some (some v) => .ok (some (id, v))
        | none =>
          match assocStr "schema" o with
          | some "rust_ir_v1" | some "rust_cfg_v1" =>
            .ok (some (Option.getD (assocStr "name" o) dflt, jv))
          | _ => .ok none
  | .null | .bool _ | .int _ | .str _ | .arr _ =>
    .error "batch item must be an object"

private def parseBatchAny (txt : String) : Except String (List (Prod String JsonVal)) := do
  let jv <- parseStrict txt
  let items <- match jv with
    | .arr xs => .ok xs
    | .obj o =>
      match assocVal "entries" o with
      | some (.arr xs) => .ok xs
      | some _ => .error "$.entries: expected array"
      | none =>
        match assocVal "probes" o with
        | some (.arr ps) =>
          let bs <- match assocVal "bonus_probes" o with
            | none => .ok []
            | some (.arr ys) => .ok ys
            | some _ => .error "$.bonus_probes: expected array"
          .ok (ps ++ bs)
        | some _ => .error "$.probes: expected array"
        | none =>
          match assocStr "schema" o with
          | some "rust_ir_v1" | some "rust_cfg_v1" => .ok [jv]
          | _ => .error "batch JSON missing 'entries' or 'probes'"
    | .null | .bool _ | .int _ | .str _ => .error "batch JSON must be object or array"
  let rec go (i : Nat) (acc : List (Prod String JsonVal)) : List JsonVal -> Except String (List (Prod String JsonVal))
    | [] => .ok acc.reverse
    | it :: rs =>
      match extractBatchItem i it with
      | .error e => .error e
      | .ok none => go (i + 1) acc rs
      | .ok (some p) => go (i + 1) (p :: acc) rs
  go 0 [] items

private def runBatchFile (wallD : Bool) (fuel : Nat) (path : String) : IO UInt32 := do
  let stdout <- IO.getStdout
  match <- readAsciiFile path with
  | .error e =>
    stdout.putStrLn (if wallD then singleCfgReport fuel 0 "" "" e .inputError
                     else singleReport fuel 0 "" "" e .inputError [])
    pure 2
  | .ok txt =>
    match parseBatchAny txt with
    | .error e =>
      stdout.putStrLn (if wallD then singleCfgReport fuel 0 "" "" e .inputError
                       else singleReport fuel 0 "" "" e .inputError [])
      pure 2
    | .ok items =>
      let mut rows : List JsonVal := []
      for (id, payload) in items do
        let rv := match evalPayloadField wallD fuel "ir" payload with
          | .error e => rowVal id .inputError 0 e
          | .ok out => rowVal id out.verdict out.fuelUsed out.reason
        rows := rv :: rows
      let outRows := rows.reverse
      stdout.putStrLn (signObj [
        ("fuel_limit", .int (.ofNat fuel)),
        ("results", .arr outRows),
        ("schema", .str "minirustty_batch_v1"),
        ("total", .int (.ofNat outRows.length))
      ])
      pure 0

private def runSingle (wallD : Bool) (fuel : Nat) (path : String) : IO UInt32 := do
  let stdout <- IO.getStdout
  match <- readAsciiFile path with
  | .error e =>
    stdout.putStrLn (if wallD then singleCfgReport fuel 0 "" "" e .inputError
                     else singleReport fuel 0 "" "" e .inputError [])
    pure 2
  | .ok txt =>
    match parseStrict txt with
    | .error e =>
      stdout.putStrLn (if wallD then singleCfgReport fuel 0 "" "" e .inputError
                       else singleReport fuel 0 "" "" e .inputError [])
      pure 2
    | .ok jv =>
      if wallD || isCfgSchemaVal jv then
        match parseCfgVal jv with
        | .error e =>
          stdout.putStrLn (singleCfgReport fuel 0 "" "" e .inputError)
          pure 2
        | .ok pc =>
          let out := evalParsedCfg fuel pc
          stdout.putStrLn (singleCfgReport fuel out.fuelUsed pc.name pc.progSha out.reason out.verdict)
          pure out.verdict.exitCode
      else
        match parseProgVal jv with
        | .error e =>
          stdout.putStrLn (singleReport fuel 0 "" "" e .inputError [])
          pure 2
        | .ok pp =>
          let out := evalParsed fuel pp
          stdout.putStrLn (singleReport fuel out.fuelUsed pp.name pp.progSha out.reason out.verdict out.obs)
          pure out.verdict.exitCode

private inductive CliMode | auto | batch | jsonl | help

private structure CliOpts where
  mode  : CliMode := .auto
  wallD : Bool := false
  fuel  : Nat := defaultFuel
  path  : Option String := none

private def parseArgs (args : List String) : Except String CliOpts :=
  let rec go (o : CliOpts) : List String -> Except String CliOpts
    | [] => .ok o
    | "-h" :: _ | "--help" :: _ => .ok { o with mode := .help }
    | "--wall-d" :: rs => go { o with wallD := true } rs
    | "--batch" :: rs => go { o with mode := .batch } rs
    | "--jsonl" :: rs => go { o with mode := .jsonl } rs
    | "--fuel" :: v :: rs =>
      match parseNatStrict v with
      | some n => go { o with fuel := n } rs
      | none => .error ("invalid --fuel value: " ++ v)
    | "--fuel" :: [] => .error "--fuel requires a non-negative integer"
    | a :: rs =>
      match dropPrefix? a "--fuel=" with
      | some v =>
        match parseNatStrict v with
        | some n => go { o with fuel := n } rs
        | none => .error ("invalid --fuel value: " ++ v)
      | none =>
        if a != "-" && (dropPrefix? a "-").isSome then
          .error ("unknown flag: " ++ a)
        else
          match o.path with
          | none => go { o with path := some a } rs
          | some _ => .error ("unexpected argument: " ++ a)
  go {} args

def run (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error e =>
    IO.println (singleReport defaultFuel 0 "" "" e .inputError [])
    pure 2
  | .ok o =>
    match o.mode, o.path with
    | .help, _ =>
      IO.println "usage: minirustty-check [--wall-d] [--fuel N] [--batch|--jsonl] [path.json|-]"
      pure 0
    | .jsonl, none => runJsonlStream o.wallD o.fuel
    | .jsonl, some "-" => runJsonlStream o.wallD o.fuel
    | .jsonl, some p => runJsonlFile o.wallD o.fuel p
    | .batch, none => runJsonlStream o.wallD o.fuel
    | .batch, some "-" => runJsonlStream o.wallD o.fuel
    | .batch, some p => runBatchFile o.wallD o.fuel p
    | .auto, none => runJsonlStream o.wallD o.fuel
    | .auto, some "-" => runJsonlStream o.wallD o.fuel
    | .auto, some p => runSingle o.wallD o.fuel p

end MiniRustTy.Checker.Main

def main (args : List String) : IO UInt32 :=
  MiniRustTy.Checker.Main.run args
