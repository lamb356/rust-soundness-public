/-
  MiniRustTy.Checker.Json
  Strict zero-float pure-ASCII JSON parser, canonical sorted-key serializer,
  and rust_ir_v1 (+ optional v1.1 opaques/closures/consts) lowering to Prog.
  Pure core Lean v4.34.0 (zero Mathlib, strictly [] axioms on exports).
  Avoids String ++, String.toList/length, List.getD, Nat.xor/land/lor, and
  sparse wildcard matches / WF-recursion (which add propext/Quot.sound).
-/
import MiniRustTy.Syntax
import MiniRustTy.Checker.Sha256

namespace MiniRustTy.Checker.Json

open MiniRustTy

inductive JsonVal where
  | null | bool (b : Bool) | int (n : Int) | str (s : String)
  | arr (xs : List JsonVal) | obj (kvs : List (Prod String JsonVal))
  deriving Repr

private abbrev StrMap (a : Type) := List (Prod String a)
private abbrev Arity := Prod Nat Nat
private abbrev NamedIdx := StrMap (Prod Nat Arity)
private abbrev JObj := List (Prod String JsonVal)
def maxDepth : Nat := 128

/- Zero-axiom ASCII string, list, and monad helpers -/
private def bAt (bs : Array UInt8) (i : Nat) : Nat := (bs.getD i 0).toNat
private def isWs (b : Nat) : Bool := b == 32 || b == 9 || b == 10 || b == 13
private def isDig (b : Nat) : Bool := 48 <= b && b <= 57

private def foldBytes {a : Type} (bs : Array UInt8) (f : a -> Nat -> a) (init : a) : a :=
  let rec go (acc : a) (i : Nat) : Nat -> a
    | 0 => acc | r + 1 => go (f acc (bAt bs i)) (i + 1) r
  go init 0 bs.size

private def pushStr (s : String) (acc : List Char) : List Char :=
  foldBytes s.toUTF8.data (fun a b => Char.ofNat b :: a) acc

private def cat (xs : List String) : String :=
  String.ofList (xs.foldl (fun a s => pushStr s a) []).reverse

private def strLt (a b : String) : Bool :=
  let ba := a.toUTF8.data; let bb := b.toUTF8.data
  let rec go (i : Nat) : Nat -> Bool
    | 0 => ba.size < bb.size
    | r + 1 =>
      let ca := bAt ba i; let cb := bAt bb i
      if ca < cb then true else if cb < ca then false else go (i + 1) r
  go 0 (if ba.size < bb.size then ba.size else bb.size)

private def getOpt {a : Type} : List a -> Nat -> Option a
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => getOpt xs n

private def findIdx {a : Type} (p : a -> Bool) (xs : List a) : Option Nat :=
  let rec go (i : Nat) : List a -> Option Nat
    | [] => none | x :: rs => if p x then some i else go (i + 1) rs
  go 0 xs

private def assoc {a : Type} (k : String) : StrMap a -> Option a
  | [] => none | (k', v) :: rs => if k == k' then some v else assoc k rs

private def memStr (k : String) : List String -> Bool
  | [] => false | x :: xs => if k == x then true else memStr k xs

private def memNat (k : Nat) : List Nat -> Bool
  | [] => false | x :: xs => if k == x then true else memNat k xs

private def noDup (what : String) (xs : List String) : Except String Unit :=
  let rec go (seen : List String) : List String -> Except String Unit
    | [] => .ok ()
    | x :: rs => if memStr x seen then .error (cat ["duplicate ", what, ": ", x]) else go (x :: seen) rs
  go [] xs

private def mapM' {m : Type -> Type} [Monad m] {a b : Type} (f : a -> m b) (xs : List a) : m (List b) :=
  let rec go (acc : List b) : List a -> m (List b)
    | [] => pure acc.reverse | x :: rs => do go ((<- f x) :: acc) rs
  go [] xs

private def foldM' {m : Type -> Type} [Monad m] {s a : Type} (f : s -> a -> m s) : s -> List a -> m s
  | st, [] => pure st | st, x :: rs => do foldM' f (<- f st x) rs

private def err {m : Type -> Type} [MonadExcept String m] {a : Type} (xs : List String) : m a :=
  throw (cat xs)

private def reqLook {m : Type -> Type} [Monad m] [MonadExcept String m] {a : Type}
    (c what : String) (tbl : StrMap a) (k : String) : m a :=
  match assoc k tbl with | some v => pure v | none => err [c, ": unknown ", what, " '", k, "'"]

/- Canonical serializer -/
private def insertKV (rejDup : Bool) (k : String) (v : JsonVal) : JObj -> Except String JObj
  | [] => .ok [(k, v)]
  | (k', v') :: rs =>
    if k == k' then if rejDup then .error (cat ["duplicate key: ", k]) else .ok ((k, v) :: (k', v') :: rs)
    else if strLt k k' then .ok ((k, v) :: (k', v') :: rs)
    else (insertKV rejDup k v rs).map (fun r => (k', v') :: r)

private def sortKV : JObj -> JObj
  | [] => []
  | (k, v) :: rs => match insertKV false k v (sortKV rs) with | .ok s => s | .error _ => (k, v) :: rs

private def hexDig (d : Nat) : Char := Char.ofNat (if d < 10 then 48 + d else 87 + d)
private def hexVal (b : Nat) : Option Nat :=
  if isDig b then some (b - 48) else if 97 <= b && b <= 102 then some (b - 87)
  else if 65 <= b && b <= 70 then some (b - 55) else none

private def escStr (s : String) (acc : List Char) : List Char :=
  let step (a : List Char) (b : Nat) : List Char :=
    if b == 34 then '"' :: '\\' :: a else if b == 92 then '\\' :: '\\' :: a
    else if b == 8 then 'b' :: '\\' :: a else if b == 12 then 'f' :: '\\' :: a
    else if b == 10 then 'n' :: '\\' :: a else if b == 13 then 'r' :: '\\' :: a
    else if b == 9 then 't' :: '\\' :: a
    else if b < 32 || b >= 128 then hexDig (b % 16) :: hexDig (b / 16) :: '0' :: '0' :: 'u' :: '\\' :: a
    else Char.ofNat b :: a
  '"' :: foldBytes s.toUTF8.data step ('"' :: acc)

mutual
  private def jDepth : JsonVal -> Nat
    | .arr xs => 1 + jDepthA xs | .obj kvs => 1 + jDepthO kvs | .null | .bool _ | .int _ | .str _ => 0
  private def jDepthA : List JsonVal -> Nat
    | [] => 0 | x :: xs => let a := jDepth x; let b := jDepthA xs; if a < b then b else a
  private def jDepthO : JObj -> Nat
    | [] => 0 | kv :: xs => let a := jDepth kv.2; let b := jDepthO xs; if a < b then b else a
end

private def canonFuel : Nat -> JsonVal -> List Char -> List Char
  | _, .null, a => pushStr "null" a
  | _, .bool true, a => pushStr "true" a
  | _, .bool false, a => pushStr "false" a
  | _, .int (.ofNat k), a => pushStr (toString k) a
  | _, .int (.negSucc k), a => pushStr (toString (k + 1)) ('-' :: a)
  | _, .str s, a => escStr s a
  | 0, .arr _, a | 0, .obj _, a => pushStr "null" a
  | f + 1, .arr xs, a =>
    ']' :: (xs.foldl (fun (fst, acc) v => (false, canonFuel f v (if fst then acc else ',' :: acc))) (true, '[' :: a)).2
  | f + 1, .obj kvs, a =>
    '}' :: ((sortKV kvs).foldl (fun (fst, acc) kv => (false, canonFuel f kv.2 (':' :: escStr kv.1 (if fst then acc else ',' :: acc)))) (true, '{' :: a)).2

def toCanon (v : JsonVal) : String := String.ofList (canonFuel (jDepth v + 1) v []).reverse

/- Strict pure-ASCII zero-float JSON parser -/
private def skipWs (bs : Array UInt8) (n : Nat) : Nat -> Nat -> Nat
  | 0, p => p | r + 1, p => if p < n && isWs (bAt bs p) then skipWs bs n r (p + 1) else p

private def matchLit (bs : Array UInt8) (lit : String) (pos : Nat) : Bool :=
  let lb := lit.toUTF8.data
  if pos + lb.size > bs.size then false
  else
    let rec go (i : Nat) : Nat -> Bool
      | 0 => true | r + 1 => if bs.getD (pos + i) 0 == lb.getD i 0 then go (i + 1) r else false
    go 0 lb.size

private def escChar (e : Nat) : Option Char :=
  if e == 34 then some '"' else if e == 92 then some '\\' else if e == 47 then some '/'
  else if e == 98 then some (Char.ofNat 8) else if e == 102 then some (Char.ofNat 12)
  else if e == 110 then some '\n' else if e == 114 then some '\r' else if e == 116 then some '\t'
  else none

private def parseStr (bs : Array UInt8) (n : Nat) : Nat -> Nat -> List Char -> Except String (Prod String Nat)
  | 0, p, _ => .error (cat ["unterminated string at ", toString p])
  | r + 1, p, a =>
    if p >= n then .error (cat ["unterminated string at ", toString p])
    else
      let b := bAt bs p
      if b == 34 then .ok (String.ofList a.reverse, p + 1)
      else if b < 32 then .error (cat ["unescaped control char at ", toString p])
      else if b != 92 then parseStr bs n r (p + 1) (Char.ofNat b :: a)
      else if p + 1 >= n then .error (cat ["unterminated escape at ", toString p])
      else
        let e := bAt bs (p + 1)
        if e == 117 then
          if p + 6 > n then .error (cat ["truncated \\u escape at ", toString p])
          else
            let code? : Option Nat := do
              let h0 <- hexVal (bAt bs (p + 2)); let h1 <- hexVal (bAt bs (p + 3))
              let h2 <- hexVal (bAt bs (p + 4)); let h3 <- hexVal (bAt bs (p + 5))
              some ((h0 <<< 12) + (h1 <<< 8) + (h2 <<< 4) + h3)
            match code? with
            | some c =>
              if c >= 128 then .error (cat ["non-ASCII \\u escape at ", toString p])
              else parseStr bs n r (p + 6) (Char.ofNat c :: a)
            | none => .error (cat ["invalid \\u hex at ", toString p])
        else match escChar e with
          | some c => parseStr bs n r (p + 2) (c :: a)
          | none => .error (cat ["invalid escape at ", toString p])

private def parseInt (bs : Array UInt8) (n pos : Nat) : Except String (Prod JsonVal Nat) := do
  let rec digs (p a : Nat) : Nat -> Prod Nat Nat
    | 0 => (a, p)
    | r + 1 => if p < n && isDig (bAt bs p) then digs (p + 1) (a * 10 + bAt bs p - 48) r else (a, p)
  let (neg, p1) := if pos < n && bAt bs pos == 45 then (true, pos + 1) else (false, pos)
  if neg && matchLit bs "Infinity" p1 then throw "non-finite -Infinity rejected"
  if p1 >= n then throw (cat ["invalid number at ", toString pos])
  let d0 := bAt bs p1
  let (mag, p2) <-
    if d0 == 48 then
      if p1 + 1 < n && isDig (bAt bs (p1 + 1)) then throw (cat ["leading zero at ", toString pos]) else .ok (0, p1 + 1)
    else if 49 <= d0 && d0 <= 57 then .ok (digs (p1 + 1) (d0 - 48) (n - p1))
    else throw (cat ["invalid number at ", toString pos])
  let c := if p2 < n then bAt bs p2 else 0
  if c == 46 || c == 101 || c == 69 then throw (cat ["float rejected at ", toString pos])
  if neg && mag == 0 then throw (cat ["negative zero rejected at ", toString pos])
  if neg then if mag > 9223372036854775808 then throw "integer underflow (i64)" else .ok (.int (.negSucc (mag - 1)), p2)
  else if mag > 9223372036854775807 then throw "integer overflow (i64)" else .ok (.int (.ofNat mag), p2)

private inductive PMode | val | obj (acc : JObj) | arr (acc : List JsonVal)

private def parseStep (bs : Array UInt8) (n : Nat) (fuel : Nat) (d pos : Nat) : PMode -> Except String (Prod JsonVal Nat)
  | mode => match fuel with
    | 0 => .error (cat ["parser fuel exhausted at ", toString pos])
    | f + 1 =>
      let ws (q : Nat) := skipWs bs n (n - q) q
      match mode with
      | .val =>
        let p := ws pos
        if p >= n then .error "unexpected end of JSON input"
        else
          let b := bAt bs p
          if b == 123 then
            if d >= maxDepth then .error "JSON nesting depth exceeded"
            else let p1 := ws (p + 1); if p1 < n && bAt bs p1 == 125 then .ok (.obj [], p1 + 1) else parseStep bs n f (d + 1) p1 (.obj [])
          else if b == 91 then
            if d >= maxDepth then .error "JSON nesting depth exceeded"
            else let p1 := ws (p + 1); if p1 < n && bAt bs p1 == 93 then .ok (.arr [], p1 + 1) else parseStep bs n f (d + 1) p1 (.arr [])
          else if b == 34 then (parseStr bs n (n - p) (p + 1) []).map (fun x => (.str x.1, x.2))
          else if b == 116 then if matchLit bs "true" p then .ok (.bool true, p + 4) else .error "expected true"
          else if b == 102 then if matchLit bs "false" p then .ok (.bool false, p + 5) else .error "expected false"
          else if b == 110 then if matchLit bs "null" p then .ok (.null, p + 4) else .error "expected null"
          else if b == 78 then .error "non-finite NaN rejected"
          else if b == 73 then .error "non-finite Infinity rejected"
          else if b == 45 || isDig b then parseInt bs n p
          else .error (cat ["unexpected char at ", toString p])
      | .obj acc => do
        let p := ws pos
        if p >= n || bAt bs p != 34 then throw (cat ["expected object key at ", toString p])
        let (k, p1) <- parseStr bs n (n - p) (p + 1) []
        let p2 := ws p1
        if p2 >= n || bAt bs p2 != 58 then throw (cat ["expected ':' at ", toString p2])
        let (v, p3) <- parseStep bs n f d (p2 + 1) .val
        let acc' <- insertKV true k v acc
        let p4 := ws p3
        if p4 < n && bAt bs p4 == 44 then parseStep bs n f d (p4 + 1) (.obj acc')
        else if p4 < n && bAt bs p4 == 125 then .ok (.obj acc', p4 + 1)
        else throw (cat ["expected ',' or '}' at ", toString p4])
      | .arr acc => do
        let (v, p1) <- parseStep bs n f d pos .val
        let p2 := ws p1
        if p2 < n && bAt bs p2 == 44 then parseStep bs n f d (p2 + 1) (.arr (v :: acc))
        else if p2 < n && bAt bs p2 == 93 then .ok (.arr (v :: acc).reverse, p2 + 1)
        else throw (cat ["expected ',' or ']' at ", toString p2])
termination_by structural fuel

def parseStrict (s : String) : Except String JsonVal := do
  let bs := s.toUTF8.data
  let rec scan (i : Nat) : Nat -> Except String Unit
    | 0 => .ok () | r + 1 => if bAt bs i >= 128 then throw (cat ["non-ASCII byte at ", toString i]) else scan (i + 1) r
  scan 0 bs.size
  let (v, pos) <- parseStep bs bs.size (4 * bs.size + 8) 0 0 .val
  let endp := skipWs bs bs.size (bs.size - pos) pos
  if endp != bs.size then throw (cat ["trailing chars at ", toString endp]) else .ok v

/- Polymorphic exhaustive JSON extractors (no sparse wildcard matches) -/
section Extract
variable {m : Type -> Type} [Monad m] [MonadExcept String m]

private def asObj (c : String) : JsonVal -> m JObj
  | .obj kvs => pure kvs | .null | .bool _ | .int _ | .str _ | .arr _ => err [c, ": expected object"]
private def asArr (c : String) : JsonVal -> m (List JsonVal)
  | .arr xs => pure xs | .null | .bool _ | .int _ | .str _ | .obj _ => err [c, ": expected array"]
private def asStr (c : String) : JsonVal -> m String
  | .str s => pure s | .null | .bool _ | .int _ | .arr _ | .obj _ => err [c, ": expected string"]
private def asBool (c : String) : JsonVal -> m Bool
  | .bool b => pure b | .null | .int _ | .str _ | .arr _ | .obj _ => err [c, ": expected bool"]
private def pConst (c : String) : JsonVal -> m ConstVal
  | .int n => pure (.int n) | .bool b => pure (.bool b)
  | .null | .str _ | .arr _ | .obj _ => err [c, ": expected int/bool"]
private def optMap {a : Type} (v? : Option JsonVal) (f : JsonVal -> m a) : m (Option a) :=
  match v? with
  | none => pure none
  | some v => match v with
    | .null => pure none | .bool _ | .int _ | .str _ | .arr _ | .obj _ => some <$> f v
private def chkKeys (c : String) (ok : List String) (o : JObj) : m Unit :=
  foldM' (fun _ kv => if memStr kv.1 ok then pure () else err [c, ": unknown key '", kv.1, "'"]) () o
private def reqVal (c : String) (o : JObj) (k : String) : m JsonVal :=
  match assoc k o with | some v => pure v | none => err [c, ": missing '", k, "'"]
private def reqStr (c : String) (o : JObj) (k : String) : m String := reqVal c o k >>= asStr c
private def optStr? (c : String) (o : JObj) (k : String) : m (Option String) := optMap (assoc k o) (asStr c)
private def optStr (c : String) (o : JObj) (k d : String) : m String := (fun x => Option.getD x d) <$> optStr? c o k
private def optBool (c : String) (o : JObj) (k : String) (d : Bool) : m Bool :=
  match assoc k o with | none => pure d | some v => asBool c v
private def optBool? (c : String) (o : JObj) (k : String) : m (Option Bool) :=
  match assoc k o with | none => pure none | some v => some <$> asBool c v
private def optArr (c : String) (o : JObj) (k : String) : m (List JsonVal) :=
  match assoc k o with | none => pure [] | some v => asArr c v
private def optArr? (c : String) (o : JObj) (k : String) : m (List JsonVal) :=
  (fun x => Option.getD x []) <$> optMap (assoc k o) (asArr c)
private def optStrs (c : String) (o : JObj) (k : String) : m (List String) := optArr c o k >>= mapM' (asStr c)
private def pNoDup (w : String) (xs : List String) : m Unit := match noDup w xs with | .ok () => pure () | .error e => throw e
private def optNats (c : String) (o : JObj) (k : String) (lim : Nat) : m (Option (List Nat)) :=
  optMap (assoc k o) fun v => asArr c v >>= mapM' fun
    | .int (.ofNat x) => if x < lim then pure x else err [c, ": index out of range"]
    | .int (.negSucc _) | .null | .bool _ | .str _ | .arr _ | .obj _ => err [c, ": expected non-negative int"]
private def pGen (c : String) (o : JObj) : m (Prod (List String) (List String)) := do
  let r? <- optMap (assoc "generics" o) fun v => do
    let g <- asObj c v; chkKeys c ["lifetimes", "types"] g
    let lts <- optStrs c g "lifetimes"; let tys <- optStrs c g "types"
    pNoDup "lifetime param" lts; pNoDup "type param" tys; pure (lts, tys)
  pure (Option.getD r? ([], []))

end Extract

/- rust_ir_v1 -> MiniRustTy.Prog lowering -/
structure ParsedProg where
  name : String
  prog : Prog
  obIds : List String
  progSha : String
  deriving Repr

private inductive AdtInfo | mk (id : AdtId) (isEnum : Bool) (ar : Arity)
  (fields : StrMap FieldId) (variants : StrMap (StrMap FieldId))
private inductive TraitInfo | mk (id : TraitId) (ar : Arity) (assocs : StrMap Arity) (supers : List String)
private inductive NameTbl | mk (adts : StrMap AdtInfo) (traits : StrMap TraitInfo) (fns opaqs clos consts : NamedIdx)
private inductive Scope | mk (fLt fTy bLt : List String) (selfTy : Option Ty) (curFn : FnId)
private inductive InlineEnt | mk (nm cj : String) (oid : OpaqId) (nLt nB nTy : Nat)
private inductive LowerSt | mk (opaqs : List OpaqueDef) (keys : List InlineEnt) (next : OpaqId)
private inductive FnSig | mk (lts tys : List String) (cls : List Pred)
  (ps : List (Prod String Ty)) (ret : Ty) (bodyRaw : List JsonVal)

private abbrev M := StateT LowerSt (Except String)

private def resolveLt (c : String) (sc : Scope) (nm : String) : M Lt :=
  let .mk fLt _ bLt _ _ := sc
  if nm == "'static" then pure .static
  else if nm == "'empty" then err [c, ": lifetime 'empty is forbidden"]
  else if nm == "'fn_body" then pure .fnBody
  else match findIdx (fun x => x == nm) bLt with
    | some i => pure (.bvar i)
    | none => match findIdx (fun x => x == nm) fLt with
      | some i => pure (.fvar i) | none => err [c, ": undeclared lifetime '", nm, "'"]

private def resolveParam (c : String) (sc : Scope) (nm : String) : M Ty :=
  let .mk _ fTy _ st? _ := sc
  if nm == "Self" then match st? with | some t => pure t | none => err [c, ": 'Self' outside trait/impl"]
  else match findIdx (fun x => x == nm) fTy with
    | some i => pure (.tvar i) | none => err [c, ": undeclared type param '", nm, "'"]

private def reqAssoc (c tn : String) (assocs : StrMap Arity) (an : String) : M (Prod AssocId Arity) :=
  match findIdx (fun a => a.1 == an) assocs with
  | some i => match getOpt assocs i with | some (_, ar) => pure (i, ar) | none => err [c, ": assoc lookup failed"]
  | none => err [c, ": unknown assoc '", tn, "::", an, "'"]

private def findAssocSuper (traits : StrMap TraitInfo) (start : TraitInfo) (an : String) : Option (Prod TraitId AssocId) :=
  let rec go (q : List TraitInfo) (seen : List Nat) : Nat -> Option (Prod TraitId AssocId)
    | 0 => none
    | f + 1 => match q with
      | [] => none
      | (.mk tid _ assocs sups) :: rest =>
        if memNat tid seen then go rest seen f
        else match findIdx (fun a => a.1 == an) assocs with
          | some aid => some (tid, aid)
          | none => go (sups.foldl (fun a sn => match assoc sn traits with | some s => a ++ [s] | none => a) rest) (tid :: seen) f
  go [start] [] (traits.length + 2)

private def checkArgs (la : JsonVal -> M GenericArg) (c nm : String) (ar : Arity) (o : JObj) (k : String) : M (List GenericArg) := do
  let xs <- optArr c o k >>= mapM' la
  let (gl, gt) := xs.foldl (fun (l, t) g => match g with | .lt _ => (l + 1, t) | .ty _ => (l, t + 1) | .const _ => (l, t)) (0, 0)
  if gl != ar.1 || gt != ar.2 then
    err [c, ": ", nm, " expects (", toString ar.1, ",", toString ar.2, ") args, got (", toString gl, ",", toString gt, ")"]
  else pure xs

private abbrev ProjRes := Prod Ty (Prod TraitId (Prod (List GenericArg) (Prod AssocId (List GenericArg))))

private def checkProj (traits : StrMap TraitInfo) (lt : JsonVal -> M Ty) (la : JsonVal -> M GenericArg)
    (c : String) (o : JObj) : M ProjRes := do
  let s <- reqVal c o "self_ty" >>= lt
  let tn <- reqStr c o "trait"; let .mk tid ar assocs _ <- reqLook c "trait" traits tn
  let an <- reqStr c o "assoc"; let (aid, gar) <- reqAssoc c tn assocs an
  pure (s, tid, <- checkArgs la c tn ar o "trait_args", aid, <- checkArgs la c an gar o "assoc_args")

private def lowerAst (tbl : NameTbl) : Nat -> Prod (String -> Scope -> JsonVal -> M Ty)
    (Prod (String -> Scope -> JsonVal -> M GenericArg)
          (Prod (String -> Scope -> JsonVal -> M PolyTraitRef) (String -> Scope -> JsonVal -> M Pred)))
  | 0 => (fun c _ _ => err [c, ": nesting limit"],
          fun c _ _ => err [c, ": nesting limit"],
          fun c _ _ => err [c, ": nesting limit"],
          fun c _ _ => err [c, ": nesting limit"])
  | f + 1 =>
    let .mk adts traits _ opaqs clos _ := tbl
    let (rTy, rArg, rPTR, rPred) := lowerAst tbl f
    let rBind (c : String) (sc : Scope) (o : JObj) : M (Prod Binder Scope) := do
      let .mk fLt fTy bLt st? cf := sc
      let r? <- optMap (assoc "binder" o) fun bv => do
        let bo <- asObj c bv; chkKeys c ["lifetimes", "guards"] bo
        let lts <- optStrs c bo "lifetimes"; pNoDup "binder lifetime" lts
        let sc' := Scope.mk fLt fTy (lts ++ bLt) st? cf
        pure (.mk lts.length (<- optArr c bo "guards" >>= mapM' (rPred c sc')), sc')
      pure (Option.getD r? (.empty, sc))
    let fArg (c : String) (sc : Scope) (jv : JsonVal) : M GenericArg := do
      let o <- asObj c jv
      match <- reqStr c o "kind" with
      | "lt" => chkKeys c ["kind", "lt"] o; pure (.lt (<- reqStr c o "lt" >>= resolveLt c sc))
      | "ty" => chkKeys c ["kind", "ty"] o; pure (.ty (<- reqVal c o "ty" >>= rTy c sc))
      | "const" => chkKeys c ["kind", "value"] o; pure (.const (<- reqVal c o "value" >>= pConst c))
      | k => err [c, ": unknown arg kind '", k, "'"]
    let fPTR (c : String) (sc : Scope) (jv : JsonVal) : M PolyTraitRef := do
      let o <- asObj c jv; chkKeys c ["binder", "trait", "trait_args"] o
      let tn <- reqStr c o "trait"; let .mk tid ar _ _ <- reqLook c "trait" traits tn
      let (b, sc') <- rBind c sc o
      pure (.mk b tid (<- checkArgs (rArg c sc') c tn ar o "trait_args") [])
    let fTy (c : String) (sc : Scope) (jv : JsonVal) : M Ty := do
      let o <- asObj c jv
      match <- reqStr c o "kind" with
      | "prim" =>
        chkKeys c ["kind", "name"] o
        match <- reqStr c o "name" with
        | "i32" => pure (.prim .i32) | "bool" => pure (.prim .bool)
        | "unit" => pure (.prim .unit) | "str" => pure (.prim .str)
        | nm => err [c, ": unknown prim '", nm, "'"]
      | "ref" =>
        chkKeys c ["kind", "lt", "mut", "inner"] o
        let l <- reqStr c o "lt" >>= resolveLt c sc; let m <- optBool c o "mut" false
        pure (.ref l (if m then .mut else .imm) (<- reqVal c o "inner" >>= rTy c sc))
      | "raw_ptr" =>
        chkKeys c ["kind", "mut", "inner"] o
        let m <- optBool c o "mut" false
        pure (.rawPtr (if m then .mut else .imm) (<- reqVal c o "inner" >>= rTy c sc))
      | "adt" =>
        chkKeys c ["kind", "name", "args"] o
        let nm <- reqStr c o "name"; let .mk id _ ar _ _ <- reqLook c "ADT" adts nm
        pure (.adt id (<- checkArgs (rArg c sc) c nm ar o "args"))
      | "param" => chkKeys c ["kind", "name"] o; reqStr c o "name" >>= resolveParam c sc
      | "proj" =>
        chkKeys c ["kind", "self_ty", "trait", "trait_args", "assoc", "assoc_args"] o
        let (s, tid, ta, aid, ga) <- checkProj traits (rTy c sc) (rArg c sc) c o
        pure (.proj s tid ta aid ga)
      | "dyn_trait" =>
        chkKeys c ["kind", "binder", "trait", "trait_args", "assoc_bindings", "lt"] o
        let objLt <- reqStr c o "lt" >>= resolveLt c sc
        let tn <- reqStr c o "trait"; let ti@(.mk tid ar _ _) <- reqLook c "trait" traits tn
        let (b, sc'@(.mk fLt fTy bLt st? cf)) <- rBind c sc o
        let ta <- checkArgs (rArg c sc') c tn ar o "trait_args"
        let abs <- optArr c o "assoc_bindings" >>= mapM' fun abv => do
          let ao <- asObj c abv; chkKeys c ["assoc", "generics", "assoc_args", "ty", "default"] ao
          let _ <- optBool c ao "default" false; let (gl, gt) <- pGen c ao
          let an <- reqStr c ao "assoc"
          let (dtid, aid) <- match findAssocSuper traits ti an with
            | some p => pure p | none => err [c, ": unknown dyn assoc '", tn, "::", an, "'"]
          let asc := Scope.mk (fLt ++ gl) (fTy ++ gt) bLt st? cf
          let _ <- optArr c ao "assoc_args" >>= mapM' (rArg c asc)
          pure (.mk dtid aid (<- reqVal c ao "ty" >>= rTy c asc))
        pure (.dynTrait (.mk b tid ta abs) objLt)
      | "fn_ptr" =>
        chkKeys c ["kind", "binder", "params", "ret"] o
        let (b, sc') <- rBind c sc o
        let ps <- optArr c o "params" >>= mapM' (rTy c sc')
        pure (.fnPtr b ps (Option.getD (<- optMap (assoc "ret" o) (rTy c sc')) Ty.unit))
      | "opaque" =>
        chkKeys c ["kind", "name", "bounds", "outlives"] o
        let .mk fLt fTy bLt st? cf := sc
        let nm <- optStr c o "name" ""
        let (nLt, nB, nTy) := (fLt.length, bLt.length, fTy.length)
        let cj := toCanon jv; let .mk _ keys _ <- get
        let rec hit : List InlineEnt -> Option OpaqId
          | [] => none
          | (.mk en ec id l b t) :: rs => if nm != "" && en == nm && ec == cj && l == nLt && b == nB && t == nTy then some id else hit rs
        let oid <- match hit keys with
          | some id => pure id
          | none =>
            let osc := Scope.mk (fLt ++ bLt) fTy [] st? cf
            let bs <- optArr c o "bounds" >>= mapM' (rPTR c osc)
            let outs <- optStrs c o "outlives" >>= mapM' (resolveLt c osc)
            let .mk ops ks nxt <- get
            let d := OpaqueDef.mk (nLt + nB) nTy (rangeList 0 (nLt + nB)) (rangeList 0 nTy) bs outs cf Ty.unit true
            set (LowerSt.mk (d :: ops) (if nm == "" then ks else .mk nm cj nxt nLt nB nTy :: ks) (nxt + 1)); pure nxt
        pure (.opaqueRef oid ((rangeList 0 nLt).map (fun i => .lt (.fvar i)) ++
          (rangeList 0 nB).map (fun i => .lt (.bvar i)) ++ (rangeList 0 nTy).map (fun i => .ty (.tvar i))))
      | "opaque_ref" | "closure_ref" =>
        let k <- reqStr c o "kind"; chkKeys c ["kind", "name", "args"] o
        let nm <- reqStr c o "name"
        let (id, ar) <- if k == "opaque_ref" then reqLook c "opaque" opaqs nm else reqLook c "closure" clos nm
        let args <- checkArgs (rArg c sc) c nm ar o "args"
        pure (if k == "opaque_ref" then .opaqueRef id args else .closureRef id args)
      | k => err [c, ": unknown type kind '", k, "'"]
    let fPred (c : String) (sc : Scope) (jv : JsonVal) : M Pred := do
      let o <- asObj c jv
      match <- reqStr c o "kind" with
      | "outlives_lt" =>
        chkKeys c ["kind", "a", "b"] o
        pure (.outlivesLt (<- reqStr c o "a" >>= resolveLt c sc) (<- reqStr c o "b" >>= resolveLt c sc))
      | "outlives_ty" =>
        chkKeys c ["kind", "ty", "lt"] o
        pure (.outlivesTy (<- reqVal c o "ty" >>= rTy c sc) (<- reqStr c o "lt" >>= resolveLt c sc))
      | "trait_bound" =>
        chkKeys c ["kind", "self_ty", "trait", "trait_args"] o
        let s <- reqVal c o "self_ty" >>= rTy c sc
        let tn <- reqStr c o "trait"; let .mk tid ar _ _ <- reqLook c "trait" traits tn
        pure (.traitBound s (.mk .empty tid (<- checkArgs (rArg c sc) c tn ar o "trait_args") []))
      | "proj_eq" =>
        chkKeys c ["kind", "self_ty", "trait", "trait_args", "assoc", "assoc_args", "rhs"] o
        let (s, tid, ta, aid, ga) <- checkProj traits (rTy c sc) (rArg c sc) c o
        pure (.projEq s tid ta aid ga (<- reqVal c o "rhs" >>= rTy c sc))
      | "wf_ty" => chkKeys c ["kind", "ty"] o; pure (.wf (<- reqVal c o "ty" >>= rTy c sc))
      | "sized" => chkKeys c ["kind", "ty"] o; pure (.sized (<- reqVal c o "ty" >>= rTy c sc))
      | "impossible" => chkKeys c ["kind"] o; pure .impossible
      | "for_all" =>
        chkKeys c ["kind", "binder", "pred"] o
        let _ <- reqVal c o "binder"; let (b, sc') <- rBind c sc o
        pure (.forAll b (<- reqVal c o "pred" >>= rPred c sc'))
      | k => err [c, ": unknown pred kind '", k, "'"]
    (fTy, fArg, fPTR, fPred)

private abbrev LEnv := Prod (String -> Scope -> JsonVal -> M Ty)
  (Prod (String -> Scope -> JsonVal -> M GenericArg)
        (Prod (String -> Scope -> JsonVal -> M PolyTraitRef) (String -> Scope -> JsonVal -> M Pred)))

private def headAdt : Ty -> Option AdtId
  | .adt id _ => some id | .ref _ _ t => headAdt t | .rawPtr _ t => headAdt t
  | .prim _ | .tvar _ | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => none

private def addLa (id : LocalId) (a? : Option AdtId) (la : List (Prod LocalId AdtId)) :=
  match a? with | some a => (id, a) :: la | none => la

private def resolveField (adts : StrMap AdtInfo) (c : String) (a? : Option AdtId) (fnm : String) :
    M (Prod FieldId (Option AdtId)) :=
  let rec byId (id : AdtId) : StrMap AdtInfo -> Option AdtInfo
    | [] => none | (_, i@(.mk iid _ _ _ _)) :: rs => if iid == id then some i else byId id rs
  match a? >>= (fun id => byId id adts) with
  | some (.mk id _ _ fs _) => (fun fid => (fid, some id)) <$> reqLook c "field" fs fnm
  | none =>
    match adts.foldl (fun acc (_, .mk id _ _ fs _) =>
      match assoc fnm fs with | some fid => (fid, id) :: acc | none => acc) [] with
    | [] => err [c, ": unknown field '", fnm, "'"]
    | p :: rs => match rs with | [] => pure (p.1, some p.2) | _ :: _ => err [c, ": ambiguous field '", fnm, "'"]

private def lowerDropOpt (le : LEnv) (c : String) (o : JObj) : M (Option DropImpl) :=
  let (_, lArg, _, lPred) := le
  optMap (assoc "drop_impl" o) fun dv => do
    let d <- asObj c dv; chkKeys c ["generics", "self_args", "where_clauses", "may_dangle", "required_wf"] d
    let (lts, tys) <- pGen c d; let sc := Scope.mk lts tys [] none 0
    let sa <- optArr c d "self_args" >>= mapM' (lArg c sc)
    let wc <- optArr c d "where_clauses" >>= mapM' (lPred c sc)
    let rw <- optArr c d "required_wf" >>= mapM' (lPred c sc)
    let mds <- optStrs c d "may_dangle"; pNoDup "may_dangle" mds
    let (mdL, mdT) <- foldM' (fun (ls, ts) md =>
      match findIdx (fun x => x == md) lts with
      | some i => pure (ls ++ [i], ts)
      | none => match findIdx (fun x => x == md) tys with
        | some i => pure (ls, ts ++ [i]) | none => err [c, ": may_dangle '", md, "' not in drop_impl generics"]) ([], []) mds
    pure { arityLt := lts.length, arityTy := tys.length, selfArgs := sa, clauses := wc, mayDangleLt := mdL, mayDangleTy := mdT, reqWf := rw }

private def lowerBody (tbl : NameTbl) (le : LEnv) (adtArr : Array AdtDef) (fnRets : Array (Option AdtId))
    (c : String) (sc : Scope) (ps : List (Prod String Ty)) (raw : List JsonVal) : M (List Stmt) := do
  let .mk adts _ fns _ _ consts := tbl; let (lTy, lArg, _, _) := le
  let (ls0, la0, n0) := ps.foldl (fun (ls, la, i) (nm, ty) => ((nm, i) :: ls, addLa i (headAdt ty) la, i + 1)) ([], [], 0)
  let rLoc (ls : StrMap LocalId) (o : JObj) (k : String) := reqStr c o k >>= reqLook c "local" ls
  let rec gLa (id : LocalId) : List (Prod LocalId AdtId) -> Option AdtId
    | [] => none | (k, v) :: rs => if k == id then some v else gLa id rs
  let fAdt (a? : Option AdtId) (fid : FieldId) :=
    a? >>= fun a => if a < adtArr.size then getOpt (adtArr.getD a default).fields fid >>= headAdt else none
  let rec go (nl : Nat) (ls : StrMap LocalId) (la : List (Prod LocalId AdtId)) (acc : List Stmt) : List JsonVal -> M (List Stmt)
    | [] => pure acc.reverse
    | sv :: rs => do
      let o <- asObj c sv; let op <- reqStr c o "op"
      match op with
      | "Let" =>
        chkKeys c ["op", "local", "ty", "src", "lit"] o
        let dst <- reqStr c o "local"; let ty <- reqVal c o "ty" >>= lTy c sc
        let src? <- optMap (assoc "src" o) (fun v => asStr c v >>= reqLook c "local" ls)
        let _ <- optMap (assoc "lit" o) (pConst c)
        go (nl + 1) ((dst, nl) :: ls) (addLa nl (headAdt ty) la) (.letVar nl ty src? :: acc) rs
      | "Borrow" =>
        chkKeys c ["op", "local", "mut", "src", "lt"] o
        let dst <- reqStr c o "local"; let m <- optBool c o "mut" false; let src <- rLoc ls o "src"
        let loc <- match <- reqStr c o "lt" >>= resolveLt c sc with
          | .fvar id => pure id | .static | .fnBody | .bvar _ => err [c, ": borrow requires free/local lifetime"]
        go (nl + 1) ((dst, nl) :: ls) la (.borrow nl (if m then .mut else .imm) src loc :: acc) rs
      | "Construct" =>
        chkKeys c ["op", "local", "adt", "variant", "args", "fields"] o
        let dst <- reqStr c o "local"; let an <- reqStr c o "adt"
        let .mk id isE ar fs vs <- reqLook c "ADT" adts an
        let fm <- match <- optStr? c o "variant" with
          | none => pure fs | some vn => if !isE then err [c, ": struct takes no variant"] else reqLook c "variant" vs vn
        let args <- checkArgs (lArg c sc) c an ar o "args"
        let inits <- optArr c o "fields" >>= mapM' fun fv => do
          let fo <- asObj c fv; chkKeys c ["name", "local"] fo
          pure (<- reqStr c fo "name" >>= reqLook c "field" fm, <- rLoc ls fo "local")
        go (nl + 1) ((dst, nl) :: ls) ((nl, id) :: la) (.construct nl id args inits :: acc) rs
      | "Read" =>
        chkKeys c ["op", "local", "src", "field"] o
        let dst <- reqStr c o "local"; let src <- rLoc ls o "src"
        let (f?, da) <- match <- optStr? c o "field" with
          | none => pure (none, gLa src la)
          | some fnm => let (fid, ow) <- resolveField adts c (gLa src la) fnm; pure (some fid, fAdt ow fid)
        go (nl + 1) ((dst, nl) :: ls) (addLa nl da la) (.readLocal nl src f? :: acc) rs
      | "Project" =>
        chkKeys c ["op", "local", "src", "field", "ty"] o
        let dst <- reqStr c o "local"; let src <- rLoc ls o "src"
        let (fid, ow) <- resolveField adts c (gLa src la) (<- reqStr c o "field")
        let ty? <- optMap (assoc "ty" o) (lTy c sc)
        let da := match ty? >>= headAdt with | some a => some a | none => fAdt ow fid
        go (nl + 1) ((dst, nl) :: ls) (addLa nl da la) (.projectField nl src fid ty? :: acc) rs
      | "WriteField" =>
        chkKeys c ["op", "target", "field", "value"] o
        let tgt <- rLoc ls o "target"; let (fid, _) <- resolveField adts c (gLa tgt la) (<- reqStr c o "field")
        go nl ls la (.writeField tgt fid (<- rLoc ls o "value") :: acc) rs
      | "SubCoerce" | "CastPtr" | "DynAnyDowncast" =>
        chkKeys c ["op", "local", "src", "target_ty"] o
        let dst <- reqStr c o "local"; let src <- rLoc ls o "src"; let ty <- reqVal c o "target_ty" >>= lTy c sc
        let st := if op == "SubCoerce" then Stmt.subCoerce nl src ty else if op == "CastPtr" then Stmt.castPtr nl src ty else Stmt.dynAnyDowncast nl src ty
        go (nl + 1) ((dst, nl) :: ls) (addLa nl (headAdt ty) la) (st :: acc) rs
      | "Call" =>
        chkKeys c ["op", "local", "callee", "args", "call_args"] o
        let cn <- reqStr c o "callee"; let (fid, ar) <- reqLook c "fn" fns cn
        let args <- checkArgs (lArg c sc) c cn ar o "args"; let cargs <- optStrs c o "call_args" >>= mapM' (reqLook c "local" ls)
        match <- optStr? c o "local" with
        | none => go nl ls la (.call none fid args cargs :: acc) rs
        | some dst => go (nl + 1) ((dst, nl) :: ls) (addLa nl (fnRets.getD fid none) la) (.call (some nl) fid args cargs :: acc) rs
      | "ReadConst" =>
        chkKeys c ["op", "local", "const", "args"] o
        let dst <- reqStr c o "local"; let cn <- reqStr c o "const"; let (cid, ar) <- reqLook c "const" consts cn
        go (nl + 1) ((dst, nl) :: ls) la (.readConst nl cid (<- checkArgs (lArg c sc) c cn ar o "args") :: acc) rs
      | "DropLocal" => chkKeys c ["op", "local"] o; go nl ls la (.dropLocal (<- rLoc ls o "local") :: acc) rs
      | "Return" =>
        chkKeys c ["op", "local"] o
        go nl ls la (.ret (<- optMap (assoc "local" o) (fun v => asStr c v >>= reqLook c "local" ls)) :: acc) rs
      | _ => err [c, ": unknown stmt op '", op, "'"]
  go n0 ls0 la0 [] raw

private def lowerOb (tbl : NameTbl) (le : LEnv) (c dflt : String) (jv : JsonVal) : M (Prod String Obligation) := do
  let .mk adts traits fns _ _ _ := tbl; let (lTy, lArg, _, lPred) := le
  let o <- asObj c jv; let rid <- optStr c o "id" ""; let id := if rid == "" then dflt else rid
  match <- optStr? c o "expect" with
  | none | some "hold" | some "fail" => pure () | some s => err [c, ": unknown expect '", s, "'"]
  let getEnv : M (Prod ObEnv Scope) := do
    let r? <- optMap (assoc "env" o) fun ev => do
      let eo <- asObj c ev; chkKeys c ["lifetimes", "types", "assumptions"] eo
      let lts <- optStrs c eo "lifetimes"; let tys <- optStrs c eo "types"
      pNoDup "env lifetime" lts; pNoDup "env type" tys
      let sc := Scope.mk lts tys [] none 0
      pure ({ arityLt := lts.length, arityTy := tys.length, assumptions := <- optArr c eo "assumptions" >>= mapM' (lPred c sc) }, sc)
    pure (Option.getD r? ({ arityLt := 0, arityTy := 0, assumptions := [] }, Scope.mk [] [] [] none 0))
  let k <- reqStr c o "kind"
  match k with
  | "outlives_lt" =>
    chkKeys c ["kind", "id", "expect", "env", "a", "b"] o; let (e, sc) <- getEnv
    pure (id, .outlivesLt e (<- reqStr c o "a" >>= resolveLt c sc) (<- reqStr c o "b" >>= resolveLt c sc))
  | "outlives_ty" =>
    chkKeys c ["kind", "id", "expect", "env", "ty", "lt"] o; let (e, sc) <- getEnv
    pure (id, .outlivesTy e (<- reqVal c o "ty" >>= lTy c sc) (<- reqStr c o "lt" >>= resolveLt c sc))
  | "wf" => chkKeys c ["kind", "id", "expect", "env", "ty"] o; let (e, sc) <- getEnv; pure (id, .wf e (<- reqVal c o "ty" >>= lTy c sc))
  | "trait_bound" | "select_impl" =>
    chkKeys c ["kind", "id", "expect", "env", "self_ty", "trait", "trait_args"] o; let (e, sc) <- getEnv
    let s <- reqVal c o "self_ty" >>= lTy c sc; let tn <- reqStr c o "trait"; let .mk tid ar _ _ <- reqLook c "trait" traits tn
    let ta <- checkArgs (lArg c sc) c tn ar o "trait_args"
    pure (id, if k == "trait_bound" then .traitBound e s tid ta else .selectImpl e s tid ta)
  | "normalize" =>
    chkKeys c ["kind", "id", "expect", "env", "self_ty", "trait", "trait_args", "assoc", "assoc_args", "expected"] o
    let (e, sc) <- getEnv; let (s, tid, ta, aid, ga) <- checkProj traits (lTy c sc) (lArg c sc) c o
    pure (id, .normalize e s tid ta aid ga (<- optMap (assoc "expected" o) (lTy c sc)))
  | "sub_ty" =>
    chkKeys c ["kind", "id", "expect", "env", "sub", "sup"] o; let (e, sc) <- getEnv
    pure (id, .subTy e (<- reqVal c o "sub" >>= lTy c sc) (<- reqVal c o "sup" >>= lTy c sc))
  | "check_drop" =>
    chkKeys c ["kind", "id", "expect", "adt"] o; let .mk i _ _ _ _ <- reqStr c o "adt" >>= reqLook c "ADT" adts; pure (id, .checkDrop i)
  | "check_coherence" =>
    chkKeys c ["kind", "id", "expect", "trait"] o
    pure (id, .checkCoherence (<- optMap (assoc "trait" o) (fun v => do let .mk t _ _ _ <- asStr c v >>= reqLook c "trait" traits; pure t)))
  | "check_fn" => chkKeys c ["kind", "id", "expect", "fn"] o; pure (id, .checkFn (<- reqStr c o "fn" >>= reqLook c "fn" fns).1)
  | _ => err [c, ": unknown obligation kind '", k, "'"]

private def mkNamed (c what : String) (keys : List String) (xs : List JsonVal) : Except String NamedIdx := do
  let (rev, _) <- foldM' (fun (acc, id) v => do
    let o <- asObj c v; chkKeys c keys o; let nm <- reqStr c o "name"; let (lts, tys) <- pGen c o
    pure ((nm, (id, (lts.length, tys.length))) :: acc, id + 1)) ([], 0) xs
  let out := rev.reverse; noDup what (out.map Prod.fst); pure out

private def indexFields (c : String) (start : Nat) (raw : List JsonVal) : Except String (Prod (StrMap FieldId) Nat) := do
  let (rev, nxt) <- foldM' (fun (a, i) fv => do let fo <- asObj c fv; chkKeys c ["name", "ty"] fo; pure ((<- reqStr c fo "name", i) :: a, i + 1)) ([], start) raw
  let fm := rev.reverse; noDup "field" (fm.map Prod.fst); pure (fm, nxt)

private def buildTbl (rS rE rT rF rOp rCl rCs : List JsonVal) : Except String NameTbl := do
  let (r1, n1) <- foldM' (fun (acc, id) sv => do
    let o <- asObj "$.structs" sv; chkKeys "$.structs" ["name", "generics", "where_clauses", "fields", "phantom", "drop_impl"] o
    let nm <- reqStr "$.structs" o "name"; let (lts, tys) <- pGen "$.structs" o
    let (fm, _) <- optArr "$.structs" o "fields" >>= indexFields "$.structs.fields" 0
    pure ((nm, AdtInfo.mk id false (lts.length, tys.length) fm []) :: acc, id + 1)) ([], 0) rS
  let (r2, _) <- foldM' (fun (acc, id) ev => do
    let o <- asObj "$.enums" ev; chkKeys "$.enums" ["name", "generics", "where_clauses", "variants", "phantom", "drop_impl"] o
    let nm <- reqStr "$.enums" o "name"; let (lts, tys) <- pGen "$.enums" o
    let (fr, vr, _) <- optArr "$.enums" o "variants" >>= foldM' (fun (fa, va, fi) vv => do
      let vo <- asObj "$.enums.variants" vv; chkKeys "$.enums.variants" ["name", "fields"] vo
      let vnm <- reqStr "$.enums.variants" vo "name"
      let (vf, fi') <- optArr "$.enums.variants" vo "fields" >>= indexFields "$.enums.fields" fi
      pure ((vf.map (fun p => (cat [vnm, "::", p.1], p.2))).reverse ++ fa, (vnm, vf) :: va, fi')) ([], [], 0)
    noDup "enum variant" (vr.reverse.map Prod.fst)
    pure ((nm, AdtInfo.mk id true (lts.length, tys.length) fr.reverse vr.reverse) :: acc, id + 1)) (r1, n1) rE
  noDup "ADT" (r2.reverse.map Prod.fst)
  let (trRev, _) <- foldM' (fun (acc, id) tv => do
    let o <- asObj "$.traits" tv; chkKeys "$.traits" ["name", "generics", "supertraits", "where_clauses", "assoc_types", "assoc_consts", "auto"] o
    let nm <- reqStr "$.traits" o "name"; let (lts, tys) <- pGen "$.traits" o
    let assocs <- optArr "$.traits" o "assoc_types" >>= mapM' fun av => do
      let ao <- asObj "$.traits.assoc_types" av; chkKeys "$.traits.assoc_types" ["name", "generics", "item_bounds", "where_clauses"] ao
      let (gl, gt) <- pGen "$.traits" ao; pure (<- reqStr "$.traits" ao "name", (gl.length, gt.length))
    noDup "assoc type" (assocs.map Prod.fst)
    let sups <- optArr "$.traits" o "supertraits" >>= mapM' (fun sv => asObj "$.traits" sv >>= fun so => reqStr "$.traits" so "trait")
    pure ((nm, TraitInfo.mk id (lts.length, tys.length) assocs sups) :: acc, id + 1)) ([], 0) rT
  noDup "trait" (trRev.reverse.map Prod.fst)
  pure (.mk r2.reverse trRev.reverse
    (<- mkNamed "$.functions" "function" ["name", "generics", "binder", "where_clauses", "params", "ret", "body"] rF)
    (<- mkNamed "$.opaques" "opaque" ["name", "generics", "use_captures", "use_lt", "use_ty", "bounds", "outlives", "defining_fn", "hidden_ty"] rOp)
    (<- mkNamed "$.closures" "closure" ["name", "generics", "captures", "sig_params", "sig_ret"] rCl)
    (<- mkNamed "$.consts" "const" ["name", "generics", "where_clauses", "ty"] rCs))

private def lowerItems (tbl : NameTbl) (le : LEnv) (o : JObj) (rS rE rT rI rF rO rOp rCl rCs : List JsonVal) :
    M (Prod Prog (List String)) := do
  let .mk _ traits fns _ _ _ := tbl; let (lTy, lArg, lPTR, lPred) := le
  let lAdt (isE : Bool) (jv : JsonVal) : M AdtDef := do
    let c := if isE then "$.enums" else "$.structs"; let x <- asObj c jv; let (lts, tys) <- pGen c x
    let sc := Scope.mk lts tys [] none 0; let lF (fv : JsonVal) := asObj c fv >>= fun fo => reqVal c fo "ty" >>= lTy c sc
    let fs <- if !isE then optArr c x "fields" >>= mapM' lF
      else (fun ys => ys.foldl (fun a b => a ++ b) []) <$> (optArr c x "variants" >>= mapM' fun vv => asObj c vv >>= fun vo => optArr c vo "fields" >>= mapM' lF)
    pure { arityLt := lts.length, arityTy := tys.length, clauses := <- optArr c x "where_clauses" >>= mapM' (lPred c sc),
           fields := fs, phantom := <- optArr c x "phantom" >>= mapM' (lTy c sc), dropOpt := <- lowerDropOpt le c x }
  let adtArr := ((<- mapM' (lAdt false) rS) ++ (<- mapM' (lAdt true) rE)).toArray
  let isStdAutoName (nm : String) : Bool :=
    nm == "Send" || nm == "Sync" || nm == "Unpin" || nm == "Freeze" || matchLit nm.toUTF8.data "Auto" 0
  let isAutoShape (nLt nTy : Nat) (sups : List PolyTraitRef) (cls : List Pred)
      (assocs : List AssocDef) (nConsts : Nat) : Bool :=
    Nat.beq nLt 0 && Nat.beq nTy 0 && sups.isEmpty && cls.isEmpty && assocs.isEmpty && Nat.beq nConsts 0
  let trDefs <- mapM' (fun jv => do
    let x <- asObj "$.traits" jv; let nm <- reqStr "$.traits" x "name"; let (lts, tys) <- pGen "$.traits" x; let st := Ty.tvar tys.length
    let sc := Scope.mk lts tys [] (some st) 0
    let autoOpt <- optBool? "$.traits" x "auto"
    let acs <- optArr "$.traits" x "assoc_consts" >>= mapM' fun av => do
      let ao <- asObj "$.traits" av; chkKeys "$.traits.assoc_consts" ["name", "ty", "default"] ao
      let _ <- reqStr "$.traits" ao "name"; let ct <- reqStr "$.traits" ao "ty"
      if ct != "i32" && ct != "bool" then err ["$.traits.assoc_consts: bad const ty"]
      optMap (assoc "default" ao) (pConst "$.traits")
    let assocs <- optArr "$.traits" x "assoc_types" >>= mapM' fun av => do
      let ao <- asObj "$.traits" av; let (gl, gt) <- pGen "$.traits" ao
      let asc := Scope.mk (lts ++ gl) (tys ++ ["Self"] ++ gt) [] (some st) 0
      pure { arityLt := gl.length, arityTy := gt.length,
             itemBounds := <- optArr "$.traits" ao "item_bounds" >>= mapM' (lPred "$.traits" asc),
             gatClauses := <- optArr "$.traits" ao "where_clauses" >>= mapM' (lPred "$.traits" asc) }
    let sups <- optArr "$.traits" x "supertraits" >>= mapM' (lPTR "$.traits" sc)
    let cls <- optArr "$.traits" x "where_clauses" >>= mapM' (lPred "$.traits" sc)
    let shapeOk := isAutoShape lts.length tys.length sups cls assocs acs.length
    let isAuto <- match autoOpt with
      | some true =>
        if shapeOk then pure true
        else err ["$.traits: auto trait cannot have generics, supertraits, where_clauses, or assoc items"]
      | some false => pure false
      | none => pure (isStdAutoName nm && shapeOk)
    pure { arityLt := lts.length, arityTy := tys.length, supers := sups, clauses := cls, assocs, isAuto }) rT
  let imPair <- mapM' (fun jv => do
    let x <- asObj "$.impls" jv
    chkKeys "$.impls" ["id", "default", "min_specialization", "negative", "builtin", "generics", "trait", "trait_args", "self_ty", "where_clauses", "assoc_types", "assoc_consts"] x
    let iid <- optStr "$.impls" x "id" ""
    let isDef <- optBool "$.impls" x "default" false; let isMin <- optBool "$.impls" x "min_specialization" false
    let isNeg <- optBool "$.impls" x "negative" false; let isBui <- optBool "$.impls" x "builtin" false
    if isNeg && isDef then err ["$.impls: negative impl cannot be default"]
    if isNeg && isMin then err ["$.impls: negative impl cannot be min_specialization"]
    if isBui && isDef then err ["$.impls: builtin impl cannot be default"]
    if isBui && isNeg then err ["$.impls: builtin impl cannot be negative"]
    let (lts, tys) <- pGen "$.impls" x; let tn <- reqStr "$.impls" x "trait"
    let .mk tid ar assocs _ <- reqLook "$.impls" "trait" traits tn
    let selfTy <- reqVal "$.impls" x "self_ty" >>= lTy "$.impls" (Scope.mk lts tys [] none 0)
    let sc := Scope.mk lts tys [] (some selfTy) 0
    let abs <- optArr "$.impls" x "assoc_types" >>= mapM' fun av => do
      let ao <- asObj "$.impls" av; chkKeys "$.impls.assoc_types" ["assoc", "generics", "assoc_args", "ty", "default"] ao
      let isDefA <- optBool "$.impls" ao "default" false; let (aid, _) <- reqStr "$.impls" ao "assoc" >>= reqAssoc "$.impls" tn assocs
      let (gl, gt) <- pGen "$.impls" ao; let asc := Scope.mk (lts ++ gl) (tys ++ gt) [] (some selfTy) 0
      let _ <- optArr "$.impls" ao "assoc_args" >>= mapM' (lArg "$.impls" asc)
      pure (ImplAssocBind.mk aid gl.length gt.length (<- reqVal "$.impls" ao "ty" >>= lTy "$.impls" asc) isDefA)
    let acs <- optArr "$.impls" x "assoc_consts" >>= mapM' fun av => do
      let ao <- asObj "$.impls" av; chkKeys "$.impls.assoc_consts" ["name", "value", "default"] ao
      let _ <- reqStr "$.impls" ao "name"; let _ <- optBool "$.impls" ao "default" false; reqVal "$.impls" ao "value" >>= pConst "$.impls"
    if isNeg && (!abs.isEmpty || !acs.isEmpty) then err ["$.impls: negative impl cannot define associated items"]
    let ta <- checkArgs (lArg "$.impls" sc) "$.impls" tn ar x "trait_args"
    let cls <- optArr "$.impls" x "where_clauses" >>= mapM' (lPred "$.impls" sc)
    pure (iid, ImplDef.mk isNeg isDef isMin isBui lts.length tys.length selfTy tid ta cls abs)) rI
  let nonEmptyImplIds := imPair.foldr (fun p acc => if p.1 == "" then acc else p.1 :: acc) []
  pNoDup "impl id" nonEmptyImplIds
  let imDefs := imPair.map Prod.snd
  let opDefs <- mapM' (fun jv => do
    let x <- asObj "$.opaques" jv; let (lts, tys) <- pGen "$.opaques" x; let sc := Scope.mk lts tys [] none 0
    let df <- match <- optStr? "$.opaques" x "defining_fn" with
      | none => pure 0 | some "" => pure 0 | some fnm => Prod.fst <$> reqLook "$.opaques" "fn" fns fnm
    let uL? <- optNats "$.opaques" x "use_lt" lts.length; let uT? <- optNats "$.opaques" x "use_ty" tys.length
    let caps <- optStrs "$.opaques" x "use_captures"
    let (uL, uT) <- if !caps.isEmpty && uL?.isNone && uT?.isNone then
        foldM' (fun (ul, ut) cp => match findIdx (fun y => y == cp) lts with
          | some i => pure (ul ++ [i], ut)
          | none => match findIdx (fun y => y == cp) tys with
            | some i => pure (ul, ut ++ [i]) | none => err ["$.opaques: unknown use_capture '", cp, "'"]) ([], []) caps
      else pure (Option.getD uL? (rangeList 0 lts.length), Option.getD uT? (rangeList 0 tys.length))
    pure { arityLt := lts.length, arityTy := tys.length, useLt := uL, useTy := uT,
           bounds := <- optArr "$.opaques" x "bounds" >>= mapM' (lPTR "$.opaques" sc),
           outlives := <- optStrs "$.opaques" x "outlives" >>= mapM' (resolveLt "$.opaques" sc),
           definingFn := df, hiddenTy := Option.getD (<- optMap (assoc "hidden_ty" x) (lTy "$.opaques" sc)) Ty.unit }) rOp
  let clDefs <- mapM' (fun jv => do
    let x <- asObj "$.closures" jv; let (lts, tys) <- pGen "$.closures" x; let sc := Scope.mk lts tys [] none 0
    pure { arityLt := lts.length, arityTy := tys.length,
           captures := <- optArr "$.closures" x "captures" >>= mapM' (lTy "$.closures" sc),
           sigParams := <- optArr "$.closures" x "sig_params" >>= mapM' (lTy "$.closures" sc),
           sigRet := Option.getD (<- optMap (assoc "sig_ret" x) (lTy "$.closures" sc)) Ty.unit }) rCl
  let csDefs <- mapM' (fun jv => do
    let x <- asObj "$.consts" jv; let (lts, tys) <- pGen "$.consts" x; let sc := Scope.mk lts tys [] none 0
    pure { arityLt := lts.length, arityTy := tys.length,
           clauses := <- optArr "$.consts" x "where_clauses" >>= mapM' (lPred "$.consts" sc),
           ty := <- reqVal "$.consts" x "ty" >>= lTy "$.consts" sc }) rCs
  let sigs <- mapM' (fun jv => do
    let x <- asObj "$.functions" jv; let (lts, tys) <- pGen "$.functions" x
    let (bLts, bGRaw) := Option.getD (<- optMap (assoc "binder" x) fun bv => do
      let bo <- asObj "$.functions.binder" bv; chkKeys "$.functions.binder" ["lifetimes", "guards"] bo
      pure (<- optStrs "$.functions.binder" bo "lifetimes", <- optArr "$.functions.binder" bo "guards")) ([], [])
    let sc := Scope.mk (lts ++ bLts) tys [] none 0
    let bg <- mapM' (lPred "$.functions.binder" sc) bGRaw
    let ps <- optArr "$.functions" x "params" >>= mapM' fun pv => do
      let po <- asObj "$.functions.params" pv; chkKeys "$.functions.params" ["name", "ty"] po
      pure (<- reqStr "$.functions.params" po "name", <- reqVal "$.functions.params" po "ty" >>= lTy "$.functions" sc)
    pure (FnSig.mk (lts ++ bLts) tys (bg ++ (<- optArr "$.functions" x "where_clauses" >>= mapM' (lPred "$.functions" sc)))
      ps (Option.getD (<- optMap (assoc "ret" x) (lTy "$.functions.ret" sc)) Ty.unit) (<- optArr? "$.functions" x "body"))) rF
  let fnRets := (sigs.map fun (.mk _ _ _ _ r _) => headAdt r).toArray
  let (fnRev, _) <- foldM' (fun (a, fid) (.mk lts tys cls ps ret raw) => do
    let body <- lowerBody tbl le adtArr fnRets "$.functions.body" (Scope.mk lts tys [] none fid) ps raw
    pure ({ arityLt := lts.length, arityTy := tys.length, clauses := cls, params := ps.map Prod.snd, ret, body } :: a, fid + 1)) ([], 0) sigs
  let (obRev, _) <- foldM' (fun (a, i) ov => do pure ((<- lowerOb tbl le "$.obligations" (cat ["ob_", toString i]) ov) :: a, i + 1)) ([], 0) rO
  let q? <- optMap (assoc "query" o) (lowerOb tbl le "$.query" "query")
  let obs := match q? with | none => obRev.reverse | some q => obRev.reverse ++ [q]
  let .mk inl _ _ <- get
  pure ({ adts := adtArr, traits := trDefs.toArray, impls := imDefs.toArray, fns := fnRev.reverse.toArray,
          opaques := (opDefs ++ inl.reverse).toArray, closures := clDefs.toArray,
          consts := csDefs.toArray, obligations := obs.map Prod.snd }, obs.map Prod.fst)

def parseProgValNoSha (jv : JsonVal) : Except String ParsedProg := do
  let o <- asObj "$" jv
  chkKeys "$" ["schema", "name", "allow_empty_lifetime", "structs", "enums", "traits",
               "impls", "functions", "obligations", "query", "opaques", "closures", "consts"] o
  let schema <- reqStr "$" o "schema"
  if schema != "rust_ir_v1" then throw (cat ["$.schema: expected 'rust_ir_v1', got '", schema, "'"])
  if <- optBool "$" o "allow_empty_lifetime" false then throw "$.allow_empty_lifetime: true is forbidden"
  let name <- optStr "$" o "name" "prog"
  let (rS, rE, rT, rI, rF, rO, rOp, rCl, rCs) :=
    (<- optArr "$" o "structs", <- optArr "$" o "enums", <- optArr "$" o "traits",
     <- optArr "$" o "impls", <- optArr "$" o "functions", <- optArr "$" o "obligations",
     <- optArr "$" o "opaques", <- optArr "$" o "closures", <- optArr "$" o "consts")
  let tbl <- buildTbl rS rE rT rF rOp rCl rCs
  let ((prog, obIds), _) <- (lowerItems tbl (lowerAst tbl 512) o rS rE rT rI rF rO rOp rCl rCs).run (LowerSt.mk [] [] rOp.length)
  .ok { name, prog, obIds, progSha := "" }

def parseProgNoSha (s : String) : Except String ParsedProg := parseStrict s >>= parseProgValNoSha
def parseProgVal (jv : JsonVal) : Except String ParsedProg :=
  (parseProgValNoSha jv).map fun pp => { pp with progSha := Sha256.sha256Str (toCanon jv) }
def parseProg (s : String) : Except String ParsedProg := parseStrict s >>= parseProgVal

/- Batch and JSONL helpers -/
private def unwrapPayload (v? : Option JsonVal) : Option String :=
  match v? with
  | none => none
  | some v => match v with
    | .null => none | .str s => some s
    | .bool _ | .int _ | .arr _ | .obj _ => some (toCanon v)

private def isNullOpt (v? : Option JsonVal) : Bool :=
  match v? with
  | none => false
  | some v => match v with | .null => true | .bool _ | .int _ | .str _ | .arr _ | .obj _ => false

private def extractItem (skipNull : Bool) (idx : Nat) (jv : JsonVal) : Except String (Option (Prod String String)) := do
  let o <- asObj "batch item" jv; let dflt := cat ["item_", toString idx]
  let ir? := assoc "ir" o; let src? := assoc "source" o
  match unwrapPayload ir? with
  | some s => .ok (some (<- optStr "batch item" o "id" dflt, s))
  | none => match unwrapPayload src? with
    | some s => .ok (some (<- optStr "batch item" o "id" dflt, s))
    | none =>
      if isNullOpt ir? || isNullOpt src? then
        if skipNull then .ok none else .error "batch item has null payload"
      else match unwrapPayload (assoc "schema" o) with
        | some s => if s == "rust_ir_v1" then .ok (some (<- optStr "batch item" o "name" dflt, toCanon jv))
                    else if skipNull then .ok none else .error "batch item missing 'ir' or 'source'"
        | none => if skipNull then .ok none else .error "batch item missing 'ir' or 'source'"

private def unwrapProgNoSha (v? : Option JsonVal) : Option (Except String ParsedProg) :=
  match v? with
  | none => none
  | some v => match v with
    | .null => none | .str s => some (parseProgNoSha s)
    | .bool _ | .int _ | .arr _ | .obj _ => some (parseProgValNoSha v)

def parseJsonlLine (line : String) : Except String (Prod String String) := do
  match <- extractItem false 0 (<- parseStrict line) with
  | some p => .ok p | none => .error "batch item missing 'ir' or 'source'"

def parseJsonlLineNoSha (line : String) : Except String (Prod String ParsedProg) := do
  let jv <- parseStrict line; let o <- asObj "batch item" jv
  let ir? := assoc "ir" o; let src? := assoc "source" o
  match match unwrapProgNoSha ir? with | some r => some r | none => unwrapProgNoSha src? with
  | some r => pure (<- optStr "batch item" o "id" "item_0", <- r)
  | none =>
    if isNullOpt ir? || isNullOpt src? then throw "batch item has null payload"
    else match unwrapPayload (assoc "schema" o) with
      | some s => if s == "rust_ir_v1" then pure (<- optStr "batch item" o "name" "item_0", <- parseProgValNoSha jv)
                  else throw "batch item missing 'ir' or 'source'"
      | none => throw "batch item missing 'ir' or 'source'"

def parseBatch (s : String) : Except String (List (Prod String String)) := do
  let jv <- parseStrict s
  let items <- match jv with
    | .arr xs => .ok xs
    | .obj o => match assoc "entries" o with
      | some ev => asArr "$.entries" ev
      | none => match assoc "probes" o with
        | some pv =>
          let ps <- asArr "$.probes" pv
          let bs <- optArr "$" o "bonus_probes"
          .ok (ps ++ bs)
        | none => match unwrapPayload (assoc "schema" o) with
          | some sc => if sc == "rust_ir_v1" then .ok [jv] else .error "batch JSON missing 'entries' or 'probes'"
          | none => .error "batch JSON missing 'entries' or 'probes'"
    | .null | .bool _ | .int _ | .str _ => .error "batch JSON must be object or array"
  let (rev, _) <- foldM' (fun (a, i) it => do
    match <- extractItem true i it with | some p => .ok (p :: a, i + 1) | none => .ok (a, i + 1)) ([], 0) items
  .ok rev.reverse

end MiniRustTy.Checker.Json
