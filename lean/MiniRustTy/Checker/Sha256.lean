/-
  MiniRustTy.Checker.Sha256
  Pure core-Lean v4.34.0 FIPS 180-4 SHA-256 (zero imports, zero axioms).
  Uses Array UInt32 K/H0 tables (.toNat) and recursive Nat bitwise ops.
  Avoids Nat.xor/land/lor, UInt32 ^/>>>, String ++, and List.getD.
-/

namespace MiniRustTy.Checker.Sha256

private def mod32 : Nat := 0x100000000

private def mask32 (x : Nat) : Nat := x % mod32

private def kTable : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def h0Table : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
]

private def and4 (a b : Nat) : Nat :=
  let b0 := (a % 2) * (b % 2)
  let b1 := ((a >>> 1) % 2) * ((b >>> 1) % 2)
  let b2 := ((a >>> 2) % 2) * ((b >>> 2) % 2)
  let b3 := ((a >>> 3) % 2) * ((b >>> 3) % 2)
  b0 + (b1 <<< 1) + (b2 <<< 2) + (b3 <<< 3)

private def andLoop : Nat -> Nat -> Nat -> Nat -> Nat -> Nat
  | 0, _, _, _, acc => acc
  | k + 1, a, b, sh, acc =>
    let d := and4 (a % 16) (b % 16)
    andLoop k (a >>> 4) (b >>> 4) (sh + 4) (acc + (d <<< sh))

def natAnd32 (a b : Nat) : Nat :=
  andLoop 8 (mask32 a) (mask32 b) 0 0

def natXor32 (a b : Nat) : Nat :=
  let x := mask32 a
  let y := mask32 b
  (x + y) - 2 * andLoop 8 x y 0 0

def natOr32 (a b : Nat) : Nat :=
  let x := mask32 a
  let y := mask32 b
  (x + y) - andLoop 8 x y 0 0

def natNot32 (a : Nat) : Nat :=
  0xffffffff - mask32 a

private def rotr32 (x n : Nat) : Nat :=
  mask32 ((x >>> n) + (x <<< (32 - n)))

private def ch (x y z : Nat) : Nat :=
  natXor32 (natAnd32 x y) (natAnd32 (natNot32 x) z)

private def maj (x y z : Nat) : Nat :=
  natXor32 (natXor32 (natAnd32 x y) (natAnd32 x z)) (natAnd32 y z)

private def bsig0 (x : Nat) : Nat :=
  natXor32 (natXor32 (rotr32 x 2) (rotr32 x 13)) (rotr32 x 22)

private def bsig1 (x : Nat) : Nat :=
  natXor32 (natXor32 (rotr32 x 6) (rotr32 x 11)) (rotr32 x 25)

private def ssig0 (x : Nat) : Nat :=
  natXor32 (natXor32 (rotr32 x 7) (rotr32 x 18)) (x >>> 3)

private def ssig1 (x : Nat) : Nat :=
  natXor32 (natXor32 (rotr32 x 17) (rotr32 x 19)) (x >>> 10)

private structure State where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat
  h6 : Nat
  h7 : Nat

private def initState : State :=
  { h0 := (h0Table.getD 0 0).toNat
    h1 := (h0Table.getD 1 0).toNat
    h2 := (h0Table.getD 2 0).toNat
    h3 := (h0Table.getD 3 0).toNat
    h4 := (h0Table.getD 4 0).toNat
    h5 := (h0Table.getD 5 0).toNat
    h6 := (h0Table.getD 6 0).toNat
    h7 := (h0Table.getD 7 0).toNat }

private def padByte (bs : Array UInt8) (n bitLen padLen idx : Nat) : Nat :=
  if idx < n then (bs.getD idx 0).toNat
  else if idx == n then 0x80
  else if idx < padLen - 8 then 0
  else (bitLen >>> (8 * (padLen - 1 - idx))) % 256

private def buildW0 (bs : Array UInt8) (n bitLen padLen base : Nat) :
    Nat -> Nat -> Array Nat -> Array Nat
  | 0, _, w => w
  | rem + 1, i, w =>
    let off := base + i * 4
    let b0 := padByte bs n bitLen padLen off
    let b1 := padByte bs n bitLen padLen (off + 1)
    let b2 := padByte bs n bitLen padLen (off + 2)
    let b3 := padByte bs n bitLen padLen (off + 3)
    let word := (b0 <<< 24) + (b1 <<< 16) + (b2 <<< 8) + b3
    buildW0 bs n bitLen padLen base rem (i + 1) (w.push word)

private def buildW1 : Nat -> Nat -> Array Nat -> Array Nat
  | 0, _, w => w
  | rem + 1, i, w =>
    let s1 := ssig1 (w.getD (i - 2) 0)
    let s0 := ssig0 (w.getD (i - 15) 0)
    let word := mask32 (s1 + w.getD (i - 7) 0 + s0 + w.getD (i - 16) 0)
    buildW1 rem (i + 1) (w.push word)

private def roundLoop (w : Array Nat) : Nat -> Nat -> State -> State
  | 0, _, st => st
  | rem + 1, i, st =>
    let ki := (kTable.getD i 0).toNat
    let wi := w.getD i 0
    let t1 := mask32 (st.h7 + bsig1 st.h4 + ch st.h4 st.h5 st.h6 + ki + wi)
    let t2 := mask32 (bsig0 st.h0 + maj st.h0 st.h1 st.h2)
    let st' : State :=
      { h0 := mask32 (t1 + t2)
        h1 := st.h0
        h2 := st.h1
        h3 := st.h2
        h4 := mask32 (st.h3 + t1)
        h5 := st.h4
        h6 := st.h5
        h7 := st.h6 }
    roundLoop w rem (i + 1) st'

private def compressBlock (bs : Array UInt8) (n bitLen padLen base : Nat)
    (st : State) : State :=
  let w0 := buildW0 bs n bitLen padLen base 16 0 (Array.mkEmpty 64)
  let w := buildW1 48 16 w0
  let r := roundLoop w 64 0 st
  { h0 := mask32 (st.h0 + r.h0)
    h1 := mask32 (st.h1 + r.h1)
    h2 := mask32 (st.h2 + r.h2)
    h3 := mask32 (st.h3 + r.h3)
    h4 := mask32 (st.h4 + r.h4)
    h5 := mask32 (st.h5 + r.h5)
    h6 := mask32 (st.h6 + r.h6)
    h7 := mask32 (st.h7 + r.h7) }

private def blockLoop (bs : Array UInt8) (n bitLen padLen : Nat) :
    Nat -> Nat -> State -> State
  | 0, _, st => st
  | rem + 1, base, st =>
    blockLoop bs n bitLen padLen rem (base + 64)
      (compressBlock bs n bitLen padLen base st)

private def hexDigit (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def wordHex : Nat -> Nat -> List Char -> List Char
  | 0, _, acc => acc
  | rem + 1, w, acc =>
    wordHex rem (w >>> 4) (hexDigit (w % 16) :: acc)

def sha256Bytes (bs : Array UInt8) : String :=
  let n := bs.size
  let bitLen := (n * 8) % 0x10000000000000000
  let padLen := ((n + 9 + 63) / 64) * 64
  let st := blockLoop bs n bitLen padLen (padLen / 64) 0 initState
  let cs := wordHex 8 st.h7 []
  let cs := wordHex 8 st.h6 cs
  let cs := wordHex 8 st.h5 cs
  let cs := wordHex 8 st.h4 cs
  let cs := wordHex 8 st.h3 cs
  let cs := wordHex 8 st.h2 cs
  let cs := wordHex 8 st.h1 cs
  let cs := wordHex 8 st.h0 cs
  String.ofList cs

def sha256Hex (ba : ByteArray) : String :=
  sha256Bytes ba.data

def sha256Str (s : String) : String :=
  sha256Bytes s.toUTF8.data

end MiniRustTy.Checker.Sha256
