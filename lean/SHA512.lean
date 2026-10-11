-- SPDX-License-Identifier: GPL-3.0-or-later
import SHA512TablesX
import SHA512TablesA
/-!
# SHA-512 (NIST FIPS 180-4) — executable specification on own inductive types

Prelude only: no Mathlib, no Std, no byte-array type, no UInt64. Words and bytes are
own structures over `Nat`. Bitwise AND/XOR are byte-table lookups
(`ByteTables`) using only shift/mod/mul/add, because `Nat.land`/`Nat.xor`
carry `a core logical postulate` through `Nat.bitwise` and would fail the zero-postulate gate.
No pattern-match arm is a catch-all `_` over several constructors (those
import `a core logical postulate` via the matcher); every arm names its constructors.
-/

namespace SHA512

/-- A byte: intended `v < 256` (`Byte.wf`). -/
structure Byte where
  v : Nat

/-- A 64-bit word: intended `v < 2^64` (`W64.wf`). -/
structure W64 where
  v : Nat

def Byte.wf (b : Byte) : Prop := b.v < 256
def W64.wf (w : W64) : Prop := w.v < 18446744073709551616

instance : DecidableEq Byte := fun a b =>
  if h : a.v = b.v then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg Byte.v e))

instance : DecidableEq W64 := fun a b =>
  if h : a.v = b.v then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg W64.v e))

def M64 : Nat := 18446744073709551616
def mask64 : Nat := 18446744073709551615

/-- Byte XOR via table lookup: entry (a,b) at bit offset 8*(a*256+b). -/
def xorB (a b : Nat) : Nat := (ByteTables.TX >>> (8 * (a * 256 + b))) % 256
/-- Byte AND via table lookup. -/
def andB (a b : Nat) : Nat := (ByteTables.TA >>> (8 * (a * 256 + b))) % 256

def xor64n (a b : Nat) : Nat :=
  xorB (a % 256) (b % 256)
  + 256 * (xorB ((a >>> 8) % 256) ((b >>> 8) % 256)
  + 256 * (xorB ((a >>> 16) % 256) ((b >>> 16) % 256)
  + 256 * (xorB ((a >>> 24) % 256) ((b >>> 24) % 256)
  + 256 * (xorB ((a >>> 32) % 256) ((b >>> 32) % 256)
  + 256 * (xorB ((a >>> 40) % 256) ((b >>> 40) % 256)
  + 256 * (xorB ((a >>> 48) % 256) ((b >>> 48) % 256)
  + 256 * xorB ((a >>> 56) % 256) ((b >>> 56) % 256)))))))

def and64n (a b : Nat) : Nat :=
  andB (a % 256) (b % 256)
  + 256 * (andB ((a >>> 8) % 256) ((b >>> 8) % 256)
  + 256 * (andB ((a >>> 16) % 256) ((b >>> 16) % 256)
  + 256 * (andB ((a >>> 24) % 256) ((b >>> 24) % 256)
  + 256 * (andB ((a >>> 32) % 256) ((b >>> 32) % 256)
  + 256 * (andB ((a >>> 40) % 256) ((b >>> 40) % 256)
  + 256 * (andB ((a >>> 48) % 256) ((b >>> 48) % 256)
  + 256 * andB ((a >>> 56) % 256) ((b >>> 56) % 256)))))))

namespace W64
def xor (a b : W64) : W64 := ⟨xor64n a.v b.v⟩
def and (a b : W64) : W64 := ⟨and64n a.v b.v⟩
/-- Bitwise complement of a well-formed word. -/
def not (a : W64) : W64 := ⟨mask64 - a.v⟩
/-- Addition modulo 2^64 (FIPS 180-4 §3.2). -/
def add (a b : W64) : W64 := ⟨(a.v + b.v) % M64⟩
/-- Rotate right by `n` (0 < n < 64): the two parts are bit-disjoint for well-formed words. -/
def rotr (x : W64) (n : Nat) : W64 := ⟨(x.v >>> n) + ((x.v <<< (64 - n)) % M64)⟩
/-- Logical shift right. -/
def shr (x : W64) (n : Nat) : W64 := ⟨x.v >>> n⟩
def zero : W64 := ⟨0⟩
end W64

/-! ## FIPS 180-4 §4.1.3 functions -/
def Ch (x y z : W64) : W64 := W64.xor (W64.and x y) (W64.and (W64.not x) z)
def Maj (x y z : W64) : W64 := W64.xor (W64.xor (W64.and x y) (W64.and x z)) (W64.and y z)
def Sigma0 (x : W64) : W64 := W64.xor (W64.xor (W64.rotr x 28) (W64.rotr x 34)) (W64.rotr x 39)
def Sigma1 (x : W64) : W64 := W64.xor (W64.xor (W64.rotr x 14) (W64.rotr x 18)) (W64.rotr x 41)
def sigma0 (x : W64) : W64 := W64.xor (W64.xor (W64.rotr x 1) (W64.rotr x 8)) (W64.shr x 7)
def sigma1 (x : W64) : W64 := W64.xor (W64.xor (W64.rotr x 19) (W64.rotr x 61)) (W64.shr x 6)

/-- The eight working variables / hash state (FIPS 180-4 §6.4). -/
structure State where
  a : W64
  b : W64
  c : W64
  d : W64
  e : W64
  f : W64
  g : W64
  h : W64

instance : DecidableEq State := fun s t =>
  if h : s.a = t.a ∧ s.b = t.b ∧ s.c = t.c ∧ s.d = t.d ∧ s.e = t.e ∧ s.f = t.f ∧ s.g = t.g ∧ s.h = t.h then
    isTrue (by
      cases s; cases t
      cases h with | intro h1 h => cases h with | intro h2 h => cases h with | intro h3 h =>
      cases h with | intro h4 h => cases h with | intro h5 h => cases h with | intro h6 h =>
      cases h with | intro h7 h8 =>
      cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; rfl)
  else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

/-- A 1024-bit message block as sixteen 64-bit words, big-endian order w0..w15. -/
structure Block where
  w0 : W64
  w1 : W64
  w2 : W64
  w3 : W64
  w4 : W64
  w5 : W64
  w6 : W64
  w7 : W64
  w8 : W64
  w9 : W64
  w10 : W64
  w11 : W64
  w12 : W64
  w13 : W64
  w14 : W64
  w15 : W64

/-- Round constants as words. -/
def mkWords : List Nat → List W64
  | [] => []
  | n :: ns => ⟨n⟩ :: mkWords ns

def K : List W64 := mkWords SHA512Consts.K512

def H0 : State :=
  ⟨⟨0x6a09e667f3bcc908⟩, ⟨0xbb67ae8584caa73b⟩, ⟨0x3c6ef372fe94f82b⟩, ⟨0xa54ff53a5f1d36f1⟩,
   ⟨0x510e527fade682d1⟩, ⟨0x9b05688c2b3e6c1f⟩, ⟨0x1f83d9abfb41bd6b⟩, ⟨0x5be0cd19137e2179⟩⟩

/-- `H0` agrees with the first-principles derivation in `SHA512Consts.H512`. -/
def H0words : List W64 := [H0.a, H0.b, H0.c, H0.d, H0.e, H0.f, H0.g, H0.h]

/-! ## Message schedule (FIPS 180-4 §6.4.2 step 1) -/
def nth : List W64 → Nat → W64
  | [], _ => W64.zero
  | x :: _, 0 => x
  | _ :: xs, i+1 => nth xs i

/-- Expand the schedule, kept reversed (head = most recent word). -/
def expandRev (rev : List W64) : Nat → List W64
  | 0 => rev
  | n+1 => expandRev (W64.add (W64.add (sigma1 (nth rev 1)) (nth rev 6))
                               (W64.add (sigma0 (nth rev 14)) (nth rev 15)) :: rev) n

def blockWordsRev (b : Block) : List W64 :=
  [b.w15, b.w14, b.w13, b.w12, b.w11, b.w10, b.w9, b.w8, b.w7, b.w6, b.w5, b.w4, b.w3, b.w2, b.w1, b.w0]

/-- The 80-word schedule W0..W79. -/
def schedule (b : Block) : List W64 := (expandRev (blockWordsRev b) 64).reverse

/-! ## Compression (FIPS 180-4 §6.4.2 steps 2-4) -/
def round (s : State) (k w : W64) : State :=
  let T1 := W64.add (W64.add (W64.add (W64.add s.h (Sigma1 s.e)) (Ch s.e s.f s.g)) k) w
  let T2 := W64.add (Sigma0 s.a) (Maj s.a s.b s.c)
  ⟨W64.add T1 T2, s.a, s.b, s.c, W64.add s.d T1, s.e, s.f, s.g⟩

def rounds : State → List W64 → List W64 → State
  | s, k :: ks, w :: ws => rounds (round s k w) ks ws
  | s, [], _ => s
  | s, _ :: _, [] => s

def addState (h s : State) : State :=
  ⟨W64.add h.a s.a, W64.add h.b s.b, W64.add h.c s.c, W64.add h.d s.d,
   W64.add h.e s.e, W64.add h.f s.f, W64.add h.g s.g, W64.add h.h s.h⟩

/-- One compression: `H(i) = compress H(i-1) M(i)`. -/
def compress (h : State) (b : Block) : State := addState h (rounds h K (schedule b))

/-- Left fold of a block-step function over a block list; the step is a parameter so the one-step
unfolding lemma is checked by the kernel with an opaque step (see docs/LEAN_GATE_CONVENTIONS.md rule 5). -/
def foldBlocks (f : State → Block → State) : List Block → State → State
  | [], s => s
  | b :: bs, s => foldBlocks f bs (f s b)

/-- Merkle–Damgård chaining of `compress` over the message blocks. -/
def hashBlocks (bs : List Block) (s : State) : State := foldBlocks compress bs s

/-! ## Padding and parsing (FIPS 180-4 §5.1.2, §5.2.2) -/
def zeros : Nat → List Byte
  | 0 => []
  | n+1 => ⟨0⟩ :: zeros n

/-- 128-bit big-endian length field. -/
def be128 (n : Nat) : List Byte :=
  [⟨(n >>> 120) % 256⟩, ⟨(n >>> 112) % 256⟩, ⟨(n >>> 104) % 256⟩, ⟨(n >>> 96) % 256⟩,
   ⟨(n >>> 88) % 256⟩, ⟨(n >>> 80) % 256⟩, ⟨(n >>> 72) % 256⟩, ⟨(n >>> 64) % 256⟩,
   ⟨(n >>> 56) % 256⟩, ⟨(n >>> 48) % 256⟩, ⟨(n >>> 40) % 256⟩, ⟨(n >>> 32) % 256⟩,
   ⟨(n >>> 24) % 256⟩, ⟨(n >>> 16) % 256⟩, ⟨(n >>> 8) % 256⟩, ⟨n % 256⟩]

/-- Number of zero bytes after the 0x80 byte so that the padded length is a multiple of 128. -/
def padZeroCount (len : Nat) : Nat := (239 - len % 128) % 128

def padMessage (m : List Byte) : List Byte :=
  m ++ (⟨0x80⟩ :: zeros (padZeroCount m.length)) ++ be128 (8 * m.length)

/-- Eight big-endian bytes to a word; short inputs yield zero and the empty remainder. -/
def word8 : List Byte → W64 × List Byte
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      (⟨b0.v * 72057594037927936 + b1.v * 281474976710656 + b2.v * 1099511627776 + b3.v * 4294967296
        + b4.v * 16777216 + b5.v * 65536 + b6.v * 256 + b7.v⟩, rest)
  | [] => (W64.zero, [])
  | [_] => (W64.zero, [])
  | [_, _] => (W64.zero, [])
  | [_, _, _] => (W64.zero, [])
  | [_, _, _, _] => (W64.zero, [])
  | [_, _, _, _, _] => (W64.zero, [])
  | [_, _, _, _, _, _] => (W64.zero, [])
  | [_, _, _, _, _, _, _] => (W64.zero, [])

def toBlock (l : List Byte) : Block :=
  let p0 := word8 l
  let p1 := word8 p0.2
  let p2 := word8 p1.2
  let p3 := word8 p2.2
  let p4 := word8 p3.2
  let p5 := word8 p4.2
  let p6 := word8 p5.2
  let p7 := word8 p6.2
  let p8 := word8 p7.2
  let p9 := word8 p8.2
  let p10 := word8 p9.2
  let p11 := word8 p10.2
  let p12 := word8 p11.2
  let p13 := word8 p12.2
  let p14 := word8 p13.2
  let p15 := word8 p14.2
  ⟨p0.1, p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1, p8.1, p9.1, p10.1, p11.1, p12.1, p13.1, p14.1, p15.1⟩

def takeN : Nat → List Byte → List Byte
  | 0, _ => []
  | _+1, [] => []
  | n+1, x :: xs => x :: takeN n xs

def dropN : Nat → List Byte → List Byte
  | 0, l => l
  | _+1, [] => []
  | n+1, _ :: xs => dropN n xs

/-- Split a padded message into 128-byte blocks; `fuel` bounds the recursion. -/
def blocksAux : Nat → List Byte → List Block
  | 0, _ => []
  | _+1, [] => []
  | n+1, b :: bs => toBlock (takeN 128 (b :: bs)) :: blocksAux n (dropN 128 (b :: bs))

def blocks (l : List Byte) : List Block := blocksAux (l.length / 128 + 1) l

/-! ## Digest serialization -/
def w64ToBytes (w : W64) : List Byte :=
  [⟨(w.v >>> 56) % 256⟩, ⟨(w.v >>> 48) % 256⟩, ⟨(w.v >>> 40) % 256⟩, ⟨(w.v >>> 32) % 256⟩,
   ⟨(w.v >>> 24) % 256⟩, ⟨(w.v >>> 16) % 256⟩, ⟨(w.v >>> 8) % 256⟩, ⟨w.v % 256⟩]

def stateToBytes (s : State) : List Byte :=
  w64ToBytes s.a ++ w64ToBytes s.b ++ w64ToBytes s.c ++ w64ToBytes s.d ++
  w64ToBytes s.e ++ w64ToBytes s.f ++ w64ToBytes s.g ++ w64ToBytes s.h

/-- SHA-512 of a byte message (FIPS 180-4 §6.4). -/
def sha512 (m : List Byte) : List Byte := stateToBytes (hashBlocks (blocks (padMessage m)) H0)

/-- Bytes from a list of naturals (display/test helper; well-formed iff each < 256). -/
def bytesOf : List Nat → List Byte
  | [] => []
  | n :: ns => ⟨n⟩ :: bytesOf ns

end SHA512
