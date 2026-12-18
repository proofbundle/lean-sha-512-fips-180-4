-- SPDX-License-Identifier: Apache-2.0 OR MIT
import SHA512
import SHA512Arith
/-!
# SHA-512 structural theorems (FIPS 180-4), induction-only proofs
-/

namespace SHA512
open SHA512.Arith

/-! ## Constants -/

/-- There are exactly 80 round constants (FIPS 180-4 §4.2.3). -/
theorem K_length : K.length = 80 := rfl

/-- The hard-coded initial hash value equals the first-principles derivation (FIPS 180-4 §5.3.5). -/
theorem H0_eq_derived : H0words = mkWords SHA512Consts.H512 := rfl

/-! ## Schedule and state sizes -/

theorem expandRev_length : ∀ (n : Nat) (rev : List W64), (expandRev rev n).length = rev.length + n := by
  intro n
  induction n with
  | zero => intro rev; rfl
  | succ n ih => intro rev; rw [expandRev, ih, List.length_cons, Nat.succ_add, Nat.add_succ]

theorem blockWordsRev_length (b : Block) : (blockWordsRev b).length = 16 := rfl

/-- The message schedule has exactly 80 words for every block (FIPS 180-4 §6.4.2 step 1); by induction on
the expansion count (a direct `rfl` would unfold the schedule symbolically and blow up). -/
theorem schedule_length (b : Block) : (schedule b).length = 80 := by
  unfold schedule
  rw [length_reverse', expandRev_length, blockWordsRev_length]

/-- The serialized state is exactly 64 bytes (512 bits). -/
theorem stateToBytes_length (s : State) : (stateToBytes s).length = 64 := rfl

/-- `sha512` always produces 64 bytes. -/
theorem sha512_length (m : List Byte) : (sha512 m).length = 64 := stateToBytes_length _

/-! ## Chaining associativity (Merkle–Damgård) -/

theorem foldBlocks_nil (f : State → Block → State) (s : State) : foldBlocks f [] s = s := rfl
theorem foldBlocks_cons (f : State → Block → State) (b : Block) (bs : List Block) (s : State) :
    foldBlocks f (b :: bs) s = foldBlocks f bs (f s b) := rfl

theorem foldBlocks_append (f : State → Block → State) : ∀ (l1 l2 : List Block) (s : State),
    foldBlocks f (l1 ++ l2) s = foldBlocks f l2 (foldBlocks f l1 s) := by
  intro l1
  induction l1 with
  | nil => intro l2 s; rw [List.nil_append, foldBlocks_nil]
  | cons b bs ih => intro l2 s; rw [List.cons_append, foldBlocks_cons, foldBlocks_cons]; exact ih l2 (f s b)

theorem hashBlocks_nil (s : State) : hashBlocks [] s = s := rfl
theorem hashBlocks_cons (b : Block) (bs : List Block) (s : State) :
    hashBlocks (b :: bs) s = hashBlocks bs (compress s b) := foldBlocks_cons compress b bs s

/-- Hashing a concatenation of block lists chains the compression function. -/
theorem hashBlocks_append (l1 l2 : List Block) (s : State) :
    hashBlocks (l1 ++ l2) s = hashBlocks l2 (hashBlocks l1 s) := foldBlocks_append compress l1 l2 s

/-! ## Padding length arithmetic (FIPS 180-4 §5.1.2) -/

theorem zeros_length : ∀ n, (zeros n).length = n := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [zeros]; rw [List.length_cons, ih]

theorem be128_length (n : Nat) : (be128 n).length = 16 := rfl

theorem padZeroCount_lt (len : Nat) : padZeroCount len < 128 :=
  Nat.mod_lt _ (by decide +kernel)

/-- `len % 128 + padZeroCount len` is either 111 or 239: with the delimiter byte and the
16-byte length field this is 128 or 256, one or two blocks of padding tail. -/
theorem padZeroCount_sum (len : Nat) :
    len % 128 + padZeroCount len = 111 ∨ len % 128 + padZeroCount len = 239 := by
  have hr : len % 128 < 128 := Nat.mod_lt _ (by decide +kernel)
  -- case on r = len % 128 by bounded decision
  have key : ∀ r, r < 128 → (r + (239 - r) % 128 = 111 ∨ r + (239 - r) % 128 = 239) := by
    decide +kernel
  exact key (len % 128) hr

/-- The padded message length is a multiple of 128 bytes. -/
theorem padMessage_length_mod (m : List Byte) : (padMessage m).length % 128 = 0 := by
  unfold padMessage
  rw [length_append', length_append', List.length_cons, zeros_length, be128_length]
  have h := padZeroCount_sum m.length
  have e : m.length + (padZeroCount m.length + 1) + 16 = m.length + (padZeroCount m.length + 17) := by
    rw [Nat.add_assoc]
  rw [e, add_mod_left']
  cases h with
  | inl h111 =>
    have : m.length % 128 + (padZeroCount m.length + 17) = 128 := by rw [← Nat.add_assoc, h111]
    rw [this]
  | inr h239 =>
    have : m.length % 128 + (padZeroCount m.length + 17) = 256 := by rw [← Nat.add_assoc, h239]
    rw [this]

theorem padMessage_length (m : List Byte) :
    (padMessage m).length = m.length + (padZeroCount m.length + 17) := by
  unfold padMessage
  rw [length_append', length_append', List.length_cons, zeros_length, be128_length, Nat.add_assoc]

end SHA512
