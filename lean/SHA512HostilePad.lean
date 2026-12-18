-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from SHA512KAT.provenance.json; do not edit.
import SHA512
import SHA512KAT

namespace SHA512.Hostile
open SHA512 SHA512.KAT

/-! ## Bad padding: each deviation from FIPS 180-4 §5.1.2 changes the digest (exact-value failure) -/
/-- Padding without the 0x80 delimiter byte. -/
def padNoDelimiter (m : List Byte) : List Byte := m ++ zeros (padZeroCount m.length + 1) ++ be128 (8 * m.length)
/-- Padding with the bit-length field little-endian. -/
def le128 (n : Nat) : List Byte := (be128 n).reverse
def padLittleEndianLength (m : List Byte) : List Byte := m ++ (⟨0x80⟩ :: zeros (padZeroCount m.length)) ++ le128 (8 * m.length)
/-- Padding that encodes the byte length instead of the bit length. -/
def padByteLength (m : List Byte) : List Byte := m ++ (⟨0x80⟩ :: zeros (padZeroCount m.length)) ++ be128 m.length
/-- Padding with the delimiter 0x01 instead of 0x80. -/
def padWrongDelimiter (m : List Byte) : List Byte := m ++ (⟨0x01⟩ :: zeros (padZeroCount m.length)) ++ be128 (8 * m.length)
def hashWith (pad : List Byte → List Byte) (m : List Byte) : List Byte := stateToBytes (hashBlocks (blocks (pad m)) H0)

theorem padNoDelimiter_111 : hashWith padNoDelimiter msg_cavp_len888 ≠ md_cavp_len888 := by decide +kernel
theorem padLittleEndianLength_111 : hashWith padLittleEndianLength msg_cavp_len888 ≠ md_cavp_len888 := by decide +kernel
theorem padByteLength_111 : hashWith padByteLength msg_cavp_len888 ≠ md_cavp_len888 := by decide +kernel
theorem padWrongDelimiter_111 : hashWith padWrongDelimiter msg_cavp_len888 ≠ md_cavp_len888 := by decide +kernel

end SHA512.Hostile
