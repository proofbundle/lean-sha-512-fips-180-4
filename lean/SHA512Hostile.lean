-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from SHA512KAT.provenance.json; do not edit.
import SHA512
import SHA512KAT

namespace SHA512.Hostile
open SHA512 SHA512.KAT

/-! ## Boundary block counts: 111 bytes -> 1 block, 112 -> 2, 127 -> 2, 128 -> 2 (the two-block overflow) -/
theorem blocks_111 : (blocks (padMessage msg_cavp_len888)).length = 1 := by decide +kernel
theorem blocks_112 : (blocks (padMessage msg_cavp_len896)).length = 2 := by decide +kernel
theorem blocks_127 : (blocks (padMessage msg_cavp_len1016)).length = 2 := by decide +kernel
theorem blocks_128 : (blocks (padMessage msg_cavp_len1024)).length = 2 := by decide +kernel
theorem padded_len_111 : (padMessage msg_cavp_len888).length = 128 := by decide +kernel
theorem padded_len_112 : (padMessage msg_cavp_len896).length = 256 := by decide +kernel
theorem padded_len_128 : (padMessage msg_cavp_len1024).length = 256 := by decide +kernel

/-! ## Truncation: dropping the last byte changes the digest -/
theorem truncate_111 : sha512 (takeN 110 msg_cavp_len888) ≠ md_cavp_len888 := by decide +kernel
theorem truncate_112 : sha512 (takeN 111 msg_cavp_len896) ≠ md_cavp_len896 := by decide +kernel
theorem truncate_128 : sha512 (takeN 127 msg_cavp_len1024) ≠ md_cavp_len1024 := by decide +kernel

/-! ## Single-bit flip in the first byte changes the digest -/
def flipFirstBit : List Byte → List Byte
  | [] => []
  | b :: bs => ⟨(b.v + 128) % 256⟩ :: bs
theorem bitflip_111 : sha512 (flipFirstBit msg_cavp_len888) ≠ md_cavp_len888 := by decide +kernel
theorem bitflip_128 : sha512 (flipFirstBit msg_cavp_len1024) ≠ md_cavp_len1024 := by decide +kernel

/-! ## Two-block overflow: for 112 and 128 bytes the second block is pure padding -/
/-- 112 bytes: the delimiter and 15 zeros complete the first block; the second block is 112 zeros and the length. -/
theorem overflow_112_first_block : takeN 128 (padMessage msg_cavp_len896) = msg_cavp_len896 ++ (⟨0x80⟩ :: zeros 15) := by decide +kernel
theorem overflow_112_second_block : dropN 128 (padMessage msg_cavp_len896) = zeros 112 ++ be128 896 := by decide +kernel
/-- The 128-byte message occupies exactly the first block: the first block of its padding is the message itself. -/
theorem overflow_128_first_block : takeN 128 (padMessage msg_cavp_len1024) = msg_cavp_len1024 := by decide +kernel
theorem overflow_128_second_block : dropN 128 (padMessage msg_cavp_len1024) = ⟨0x80⟩ :: zeros 111 ++ be128 1024 := by decide +kernel

end SHA512.Hostile
