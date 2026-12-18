-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from SHA512KAT.provenance.json; do not edit.
import SHA512
import SHA512KAT
import SHA512HostilePad

namespace SHA512.Hostile
open SHA512 SHA512.KAT

/-! ## Bad padding on the 128-byte boundary message (two blocks each) -/
theorem padNoDelimiter_128 : hashWith padNoDelimiter msg_cavp_len1024 ≠ md_cavp_len1024 := by decide +kernel
theorem padLittleEndianLength_128 : hashWith padLittleEndianLength msg_cavp_len1024 ≠ md_cavp_len1024 := by decide +kernel
theorem padByteLength_128 : hashWith padByteLength msg_cavp_len1024 ≠ md_cavp_len1024 := by decide +kernel
theorem padWrongDelimiter_128 : hashWith padWrongDelimiter msg_cavp_len1024 ≠ md_cavp_len1024 := by decide +kernel

end SHA512.Hostile
