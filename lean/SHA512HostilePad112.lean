-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from SHA512KAT.provenance.json; do not edit.
import SHA512
import SHA512KAT
import SHA512HostilePad

namespace SHA512.Hostile
open SHA512 SHA512.KAT

/-! ## Bad padding on the 112-byte boundary message (two blocks each) -/
theorem padNoDelimiter_112 : hashWith padNoDelimiter msg_cavp_len896 ≠ md_cavp_len896 := by decide +kernel
theorem padLittleEndianLength_112 : hashWith padLittleEndianLength msg_cavp_len896 ≠ md_cavp_len896 := by decide +kernel
theorem padByteLength_112 : hashWith padByteLength msg_cavp_len896 ≠ md_cavp_len896 := by decide +kernel
theorem padWrongDelimiter_112 : hashWith padWrongDelimiter msg_cavp_len896 ≠ md_cavp_len896 := by decide +kernel

end SHA512.Hostile
