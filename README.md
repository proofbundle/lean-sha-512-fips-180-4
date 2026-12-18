# SHA-512 in Lean 4

SHA-512 (FIPS 180-4) written in Lean 4 (v4.34.0) without Mathlib.

## What is proved

85 theorems:

- 7 known-answer theorems (`lean/SHA512KAT.lean`): the digests of NIST `SHA512ShortMsg.rsp` at message lengths 0, 888, 896, 1016 and 1024 bits, and of RFC 6234 TEST1 and TEST2_2.
- 28 theorems about malformed input (`lean/SHA512Hostile.lean`, `lean/SHA512HostilePad.lean`, `lean/SHA512HostilePad112.lean`, `lean/SHA512HostilePad128.lean`). Padding without the 0x80 byte, with 0x01 in its place, with a little-endian length or with a byte length gives a digest different from the reference at 111, 112 and 128 bytes. Dropping the last byte, or flipping the first bit, changes the digest. Block counts and the second padding block are stated at the one-block/two-block boundary.
- 19 structural theorems (`lean/SHA512Theorems.lean`): 80 round constants, 80 schedule words, a 64-byte digest for every message, a padded length that is a multiple of 128 for every message, and hashing over concatenated block lists.
- 31 arithmetic lemmas on natural numbers (`lean/SHA512Arith.lean`).

## What is not proved

That `sha512` equals FIPS 180-4 for every input. The known-answer theorems cover the inputs listed above.

## Axiom audit

`records/SHA512Audit.out` (11 October 2026) is the output of `lean/SHA512Audit.lean`: 200 declarations, each `does not depend on any axioms`.

`records/GATE.out` is a source scan from the same day. It counts zero occurrences of `axiom`, `admit`, `sorry`, `native_decide`, `propext`, `funext`, `Classical`, `Quot.sound`, `omega`, `simp`, `linarith`, `ring` and `import Mathlib` in `lean/`, and records each file's check time, all under 20 seconds. Two edits were made to that record: the build machine's directory is replaced with `<repository root>`, and a note about a lock on that machine is removed.

Those runs were on the sources at commit `b300e63`. Later commits change comments and README text only.

## Ground truth

`ground-truths/` holds FIPS 180-4, RFC 6234 and the NIST SHA byte test vectors, with their SHA-256 digests in `SOURCES.sha256`. Files headed "Generated" in `lean/` were written by scripts that are not in this repository; the theorems check their values.

## Build

```
lake build
```

## License

Apache-2.0 OR MIT, at your choice; the texts are in `LICENSE-APACHE` and `LICENSE-MIT`. The documents in `ground-truths/` are published by NIST and the IETF, keep their publishers' terms, and are not covered by this license.
