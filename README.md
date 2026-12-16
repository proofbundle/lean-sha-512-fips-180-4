# SHA-512 in Lean 4, closed by kernel computation against FIPS 180-4

SHA-512 as specified in FIPS 180-4, implemented in Lean 4 (v4.34.0) with no Mathlib dependency. Every result in this repository is a theorem checked by the Lean kernel.

## Result

All 200 audited declarations depend on no axioms: [`records/SHA512Audit.out`](records/SHA512Audit.out), produced by `lean/SHA512Audit.lean`.

The source gate ([`records/GATE.out`](records/GATE.out)) finds zero occurrences of `axiom`, `admit`, `sorry`, `native_decide`, `propext`, `funext`, `Classical`, `Quot.sound`, `omega`, `simp`, `linarith`, `ring` and `import Mathlib` anywhere in `lean/`, and every file elaborates in under 20 seconds. Verdict: `GATE: PASS build_ok=True`. The only edit to that record replaces the build machine's directory with `<repository root>`.

## Library

`SHA512`, `SHA512Arith`, `SHA512Theorems` — the hash function, its 64-bit word arithmetic, and the structural theorems. `SHA512TablesA`, `SHA512TablesX` — round tables.

`SHA512KAT` — known-answer theorems against the NIST CAVP byte-oriented vectors.

`SHA512Hostile`, `SHA512HostilePad`, `SHA512HostilePad112`, `SHA512HostilePad128` — adversarial theorems: each malformed padding construction, including an incorrect delimiter byte, is proved to produce a digest unequal to the CAVP reference at the 111-, 112- and 128-byte padding boundaries.

`SHA512Audit` — prints the axiom dependencies of every declaration.

## Ground truth

`ground-truths/` holds NIST FIPS 180-4, RFC 6234 and the NIST SHA byte test vector archive, with their SHA-256 digests in `SOURCES.sha256`.

## Build

```
lake build
```

Toolchain is pinned in `lean-toolchain`.

## Dates

Files carry their original dates of 11 October 2026. `MANIFEST.tsv` lists SHA-256, SHA3-384 and BLAKE3 for every file; `MANIFEST.tsv.ots` is an OpenTimestamps proof over it.

## License

GPL-3.0-or-later.

ProofBundle
