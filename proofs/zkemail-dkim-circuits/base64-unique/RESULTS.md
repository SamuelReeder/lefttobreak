# zkemail-base64-unique — Base64Decode(32) / Base64Lookup

Target: zk-email-verify `066c8742a5e60519597697e579333b703ffa6ad2`,
`packages/circuits/lib/base64.circom` (`Base64Decode`, `Base64Lookup`), as instantiated in
`email-verifier.circom:130-131` (`Base64Decode(32)` on the 44-char `bh=` value). circom 2.2.2, circomlib 2.0.5.

Row claim: *"Base64 decoding & padding constraints admit a unique canonical witness per decoded byte string."*

## Verdict: **DISPROOF** (claim false) — **not exploitable**

* **Output determinism: PROVED.** For fixed `in[44]`, `out[32]` and every one of the 3,817 non-`inv`
  wires are uniquely determined (Z3, raw R1CS, D1).
* **Full-witness uniqueness: FALSE.** Each `IsZero.inv` wire whose argument is 0 is free. For an accepted input
  with `m` chars in `{'+','/','='}`, there are exactly `p^m` witnesses. Every canonical 32-byte `bh` ends in `'='`,
  so `m ≥ 1` for every honest EmailVerifier proof. Replayed: `logs/replay.log` C5.
* **Canonicality / injectivity: FALSE.** The accepted `in` alphabet is exactly the 64 base64 chars plus `'='`
  (Z3, Q1/Q3/D2a). `'='` decodes as 0 at any position. `out` fixes only `table(in_j)` for j<42 and
  `table(in_42)>>2` (D4). So the number of accepted inputs per output is exactly

  `N(out) = 2^z · (4 + [out[31] & 0xF == 0]) · 65  ≥ 260`, where `z = #{ j < 42 : table(in_j) = 0 }`

  (the factor 2 is `'A'`/`'='`, the factor 4 or 5 is the 2 dropped low bits of char 42 (plus `'='` when the high
  nibble is 0), and 65 is the fully ignored char 43). For `out = 0^32` that gives `2^42·5·65 ≈ 1.43e15`.
* **Minimal concrete counterexample** (raw R1CS, 0/4301 constraints violated each, `logs/replay.log`):
  `out = sha256("") = e3b0c442…7852b855` is produced by
  `47DEQpj8HBSa+/TImW+5JCeuQeRkm5NMpJWZG3hSuFU=` (canonical) **and** `…hSuFUA`, `…hSuFU/`, `…hSuFX=`, etc.
  (replayed: all 65 char-43 values, char 42 ∈ {U,V,W,X}. Here N = 4·65 = 260 since no sextet is 0 and `out[31]&0xF = 5`). `out = 0^32`: `"="*44`, `"A"*44`, `"A"*42+"D/"`, canonical `"A"*43+"="`.
* **Non-byte / huge field elements:** a comparator `LessThan(8)` computes `Num2Bits(9)(in + 256 − k)`. That
  only has a solution when `in + 256 − k ∈ [0,512)` as an integer below p. The intersection of the 6 comparators
  is `in ∈ [p−133, p−1] ∪ [0, 303]`, and inside that window each comparator is an exact signed-integer comparison
  (Q4a–c). Every in-window value outside the 65 chars fails the one-hot `1 === …` constraint. So **no** value ≥ 256,
  no 128–255 value and no "negative"/huge field element is accepted (Q1, Q3: e.g. 256+65, 256+97, 2^64, p−1, p−65,
  p−191, (p+1)/2 all UNSAT). The missing 8-bit range check on `in` is harmless.

## Context (email-verifier.circom) and impact

* `bhBase64 = SelectRegexReveal(maxHeadersLength, 44)(bhReveal, bodyHashIndex)` (l.130), where `bhReveal` comes from
  `BodyHashRegex` (zk-regex `body_hash.json`: `(\r\n|^)dkim-signature:([a-z]+=[^;]+; )+bh=` then public
  `[a-zA-Z0-9+/=]+` then `;`). `SelectRegexReveal` forces `bhReveal[start-1] == 0` and `bhReveal[i] == 0` for
  `i > start+43`. `Base64Lookup` rejects 0 (Q3 `in=0`). Together these mean the 44 chars are exactly the whole
  revealed run, so a `bh` value that is not exactly 44 chars cannot verify (completeness only). This assumes the
  regex reveal is one contiguous run; that is the regex lane's job, not checked here.
* `emailHeader[i]` is range-checked to bytes by `Sha256Bytes` (`lib/sha.circom:26-28`, `Num2Bits(8)` on every
  element). That is irrelevant here anyway, because Base64Lookup already accepts only 65 ASCII values.
* The header bytes, including the 44 `bh` chars, are fixed by `Sha256Bytes` plus RSA verification. D1/D2 show the
  decoded `headerBodyHash` is a deterministic function of those bytes. For every canonical RFC 4648 encoding it
  equals the standard decode (D2 spec = standard repack, `'='` only at the final position, last 2 bits zero).
  Non-canonicality maps **many signed headers to one hash**, never one signed header to several hashes. So the prover
  gains no freedom: the body must still SHA-256 to the bytes the signer committed to.
* A standard DKIM verifier and the circuit disagree only on **non-canonical** signed `bh` values, e.g.
  `…hSuFUA` (Python `b64decode` gives 33 bytes, so a strict verifier fails while the circuit takes the first 32),
  `'='` before the end (`"="*44`: Python raises `Leading padding not allowed`), or nonzero trailing bits
  (`…hSuFX=`, which lenient decoders accept as the same hash). Such a header can only exist if the domain's signer
  produced it, and the circuit's reading then matches the lenient/intended hash. **No exploitable soundness issue,
  so the confidential-findings rule does not apply.** The `inv` freedom feeds no constraint (D1) and is the standard
  circomlib `IsZero` property.
* Completeness gaps (not soundness): `bh` with folding whitespace inside the value (allowed by RFC 6376 §3.5), and
  any `bh` length other than 44.

## Method

* `scripts/r1cs.py` parses the raw iden3 `.r1cs`/`.sym`/`.wtns` binaries itself, with no snarkjs.
  `check()` = `A·w * B·w == C·w mod p` for every constraint.
* `scripts/encode.py` is a sound Z3 (Int) encoding of each raw constraint over GF(p) (field facts only):
  `A·B≡0 ⇒ A≡0 ∨ B≡0`; a product with a proven-boolean single-wire factor becomes an exact `If`; a single-use
  wire `y` in `c·y·A ≡ C` is projected out exactly (`∃y ⇔ A≢0 ∨ C≡0`, so `y` is determined iff `A≢0`).
  Each `e≡0 mod p` is an exact finite disjunction over the possible quotients `k`, with bounds derived from the wire
  domains. Boolean lemmas are proved by Z3 to a fixpoint (484/484). No constraint was dropped (`dropped: 0`).
  Dropping constraints would only weaken hypotheses, so UNSAT results are theorems about the real R1CS. SAT claims
  are replayed concretely.
* `decode_z3.py` decomposes the circuit. Using union-find over the raw constraint/wire graph (wire 0 excluded), it
  finds 11 disjoint components of 391 constraints each, and asserts that component q has exactly `in[4q..4q+3]` and
  `out[3q..3q+2]`. Determinism and spec then hold globally iff they hold per component. (The monolithic two-copy
  query timed out after more than 9 minutes.)
* An attempted independent cross-check with cvc5 QF_FF failed: the PyPI cvc5 1.4.2 build raised
  `cvc5 can't solve field problems since it was not configured with --cocoa`, so it was dropped.

## Checks and outputs

| id | statement (on raw R1CS unless noted) | result |
|---|---|---|
| Q1 | Base64Lookup: accepted ⇒ `in` ∈ 65 chars ∧ `out == table(in)` | unsat ✔ |
| Q2 | each of the 65 chars satisfiable | 65/65 sat ✔ |
| Q3 | 21 probes (0, 44, 46, 60, 62, 64, 91, 96, 123, 255, 256, 321, 353, 303, 304, 2^64, p−1, p−133, p−65, p−191, (p+1)/2) rejected | 21/21 unsat ✔ |
| Q4a-c | comparator layer satisfiable ⇔ signed `in ∈ [−133,303]`; each of 6 comparators = exact signed comparison | ✔ |
| STRUCT | 11 disjoint components with the expected I/O | ✔ |
| D1[q] | two witnesses, same `in` ⇒ equal on all 347 non-inv wires of component q (×11) | 11/11 unsat ✔ |
| D2a | each char accepted and its 6-bit word == `table(char)` (×44) | 44/44 unsat ✔ |
| D2b[q] | `out` == base64 repack of the words (q=10 drops byte 32) (×11) | 11/11 unsat ✔ |
| D4 | (arith) repack injective except `v43` and `v42 & 3`; both free (sat) | 13/13 ✔ |
| replay | C1 65/65 char-43 variants; C2 char-42 U/V/W/X; C3 `'='` anywhere; C5 12 inv mutations stay satisfying; control perturbation violates 1 constraint | ALL OK ✔ |

Totals: lookup 34/34, decode 79/79, replay ALL OK. Compiled `b64decode32.r1cs` sha256
`8556b8dece9a0159543e51b9c7e8298468284cb4fbc4527248549b54ba6b19db` is identical to the shared `zkbuild/b64.r1cs`.
The decode run takes 7:03 wall time with 106 MB RSS.

### Reproduce

```
ZKE=/path/to/zk-email-verify ZKDEPS=/path/to/zkdeps/node_modules PY=/path/to/python-with-z3 \
  proofs/zkemail-dkim-circuits/base64-unique/run.sh
```

(This compiles into `build/`, which is git-ignored, then runs `lookup_z3.py`, `replay.py` and `decode_z3.py`. Full
outputs are in `logs/`. `replay.py` needs `node`.)

**Note on the lane brief:** the `p` literal in the brief (`…548820969710965031410541451178808121`) is not the BN254
scalar field. The `.r1cs` header carries
`p = 21888242871839275222246405745257275088548364400416034343698204186575808495617`, which is used and asserted
in `r1cs.py`.
