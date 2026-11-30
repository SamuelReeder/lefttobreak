# Lean 4 proofs: RustCrypto `ml-kem` arithmetic/encoding ↔ FIPS 203

Target: `RustCrypto/KEMs` at `b26db85a9b44e532a0167333ce34743b6886e22c`. Toolchain: `leanprover/lean4:v4.33.1`. No external dependencies (no Mathlib).

```bash
cd workspaces/rustcrypto-ml-kem-diff/proof
PATH=/home/sreeder/.elan/bin:$PATH lake build     # 0 warnings, 0 sorry
```

Files: `Spec.lean` (FIPS 203 math), `RustModel.lean` (hand translation of the Rust), `Proofs.lean` (theorems plus a `#print axioms` line for each).

## Results

**No counterexamples to the FIPS 203 properties were found.** Every theorem below is machine-checked. Each one depends only on `propext`, `Classical.choice` and `Quot.sound` (some use a subset). No proof uses `sorryAx`, `Lean.ofReduceBool` (no `native_decide` or `bv_decide`) or a custom axiom.

| # | Theorem (`Proofs.*`) | Statement |
|---|---|---|
| 1 | `compress_eq_spec`, `compress_mlkem`, `compress_no_overflow`, `compress_lt` | For **all `d ≤ 11`** (so d ∈ {1,4,5,10,11} is covered) and all `x < q`: Rust `compress` = `⌈2^d·x/q⌋ mod 2^d`. The `u64` intermediate is exact for **every** `u16` input. |
| 2 | `decompress_eq_spec`, `decompress_no_overflow` | For all `1 ≤ d ≤ 11` and `y < 2^d`: Rust `decompress` = `⌈q·y/2^d⌋`, and the result is `< q`. The `u32` intermediate is exact for every `u16` input. |
| 3 | `byteDecode12_eq_spec`, `byteEncode12_eq_spec`, `decode_encode`, `encode_decode_iff`, `encode_decode_rejects`, `encode_bijection`, `ekCheck_iff`, `spec_modulusCheck_iff` | Rust decode/encode = FIPS `ByteDecode_12`/`ByteEncode_12`. Roundtrip holds on canonical pairs. The re-encode check passes **iff** both 12-bit fields are `< q`, and every non-canonical group is rejected. Encode is a bijection from canonical pairs onto accepted groups. The whole-`t_hat` check (`pke.rs:253`) accepts iff every group is canonical. |
| 4 | `smallReduce_canonical`, `smallReduce_no_underflow`, `barrettReduce_correct`, `barrettReduce_no_overflow`, `barrettReduce_boundary_counterexample`, `elem_ops_correct` | module-lattice `Field` for q=3329. `small_reduce` gives `x mod q` for `x < 2q` and never underflows. `barrett_reduce` gives `x mod q` for all `x ≤ 23 419 514`; its `u64` product never overflows for any `u32`. `Elem` add/sub/neg/mul give canonical, exact results, with no `u16`/`u32` overflow. |
| 5 | `montgomeryReduce_correct`, `fqmulConst_correct`, `barrettReduce16_correct`, `canonicalize_correct`, `mAdd_mSub_correct`, `accPartials_bound`, `ntt_butterfly_bound`, `invntt_butterfly_bound`, `wrap16_eq_bitvec` | `montgomery.rs`. For `\|a\| < q·2^15`, `montgomery_reduce` returns a value in `(-q,q)` with `a = r·2^16 + t·q` exactly. `fqmul_const` = `montgomery_reduce(a·b)` for any `i16` `a` and centred constant `b`. i16 `barrett_reduce` lands in `[-1664,1664]` and is `≡ a`, for **all** `i16`. `canonicalize` maps `[-q,q)` → `[0,q)` and is `≡`. K≤4 accumulation stays `< 8(q-1)² < q·2^15`. The NTT/INTT butterfly bounds hold (`< 8q < 2^15`). |

### Observations (not vulnerabilities)
* **`barrett_reduce` (module-lattice) has a tight precondition.** It is exact only up to `x ≤ 23 419 514`. At `x = 23 419 515` it returns `q`, a non-canonical value (`barrettReduce_boundary_counterexample`). In `ml-kem` the only caller is `Elem::mul`, which receives products of two canonical elements (`≤ 3328² = 11 075 584`), and `Elem::mul` itself is used only in tests (NTT arithmetic goes through `montgomery.rs`). It is not reachable with bad inputs, but the function has no doc comment stating the bound. Another `define_field!` user with a different `q` would need its own check.
* **Compress for non-canonical inputs.** Compress differs from the spec for some `x ≥ q` (e.g. d=10, x=8737). Every caller passes canonical values, so this is out of domain.
* **`DecryptionKey::from_bytes` does no modulus check.** Through `small_reduce` it reduces non-canonical 12-bit `s_hat` coefficients mod q. FIPS 203 §7.3 does not require a modulus check on `dk_PKE`, and the value mod q is identical, so this is benign. The differential lane should still expect `dk.to_bytes()` to normalise such inputs.
* **The Rust `i16` Barrett relies on wrapping.** `t.wrapping_mul(Q)` overflows `i16` for real inputs (`|t·q|` up to 33 290). The final `wrapping_sub` restores the exact value, as the source comment claims. This is proved in `barrettReduce16_correct`.

## TCB / Assumptions

| Lean model (`RustModel.lean`) | Rust source @ `b26db85` | Fidelity notes |
|---|---|---|
| `trunc64to16`, `trunc32to16`, `trunc128to16` | `module-lattice/src/truncate.rs:17-19` (instances :24, :25, :28) | `(x & MAX) as u16` |
| `Q`, `QL`, `QLL`, `BARRETT_SHIFT`, `BARRETT_MULTIPLIER` | `module-lattice/src/algebra.rs:65-72`; instantiated by `ml-kem/src/algebra.rs:16` | constants checked by `decide` (24, 5039) |
| `smallReduce` | `module-lattice/src/algebra.rs:74-77` | `ct_select` semantics taken from ctutils 0.4.8 `ct_select.rs:28-31`; constant-time behaviour **not** modelled |
| `barrettReduce` | `module-lattice/src/algebra.rs:79-85` | u64 ops are `UInt64` (wrapping) |
| `elemNeg`, `elemAdd`, `elemSub`, `elemMul` | `module-lattice/src/algebra.rs:134-136, 142-144, 150-152, 158-163` | non-wrapping `+ - *` modelled as wrapping and proved not to wrap |
| `POW2_HALF`, `MASK`, `DIV_SHIFT`, `DIV_MUL`, `Q_HALF` | `ml-kem/src/compress.rs:18-22, 39` | DIV_MUL = 5160669 by `decide` |
| `compressProd`, `compress` | `ml-kem/src/compress.rs:38-45` | |
| `decompressSum`, `decompress` | `ml-kem/src/compress.rs:48-53` | |
| `fromLeBytes3`, `leByte`, `mask12`, `decodeCoeff`, `byteDecode12` | `module-lattice/src/encoding.rs:115-143` (D=12) | `u128` = `BitVec 128`. `from_le_bytes`/`to_le_bytes` = standard LE semantics. Chunking (ValueStep=2, ByteStep=3, `encoding.rs:27,44-45`) is modelled as one 3-byte group |
| `byteEncode12` | `module-lattice/src/encoding.rs:91-111` (D=12) | same |
| `ekCheck` | `ml-kem/src/pke.rs:222-255` (check at :253), via `param.rs:110-116`, `encapsulation_key.rs:32-36`, `decapsulation_key.rs:67` | the vector is modelled as a list of 3-byte groups. Flatten/unflatten (`encoding.rs:80-86`) is assumed to be plain concatenation |
| `wrap16`, `QI`, `QINV` | `ml-kem/src/algebra/montgomery.rs:9,12` | `wrap16` proved = `BitVec.ofInt 16 _ .toInt` (`wrap16_eq_bitvec`). Signed `>> k` = floor division. Plain `i16`/`i32` `+ - *` are unbounded in the model and proved to stay in range |
| `montgomeryReduce` | `montgomery.rs:88-91` | |
| `mulhi`, `qinvMultiple`, `fqmulConst` | `montgomery.rs:105-107, 110-112, 117-119` | `\|b\| ≤ 1664` assumed for constants (they come from `centered`, `montgomery.rs:29-35`). The table *values* are not re-derived |
| `V`, `barrettReduce16` | `montgomery.rs:125-130` | |
| `and16`, `canonicalize`, `signed` | `montgomery.rs:138-142, 160-162` | `black_box` is ignored (semantically the identity) |
| `mAdd`, `mSub` | `montgomery.rs:145-149, 152-156` | |
| `accPartials` | `montgomery.rs:279-292` | per-lane sum over K ≤ 4 terms; `debug_assert!(K ≤ 4)` at :274 is assumed |
| (butterflies) | `montgomery.rs:166-178, 201-213` | per-lane bounds only. Loop/index structure, zeta table contents and NTT *functional* correctness are **not** proved |

| Layer | Status |
|---|---|
| Spec fidelity (`Spec.lean`) | Hand-written from FIPS 203 §2.3, Eq. 4.7/4.8, Alg. 5/6, §7.2. `ByteEncode/Decode_12` are stated arithmetically (LE bit-field extraction), not via bit arrays |
| Rust → Lean translation | **Hand-translated**, with no Aeneas/hax extraction. No differential test against compiled Rust was run (`rustc`/`cargo` are not available in this environment). The repo's own KATs (`compress.rs:143-191`, `montgomery.rs` tests) exercise the same formulas |
| Compiler / hardware | Assumed (rustc codegen, two's-complement, release-mode wrapping = debug-mode no-panic is proved where relevant) |
| Constant-time | Out of scope |
| Proof kernel | Lean 4.33.1 kernel; tactics `omega`, `simp`, `decide`. No `native_decide`/`bv_decide` |
