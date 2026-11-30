# Lean 4 proofs: RustCrypto `ml-dsa` arithmetic, hints & encoding ↔ FIPS 204

Target: `RustCrypto/signatures` (`ml-dsa`) at `c361a24d2360fc07ba6b5107fbf5aa94c5251442` and `module-lattice 0.2.4`.
Toolchain: `leanprover/lean4:v4.33.1`. Zero external dependencies (no Mathlib).

```bash
cd workspaces/rustcrypto-ml-dsa-encoding/proof
PATH=/home/sreeder/.elan/bin:$PATH lake build     # 0 warnings, 0 sorry (~11.6s clean)
```

Files: `Spec.lean` (FIPS 204 Algorithms 20, 21, 35–40), `RustModel.lean` (hand-translated Rust model using the `Option` monad for debug-panic freedom), `Proofs.lean` (32 exported theorems + `#print axioms` for every theorem).

## Results

**No counterexamples to the FIPS 204 properties were found.** All **32** exported theorems are machine-checked by the Lean 4.33.1 kernel with **0 warnings, 0 `sorry`, and 0 custom axioms**. Every `#print axioms` output uses strictly `[propext, Classical.choice, Quot.sound]` (or `[propext, Quot.sound]`): no `sorryAx`, no `Lean.ofReduceBool` (no `native_decide` or `bv_decide`).

| Group | Theorems (`Proofs.*`) | Count | Statement |
|---|---|---:|---|
| 1 — `Power2Round` (Alg 35) | `power2round_eq_spec`, `power2round_spec_bounds_and_reconstruct`, `rust_power2round_correct` | 3 | For all `r < Q = 8,380,417`, Rust `power2round` never panics/overflows, matches FIPS 204 Alg 35, satisfies `0 ≤ r₁ ≤ 1023 ≤ 1024`, `-4096 < r₀ ≤ 4096`, and reconstructs `(r₁ · 2¹³ + r₀) % Q = r`. |
| 2 — `Decompose`, `HighBits`, `LowBits` (Algs 36–38) | `decompose_44_eq_spec`, `decompose_65_87_eq_spec`, `highBits_44_eq_spec`, `lowBits_44_eq_spec`, `highBits_65_87_eq_spec`, `lowBits_65_87_eq_spec`, `decompose_44_bounds_and_reconstruct`, `decompose_65_87_bounds_and_reconstruct`, `decompose_44_edge_case`, `decompose_65_87_edge_case`, `rust_decompose_44_correct`, `rust_decompose_65_87_correct` | 12 | For both `γ₂ = (q-1)/88 = 95,232` (ML-DSA-44) and `γ₂ = (q-1)/32 = 261,888` (ML-DSA-65/87) and all `r < Q`, Rust `decompose` / `high_bits` / `low_bits` (including Barrett reduction and constant-time division `ct_div` with 48-bit multipliers `1,477,838,210` and `537,395,713`) never overflow/panic, match FIPS 204 Algs 36–38, handle the `r - r₀ = q - 1` wrap-around edge case (`r ∈ [Q - γ₂, Q)` → `(0, r)`), satisfy exact range bounds (`r₁ < 44` / `r₁ < 16`, `|r₀| ≤ γ₂`), and satisfy `(r₁ · 2γ₂ + r₀) % Q = r`. |
| 3 — `MakeHint`, `UseHint` (Algs 39–40) | `makeHint_44_eq_spec`, `makeHint_65_87_eq_spec`, `useHint_44_eq_spec`, `useHint_65_87_eq_spec`, `useHint_makeHint_44_spec`, `useHint_makeHint_65_87_spec`, `rust_useHint_makeHint_44`, `rust_useHint_makeHint_65_87` | 8 | Rust `make_hint` and `use_hint` never overflow/panic and match FIPS 204 Algs 39–40 for all `z, r < Q`. Proves the fundamental FIPS 204 hint-reconstruction identity `UseHint(MakeHint(z, r), r) = HighBits(r + z)` for all `‖z‖∞ ≤ γ₂`, at both the mathematical spec level and the compiled Rust model level for ML-DSA-44 and ML-DSA-65/87. |
| 4 — `HintBitPack`, `HintBitUnpack` (Algs 20–21) | `bitPack_eq_spec`, `bitUnpack_bitPack`, `bitUnpack_rejects_decreasing_cuts`, `bitUnpack_rejects_oversized_cut`, `bitUnpack_rejects_nonzero_padding`, `bitUnpack_rejects_nonincreasing_indices`, `bitPack_bitUnpack`, `hint_bijection_all_fips204_params`, `hint_canonical_all_fips204_params` | 9 | Rust `Hint::bit_pack` matches FIPS 204 Alg 20 identically for `weight ≤ ω < 256`. Proves full **canonical bijection / non-malleability**: `bit_unpack(bit_pack(h)) = some h` (left inverse) AND whenever `bit_unpack(y) = some h` on any byte array `y`, `h` is well-formed, `weight ≤ ω`, and `bit_pack(h)` reproduces `y` byte-for-byte on `[0, ω + K)` (right inverse — no two distinct byte encodings decode to the same hint). Explicitly proves strict `none` rejection for all 4 malformed classes (decreasing cuts, oversized cuts `> ω`, non-zero trailing padding, and duplicate/non-increasing indices within any polynomial), instantiated across all 3 FIPS 204 parameter sets `(K, ω) ∈ [(4, 80), (6, 55), (8, 75)]`. |

## TCB / Assumptions

| Lean model (`RustModel.lean`) | Rust source @ `c361a24d` / `module-lattice 0.2.4` | Fidelity notes |
|---|---|---|
| `add32`, `sub32`, `div32`, `rem32`, `shr32`, `mul64`, `sub64`, `shr64` | Rust checked debug arithmetic (`+`, `-`, `*`, `/`, `%`, `>>`) | Modelled in `Option Nat` (`none` = debug panic); `= some v` proves panic freedom and release-build equivalence |
| `wrappingSub64`, `trunc32`, `trunc8` | `u64::wrapping_sub`, `Truncate::truncate`, `as u32` / `as u8` | Exact `% 2^64`, `% 2^32`, `% 2^8` semantics |
| `ctSelect` | `ctutils 0.4.8` `CtSelect::ct_select(&self, other, choice)` | Functional semantics only (both operands evaluated before selection); constant-time timing is **not** modelled |
| `Q`, `smallReduce`, `elemAdd`, `elemSub` | `ml-dsa/src/algebra.rs:9`; `module-lattice/src/algebra.rs:74-77, 139-153` | `define_field!(BaseField, u32, u64, u128, 8_380_417)` |
| `barrettShift`, `barrettMultiplier`, `barrettReduce` | `ml-dsa/src/algebra.rs:45-64` | Exact constants verified in kernel (`SHIFT = 28, 36, 38`, `MULTIPLIER = 32768, 360800, 524800`) |
| `ctDivShift`, `ctDivMultiplier`, `ctDiv` | `ml-dsa/src/algebra.rs:86-111` | `CT_DIV_SHIFT = 48`, `CT_DIV_MULTIPLIER = 1477838210` (ML-DSA-44) and `537395713` (ML-DSA-65/87) |
| `modPlusMinus`, `decompose`, `power2round`, `highBits`, `lowBits` | `ml-dsa/src/algebra.rs:120-135, 148-156, 177-196` | Direct translation; both `TwoGamma2` values from `ml-dsa/src/lib.rs:214-215, 234-235, 252-253` |
| `makeHint`, `useHint` | `ml-dsa/src/hint.rs:14-44` | Direct translation including `r0Positive` and `ct_select` on both `r1Inc` and `r1Dec` |
| `bitPack`, `bitUnpack`, `hintParams` | `ml-dsa/src/hint.rs:109-161`, `ml-dsa/src/param.rs:408-410`, `ml-dsa/src/lib.rs:210-256` | Fixed-length arrays modelled as total functions `Nat → Nat` / `Nat → Nat → Bool`; `split_hint` splits `y[0..ω]` and `y[ω..ω+K]` |

| Layer | Status |
|---|---|
| Spec fidelity (`Spec.lean`) | Hand-written from FIPS 204 §2.3, Table 1, Algorithms 20, 21, and 35–40 |
| Rust → Lean translation | **Hand-translated** (no Aeneas/`hax` extraction), paired with live compiled Rust differential conformance tests against `libcrux-ml-dsa` in `workspaces/rustcrypto-ml-dsa-encoding/harness/diff/` |
| Compiler / hardware | Assumed (`rustc`/LLVM codegen, two's-complement x86_64) |
| Constant-time | Out of scope (functional equivalence only) |
| Proof kernel | Lean 4.33.1 standard kernel (`[propext, Classical.choice, Quot.sound]`); zero external deps, no `native_decide`/`bv_decide`/`ofReduceBool` |
