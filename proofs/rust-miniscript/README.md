# Miniscript timelock-mixing detector

Target `rust-bitcoin/rust-miniscript` at `adf262b349c2837d6e3368c3e057568710c442c8` (miniscript 13.0.0). Row `miniscript-timelock-mixing`: *the timelock-mixing detector rejects all policies combining incompatible height-based and time-based locks.*

**Result: proved.** For every concrete policy and every Miniscript AST, if some satisfaction uses both a height lock and a time lock of the same family (CSV/CSV or CLTV/CLTV), the detector sets `contains_combination`. The converse also holds for well-formed inputs, so the detector is exact. Lean 4.33.1 checks this with 64 public theorems, core library only, 0 warnings, and axioms limited to `[propext, Classical.choice, Quot.sound]`. A Rust differential test against the real crate found no counterexample in about 2.1M inputs.

## Results

| Theorem | Statement |
|---|---|
| `completeness` (A) | `∀ p S, Sat p S → Conflict S → rejects p = true`, for **every** policy, with no well-formedness assumption. This is the ledger claim. |
| `exactness` (B) | `WF p → rejects p = true → ∃ S, Sat p S ∧ Conflict S`. Every rejection is caused by a real conflicting satisfaction. |
| `flags_eq_leaves`, `flag_iff_sat` (C) | Each of the four `*_with_*` flags is true exactly when a leaf of that kind occurs in `p`. Under `WF`, that is the same as occurring in some satisfaction. |
| `ms_completeness`, `ms_exactness`, `ms_rejects_iff` (D) | A and B for the Miniscript `Terminal` fold in `extra_props.rs`, via `msInfo_eq` and `tsat_iff`, a semantics-preserving translation to policies. |
| `combineThreshold_eq` / `_perm` / `_le_one_cc` / `_ge_two` (E) | Closed form of the fold. The result does not depend on the order of children. With `k ≤ 1` the result never flags a mix across children, and every `k ≥ 2` gives the same result. |
| `abs_exclusive`/`abs_exhaustive`, `rel_exclusive`/`rel_exhaustive`, `relIsTime_iff_testBit` | Every `u32` CLTV value is exactly one of height (`< 500000000`) or time. Every enabled CSV value is exactly one of height or time, decided by bit 22. |
| `upstream_combine_threshold`, `upstream_check_timelocks`, … (F) | The upstream unit tests (`extra_props.rs::combine_threshold`, `concrete.rs::check_timelocks`) and boundary cases, checked by kernel `decide`. |

**Semantics.** `Sat p S` means some satisfaction of `p` uses exactly the timelock leaves `S`. It is defined independently of `TimelockInfo`. `and` concatenates one satisfaction of each child. `or` takes one child. `thresh k` takes **exactly** `k` children, as Script enforces with `<k> OP_EQUAL`. `UNSATISFIABLE` and Miniscript `0` have no satisfaction. Dissatisfactions are canonical and lock-free: by induction over the fragments, every `d` fragment has a dissatisfaction that satisfies no timelock.

**Well-formedness (`WF`/`TWF`).** The input has no `UNSATISFIABLE` or `0` leaf, every `or` has at least one child, and every `thresh` has `1 ≤ k ≤ n`. Each condition is needed. `cex_unsat`, `cex_ms_false`, `cex_k_gt_n` and `cex_k_zero` are Lean witnesses where dropping that condition gives a rejection with no conflicting satisfaction. In all four the detector rejects too much, never too little. `Threshold::new` upstream already enforces `1 ≤ k ≤ n`.

**`cex_at_least_k`.** Under "at least k" semantics, `thresh(1, after(10), after(500000000))` would be accepted although a satisfaction of both children mixes locks. This does not break the claim: an extra child is never *required*, and Miniscript `thresh` enforces exactly-k. The theorem documents why the semantics has to be exactly-k.

## Rust differential test (`differential/`)

This is an independent brute-force oracle that enumerates satisfaction leaf-sets and does not use `TimelockInfo`. It is compared against `Policy::check_timelocks`, `is_valid`, `Policy::from_str`, `compile::<Segwitv0|Tap>`, `Miniscript::has_mixed_timelocks`, `validate`, `Miniscript::from_str` (SANE) and the Segwitv0 encode/decode round-trip. The corpus is 650,293 policies enumerated exhaustively at depth ≤3, 1,000,000 random policies (depth ≤5, arity ≤5) and 1,000,000 random miniscript strings, of which 318,540 type-check.

```
FALSE NEGATIVES (would disprove claim): 0
FALSE POSITIVES total: 91871  (unexplained by unsat subtree: 0)
API/oracle mismatches: 0
```

Reproduce with `cd differential && cargo run --release` (about 36 s, seed `0x5eed1234`). It exits non-zero on any false negative or unexplained mismatch. Details are in [`differential/RESULTS.md`](differential/RESULTS.md).

## TCB and model correspondence

The Rust-to-Lean translation is manual. Line numbers refer to the pinned revision.

| Lean | Rust |
|---|---|
| `TimelockInfo`, `step`, `combineThreshold`, `combineAnd`, `combineOr` (`Basic.lean`) | `TimelockInfo`, `combine_threshold` fold body, `combine_and`/`combine_or` — `src/miniscript/types/extra_props.rs:14–85` |
| `absIsHeight`/`absIsTime`, `relIsHeight`/`relIsTime` | `absolute::LockTime::is_block_height/time`, `Sequence::is_height_locked/time_locked` (rust-bitcoin 0.32). They are used by `ExtData::after/older` at `extra_props.rs:455–500` |
| `Policy`, `policyInfo` (`Policy.lean`) | `Policy::timelock_info` — `src/policy/concrete.rs:833–870`. `Or` weights are dropped because they do not affect timelocks |
| `Terminal`, `msInfo` (`Miniscript.lean`) | per-fragment `timelock_info` in `extra_props.rs:500–945`: wrappers pass the child's info through; `and_v`/`and_b` use `combine_and`; `or_b/c/d/i` use `combine_or`; `andor` uses `combine_or(combine_and(a,b),c)`; `thresh` uses `combine_threshold(k, ..)` |

The detector is enforced through `check_timelocks`, which `Policy::from_str`, `is_valid` (and so every `compile*`) and `lift` call. Lift also goes through `has_mixed_timelocks`, as does `Miniscript::validate` when `allow_mixed_time_locks = false`, which covers the SANE `from_str` and `decode`. The consensus-level constructors (`from_ast`, `from_str_insane`, `decode_consensus`) skip it on purpose.

## Build

```
lake build          # Lean 4.33.1, no dependencies
```
