# rust-miniscript timelock-mixing detector — differential conformance test

Target: `rust-bitcoin/rust-miniscript` @ `adf262b349c2837d6e3368c3e057568710c442c8` (miniscript 13.0.0), feature `compiler`.

Claim under test: "the timelock-mixing detector rejects all policies combining incompatible height-based and time-based locks".

**Result: not disproved.** No false negatives in 1,617,721 concrete policies, 318,540 type-correct miniscripts (Segwitv0 and Tap), 118,140 compile attempts, or 159,684 script encode/decode round-trips. Every false positive has an unsatisfiable subtree.

## Reproduce

```
cd proofs/rust-miniscript/differential
CARGO_TARGET_DIR=<any> cargo run --release            # defaults: fuzz_n=1000000 ms_n=1000000 seed=0x5eed1234
CARGO_TARGET_DIR=<any> cargo run --release -- <fuzz_n> <ms_n> <seed>
```
Exits non-zero if any false negative, unexplained false positive, or API/oracle mismatch occurs. Runtime is about 36 s.

## Oracle (does not use `TimelockInfo`)
- Satisfactions are enumerated as follows: `and` takes the product, `or` takes any one child, `thresh k` takes every k-subset (enumerated directly), `UNSAT` has none, and `pk`/`TRIVIAL` give the empty lock set. For miniscript: `and_v`/`and_b` take the product, `andor(a,b,c)` = (a×b) ∪ c, `or_*` take the union, `thresh` takes k-subsets, wrappers pass through, `0` has none, and `1`/keys/hashes/multi give the empty lock set.
- A satisfaction is a Conflict if it contains (CLTV height and CLTV time) or (CSV height and CSV time). Locks are classified from the raw consensus u32: CLTV `n < 500000000` means height. CSV bit 22 set means time, otherwise height.
- There are two implementations: literal leaf-index sets, and the same enumeration taken modulo lock class (16-bit set of 4-bit masks). They were cross-checked on 1,023,665 policies with ≤16 leaves, and they agreed every time.

## Corpora
- **E1**: depth ≤2, arity ≤3, ordered children, 1-child And/Or/Thresh included. 25 leaves: pk, UNSAT, TRIVIAL, after{1,100,499999999,500000000,1700000000,0x7fffffff}, older{1,10,0xffff,0x400001,0x40ffff,4194305,0x400000,0x10000,0x410000,0x7fffffff,0x3fffff,0x800001}, plus the invalid values after{0,0x80000000} and older{0,0x80000001} (rejected at construction; 32,572 skipped). Segwitv0 and Tap compile on every binary tree. 80,725 trees.
- **E2**: depth ≤3, arity ≤2, ordered children, alphabet {pk, after(100), after(5e8), older(10), older(0x400001), UNSAT}. 113,568 trees, compiling 1 in 7.
- **E3**: depth ≤3, arity ≤3, top-level children as multisets, alphabet {after(100), after(5e8), older(10), older(0x400001)}. 456,000 trees.
- **F**: 1,000,000 seeded random policies, depth ≤5, n-ary And/Or/Thresh with arity ≤5. Lock values are random (CSV values include arbitrary extra bits with bit 31 clear). Compile runs on 1 in 20.
- **M**: 1,000,000 random miniscript strings (half Segwitv0, half Tap), parsed with `from_str_insane`. On those that type-check, the harness compares `has_mixed_timelocks()`, `validate(CONSENSUS with allow_mixed_time_locks=false)`, `from_str` (SANE), and Segwitv0 `encode`→`decode_consensus` / `decode` (SANE).

## Comparisons per concrete policy
`check_timelocks()` is compared against the oracle. The harness also checks `is_valid()` against `check_timelocks()` and `Policy::from_str(display)` against `check_timelocks()` (binary trees only). `compile::<Segwitv0>()` and `compile::<Tap>()` are checked for (a) Ok on a conflicting policy, (b) a `HeightTimelockCombination` error without detection, and (c) a compiled miniscript whose oracle or `has_mixed_timelocks` disagree.

## Full output (summary section)
```
=== rust-miniscript timelock-mixing differential (rev adf262b3) ===
args: fuzz_n=1000000 ms_n=1000000 seed=0x5eed1234  elapsed=36.028572038s
--- counters ---
E1.trees                                                         80725
E2.trees                                                         113568
E3.trees                                                         456000
F.trees                                                          1000000
FP.ms_seg.unsat_subtree                                          671
FP.ms_tap.unsat_subtree                                          662
FP.policy_check_timelocks.unsat_subtree                          90538
compile.seg.attempted                                            59070
compile.seg.ok                                                   6571
compile.seg.rejected_HeightTimelockCombination                   12102
compile.seg.rejected_other                                       40397
compile.tap.attempted                                            59070
compile.tap.ok                                                   10738
compile.tap.rejected_HeightTimelockCombination                   12102
compile.tap.rejected_other                                       36230
edge_syntax.cases                                                25
ms.seg.attempted                                                 500000
ms.seg.compared                                                  159684
ms.seg.oracle_conflict                                           10440
ms.seg.oracle_no_conflict                                        149244
ms.seg.parse_or_type_fail                                        340316
ms.tap.attempted                                                 500000
ms.tap.compared                                                  158856
ms.tap.oracle_conflict                                           10118
ms.tap.oracle_no_conflict                                        148738
ms.tap.parse_or_type_fail                                        341144
policy.agree                                                     1527183
policy.compared                                                  1617721
policy.from_str.ok                                               468603
policy.from_str.rejected_mixing                                  155246
policy.leafset_oracle_crosschecked                               1023665
policy.oracle_conflict                                           861178
policy.oracle_no_conflict                                        756543
policy.skipped_invalid_leaf_or_thresh                            32572
script.seg.roundtrip_attempted                                   159684
--- summary ---
FALSE NEGATIVES (would disprove claim): 0
FALSE POSITIVES total: 91871  (unexplained by unsat subtree: 0)
API/oracle mismatches: 0
--- examples (shortest up to 3 per bucket) ---
[FP.ms_seg.unsat_subtree]
    and_v(v:older(1),and_v(v:older(4194305),0))
    and_v(v:older(55211269),and_v(v:older(1),0))
    and_v(v:older(10),and_v(v:older(4194305),0))
[FP.ms_tap.unsat_subtree]
    and_v(v:older(4220591),and_v(v:older(1),0))
    and_v(v:after(1),and_v(v:after(767277487),0))
    and_v(v:0,and_v(v:after(1),after(500000000)))
[FP.policy_check_timelocks.unsat_subtree]
    and(UNSATISFIABLE,older(1),older(4194305))
    and(UNSATISFIABLE,older(1),older(4259839))
    and(UNSATISFIABLE,older(1),older(4194305))
```

## String parser edge syntax and degenerate structures
```
--- string parser edge syntax ---
  after(0)               policy: ERR absolute locktimes in Miniscript have a minimum value of 1 ms_insane: ERR
  after(1)               policy: after consensus=1 class=height                ms_insane: ok
  after(499999999)       policy: after consensus=499999999 class=height        ms_insane: ok
  after(500000000)       policy: after consensus=500000000 class=time          ms_insane: ok
  after(2147483647)      policy: after consensus=2147483647 class=time         ms_insane: ok
  after(2147483648)      policy: ERR absolute locktimes in Miniscript have a maximum value of 0x7fffffff; got 0x80000000 ms_insane: ERR
  after(4294967295)      policy: ERR absolute locktimes in Miniscript have a maximum value of 0x7fffffff; got 0xffffffff ms_insane: ERR
  after(0500000000)      policy: ERR numbers must start with 1-9, not 0        ms_insane: ERR
  after(+500000000)      policy: ERR numbers must start with 1-9, not +        ms_insane: ERR
  after( 500000000)      policy: ERR numbers must start with 1-9, not          ms_insane: ERR
  after(5e8)             policy: ERR invalid digit found in string             ms_insane: ERR
  after(0x1dcd6500)      policy: ERR numbers must start with 1-9, not 0        ms_insane: ERR
  after(-1)              policy: ERR numbers must start with 1-9, not -        ms_insane: ERR
  older(0)               policy: ERR relative locktimes in Miniscript have a minimum value of 1 ms_insane: ERR
  older(1)               policy: older consensus=0x1 class=height              ms_insane: ok
  older(65535)           policy: older consensus=0xffff class=height           ms_insane: ok
  older(65536)           policy: older consensus=0x10000 class=height          ms_insane: ok
  older(4194304)         policy: older consensus=0x400000 class=time           ms_insane: ok
  older(4194305)         policy: older consensus=0x400001 class=time           ms_insane: ok
  older(4259839)         policy: older consensus=0x40ffff class=time           ms_insane: ok
  older(2147483647)      policy: older consensus=0x7fffffff class=time         ms_insane: ok
  older(2147483648)      policy: ERR locktime value 2147483648 is not a valid BIP68 relative locktime ms_insane: ERR
  older(0x400001)        policy: ERR numbers must start with 1-9, not 0        ms_insane: ERR
  older(04194305)        policy: ERR numbers must start with 1-9, not 0        ms_insane: ERR
  older(+4194305)        policy: ERR numbers must start with 1-9, not +        ms_insane: ERR
  and(after(100),after(500000000))                             => rejected: Cannot lift policies that have a heightlock and timelock combination
  and(older(10),older(4194305))                                => rejected: Cannot lift policies that have a heightlock and timelock combination
  thresh(2,after(100),after(500000000),pk(K))                  => rejected: Cannot lift policies that have a heightlock and timelock combination
  thresh(1,after(100),after(500000000))                        => ACCEPTED
  or(after(100),after(500000000))                              => ACCEPTED
  and(after(100),older(4194305))                               => ACCEPTED
  and(after(499999999),after(500000000))                       => rejected: Cannot lift policies that have a heightlock and timelock combination
  and(older(65535),older(4194304))                             => rejected: Cannot lift policies that have a heightlock and timelock combination
  and(older(65536),older(4194305))                             => rejected: Cannot lift policies that have a heightlock and timelock combination
--- degenerate concrete structures (API-constructed) ---
  And([and(h,t)]) 1-child      check_timelocks=Err(Cannot lift policies that have a heightlock and timelock combination)
  Or([and(h,t)]) 1-child       check_timelocks=Err(Cannot lift policies that have a heightlock and timelock combination)
  And([h]) 1-child             check_timelocks=Ok
  And([h,t,h]) 3-child         check_timelocks=Err(Cannot lift policies that have a heightlock and timelock combination)
  Or([h,t,h]) 3-child          check_timelocks=Ok
  And([]) 0-child              check_timelocks=Ok
  Or([]) 0-child               check_timelocks=Ok
  Thresh(1,[h,t])              check_timelocks=Ok
  Thresh(2,[h,t])              check_timelocks=Err(Cannot lift policies that have a heightlock and timelock combination)
  Thresh(2,[h,h,t])            check_timelocks=Err(Cannot lift policies that have a heightlock and timelock combination)
  Thresh(3,[h,h,t])            check_timelocks=Err(Cannot lift policies that have a heightlock and timelock combination)
  Thresh(1,[and(h,t)]) n=1     check_timelocks=Err(Cannot lift policies that have a heightlock and timelock combination)
  Threshold::<_,0>::new(0,[h]) => false
  Threshold::<_,0>::new(2,[h]) => false
```

## Why there are no false negatives (code reading, consistent with the data)
`combine_threshold(k, ..)` with k>1 sets `contains_combination` whenever any child's height flag and another child's time flag (of the same kind) are both set. The check folds pairwise against the union of earlier children, so it is symmetric. Child flags are the OR over *every* satisfaction of that child, and `contains_combination` propagates upward through every combinator. For k ≥ 2, any two children can be satisfied together, so a cross-child conflict in the oracle always sets the flags, and an intra-child conflict always propagates. The detector therefore over-approximates the oracle. The approximation is exact when every subtree is satisfiable.

False positives occur only when a subtree is unsatisfiable: `UNSATISFIABLE`, miniscript `0`, or anything forced through one. The flags still count the dead branch. Minimal examples: `and(UNSATISFIABLE,older(1),older(4194305))` and `and_v(v:older(1),and_v(v:older(4194305),0))`. Out of 91,871 FPs, 0 had no unsat subtree.

Single-child and k-boundary cases work correctly. `And([x])`, `Or([x])`, and `Thresh(1,[x])` propagate the child's `contains_combination`. `Thresh(1,..)` and `Or` with n children never flag across children. `Thresh(k=n)` and `Thresh(2..n)` flag. `And([])` and `Or([])` (constructible only through the API) return Ok. `Threshold::new` rejects k=0 and k>n.

Lock classification agrees with consensus at every boundary: after 499999999→height and 500000000→time; older 0xffff/0x10000→height and 0x400000/0x400001/0x40ffff/0x7fffffff→time. Extra CSV bits are accepted by `RelLockTime` whenever bit 31 is clear, and they never change the class. BIP112 compares only the type flag, which the detector also uses. The string parser rejects leading zeros, `+`, whitespace, hex, and exponents, so different spellings of the same lock value cannot occur.

## Call sites of the detector
- `extra_props.rs` `combine_and`/`combine_or`/`combine_threshold`: type propagation for and_v, and_b, andor, or_b/c/d/i, thresh, and the wrappers.
- `Miniscript::has_mixed_timelocks` (`analyzable.rs:45`) is used by:
  - `validate_non_top_level` (`miniscript/mod.rs:399`) when `!allow_mixed_time_locks`. That function is reached from `Miniscript::from_str` (Ctx::SANE), `from_str_with_validation_params`, `decode` (SANE), and `decode_with_validation_params`. It is **not** reached from `from_ast`, `from_tree`, `from_str_insane`, or `decode_consensus` (CONSENSUS allows mixing by design).
  - `lift_check` (`policy/mod.rs:102`).
- `Policy::check_timelocks` (`concrete.rs:818`) is used by `is_valid` (→ `compile`, `compile_tr`, `compile_tr_native`, `compile_tr_private_experimental`, `compile_to_descriptor`), `Policy::from_str` (`concrete.rs:1012`), and `Concrete::lift` (`policy/mod.rs:197`).
