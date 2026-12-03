# Miniscript type-system soundness

Target `rust-bitcoin/rust-miniscript` at `adf262b349c2837d6e3368c3e057568710c442c8`. Row `miniscript-type-soundness`: *B/V/K/W type rules guarantee every well-typed Miniscript compiles to a sound, non-malleable Bitcoin Script.*

**Result: proved, under the stated assumptions.** The disproof attempt found no exploitable issue (see *Upstream discrepancies*). Lean 4.33.1 checks the proof with 98 public theorems, core library only, 0 warnings, 0 `sorry`, and axioms limited to `[propext, Classical.choice, Quot.sound]`.

## Main theorems (`TypeSystem/`)

| Theorem | Statement |
|---|---|
| `correctness_sound` (`Combinators`) | `typeOf φ = some t → Sound E φ t.corr`. Every successful execution consumes a witness of the shape given by `t.corr` (base B/V/K/W, input z/o/n, unit u). Every satisfaction implies the lifted policy `Sem`. If `d` is claimed, a dissatisfaction built only from public data exists. |
| `miniscript_sound` | For a B-typed script, `exec E φ W = some [v]` with `v` truthy implies `Sem E (· ∈ W) φ`. |
| `type_sanity` | Every reachable type satisfies the `debug_assert`s of upstream's `Type::sanity_checks`. |
| `malleability_sound` (`MallComb`) | If `typeOf φ = some t`, `t.mall = .nonMalleable d s` and `WfMall φ`, then `MallSound E φ t.corr.base d s`. **s**: no satisfaction exists without signatures. **f**: no dissatisfaction exists. **e**: the dissatisfaction is unique. **m**: every satisfaction can be canonicalised, for a key subset, to one that is the only satisfaction for those keys. |
| `miniscript_type_soundness` | The conjunction of the three results above. |

## Model (`Script.lean`, `Types.lean`)

- `Types.lean` transcribes `types/{correctness,malleability,mod}.rs` field by field, including `andBDissat`'s guard fall-through and the `threshold` fold of commit 7d10760.
- `exec` gives a compositional opcode semantics:
  - stack elements are byte lists;
  - `CastToBool` and 4-byte `CScriptNum` decoding are exact;
  - MINIMALIF, NULLFAIL and NULLDUMMY are flags;
  - signatures, hashes and timelocks are oracles in `Env`.
- `EnvC` is used for correctness. It assumes valid signatures and keys are truthy, and that 32-byte non-preimages exist.
- `EnvM` is used for malleability. It adds the following assumptions:
  - MINIMALIF, NULLFAIL and NULLDUMMY are all on (Segwit v0 / Tapscript policy);
  - signatures are unique per key, and both `hash_inj` and `hash160_inj` hold;
  - signatures and keys are at most 520 bytes.
- `WfMall φ` requires distinct keys and `thresh` k < 2^24.

## Rust differential test (`type_differential/`)

The test closes over every type that `rust-miniscript` reaches. It applies each wrapper and combinator, and `thresh` with 1 to 3 children, against an independent BIP-379 reference table. It covers both `Segwitv0` and `Tap`, with debug assertions on.

```
TOTAL applications=14378209 mismatches=0 panics=0 roundtrip_fail=0 conservative_dupif_u(tap)=2
```

Reproduce with `cd type_differential && cargo run --release` (about 70 s).

## Upstream discrepancies (none exploitable)

- `d:X` is never `u` upstream. BIP-379 marks it `u` in Tapscript. This is conservative: the differential counts 2 Tap applications where the reference says `u` and upstream does not, both on the safe side.
- Malleable types drop s/f/e. This is harmless, because the `m` property is monotone.
- Non-malleability needs distinct keys. BIP-379 assumes this, and the SANE `ExtParams` enforce it. `WfMall` makes it explicit.
- `RawPkH` dissatisfaction needs the key (upstream "FIXME check with sipa"). The proof models `pk_h` with a known key.
- Without MINIMALIF, `d:`/`j:` can push a non-canonical zero. This is why `EnvM` requires MINIMALIF.

## Build

```
lake build          # builds Timelock and TypeSystem
```
