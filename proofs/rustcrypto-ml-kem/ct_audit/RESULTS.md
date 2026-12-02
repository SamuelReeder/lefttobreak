# RustCrypto `ml-kem` Release Assembly Constant-Time Audit

- **Target:** `rustcrypto-ml-kem / mlkem-constant-time`
- **Upstream repo:** `https://github.com/RustCrypto/KEMs`
- **Pinned commit:** `b26db85a9b44e532a0167333ce34743b6886e22c` (`ml-kem` v0.3.4 + `module-lattice` v0.2.4)
- **Claim:** "No secret-dependent branches or memory accesses in compiled release assembly"
- **Verdict:** **PASS** (42/42 release-assembly CT checks passed across `default-alloc` and `no-std-no-alloc` builds, covering all three parameter sets `MlKem512`, `MlKem768`, `MlKem1024`)

## Toolchain & Reproduction

- Compiler: `rustc 1.93.1 (01f6ddf75 2026-02-11)` (`x86_64-unknown-linux-gnu`)
- Profile: `opt-level = 3`, `debug = 2` (for DWARF source-line attribution)
- Disassembler: `GNU objdump 2.42` (`objdump -d -l --demangle`)

To reproduce from the repository root:

```bash
python3 proofs/rustcrypto-ml-kem/ct_audit/audit_mlkem_asm.py
# Or pass an existing checkout at the pinned commit:
python3 proofs/rustcrypto-ml-kem/ct_audit/audit_mlkem_asm.py --kems-dir <path-to-KEMs>
```

## Summary of Audited Symbols & Checks

Both feature configurations (`default` with `alloc` + `hazmat`, and `--no-default-features` with `hazmat`) were compiled in release mode, executed for ML-KEM-512/768/1024 keygen/encaps/decaps/equality/expanded-key round-trips, and disassembled in full (`80` crypto symbols in `default-alloc`; `81` crypto symbols in `no-std-no-alloc`):

| Check Category | Scope | Result (`default-alloc` / `no-std-no-alloc`) |
|---|---|---|
| Hardware division (`div` / `idiv`) | All crypto symbols (`ml_kem`, `module_lattice`, `ctutils`, `cmov`, `keccak`, `sha3`, `shake`, `sponge_cursor`) | **0 instructions** / **0 instructions** |
| Unexpected conditional jumps (`jcc`) | All `ml-kem`, `module-lattice`, `ctutils`, `cmov` source sites | **0 secret-dependent branches** / **0 secret-dependent branches** |
| `DecapsulationKey::decapsulate` (512/768/1024) | Ciphertext comparison (`ct_eq`) + implicit rejection key select (`ct_select`) | **1 fixed loop counter `jcc` + branchless `cmovne` (x5+)** per parameter set |
| `montgomery::canonicalize` | `[-q, q) -> [0, q)` with `core::hint::black_box` mask barrier | **0 `jcc`, 0 `div`**, straight-line SSE2 `psraw $0xf` + `pand` + `paddw` |
| `BaseField::small_reduce` | `ctutils::{CtLt, CtSelect}` conditional subtraction | **0 `jcc`, 0 `div`** |
| `montgomery::add`, `poly_add`, `poly_sub` | Modular polynomial addition/subtraction | **0 `jcc`, 0 `div`** |
| `montgomery::ntt` & `ntt_inverse` | 7-layer signed `i16` Seiler Montgomery/Barrett NTT | Fixed compile-time loop counters only; **0 `div`** |
| `montgomery::accumulate` & `PreparedNtt::new` | Vector/matrix inner products (`K <= 4`) | Fixed compile-time loop counters only; **0 `div`** |
| `sample_poly_cbd` | SWAR centered binomial sampling (`eta = 2, 3`), no LUT | **1 fixed loop counter `jcc`, 0 `div`**, zero secret indexing |
| `compress` / `decompress` | Barrett-style rational rounding (`u64`/`u32` mul + shift) | Fixed 256-coeff loop counters only; **0 `div`** |
| `byte_encode` / `byte_decode` | Bit-packing (`d = 1, 4, 5, 10, 11, 12`) | Fixed loop counters only (`D::USIZE == 12` resolved at compile time); **0 `div`** |
| `DecapsulationKey::eq` | Public `ek` compared first; `dk_pke` and `z` unconditionally compared via `ct_eq` + `cmovne` | Public-only early branches on `ek`; secret `dk_pke` & `z` strictly branchless |
| `keccak::backends::soft::keccak_p` | SHA3 / SHAKE128 / SHAKE256 permutation | **1 fixed 24-round loop counter `jcc`, 0 `div`** |
| Secret-dependent memory access (SIB audit) | All indexed memory operands in `ml_kem`, `module_lattice`, `ctutils`, `cmov` | **0 secret-indexed loads/stores** (all SIB indices are deterministic loop counters or public sponge cursor offsets) |

## Allowed Public / Fixed-Bound Branch Sites

Every conditional jump attributed to `ml-kem/src/` in release assembly belongs strictly to one of the following non-secret categories:
1. **Public seed rejection sampling (`ml-kem/src/algebra.rs:54,67,74,75,79`):** `sample_ntt` / `rej_uniform` operates exclusively on the public matrix seed `rho` (transmitted verbatim in the encapsulation key).
2. **Public encapsulation-key validation and comparison (`ml-kem/src/pke.rs:253`, `decapsulation_key.rs:70`, `encapsulation_key.rs:119`):** Modulus check, `H(ek)` check, and public `ek` comparison.
3. **Compile-time fixed loop counters (`ml-kem/src/compress.rs:43,51`, `algebra/montgomery.rs:175,194,210,230`, `pke.rs:77`):** Fixed-trip-count `cmp $<const>, %reg; jne` loop back-edges and function prologue stack probe.
4. **Allocator OOM checks (in `default-alloc` only):** `Box::new` null-pointer checks from `MaybeBox` (`alloc/src/alloc.rs:352`), absent in `no-std-no-alloc`.

## Complementary Verification

This x86-64 release-assembly audit complements upstream's BINSEC symbolic constant-time checks in `ml-kem/checkct/` (`encapsulate_deterministic`, `encapsulate_768`, `encapsulate_1024`, `decapsulate_512`, `decapsulate_768`, `decapsulate_1024`, `small_reduce_u16`, `small_reduce_u32`).
