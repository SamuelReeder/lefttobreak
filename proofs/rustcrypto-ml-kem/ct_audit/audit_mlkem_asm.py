#!/usr/bin/env python3
"""Reproducible x86-64 release-assembly constant-time audit for RustCrypto ml-kem.

Pinned target:
  Repo:   https://github.com/RustCrypto/KEMs
  Commit: b26db85a9b44e532a0167333ce34743b6886e22c

Usage:
  python3 proofs/rustcrypto-ml-kem/ct_audit/audit_mlkem_asm.py --kems-dir <path-to-KEMs>
  # Or without --kems-dir to clone into a temporary directory automatically.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

UPSTREAM_REPO = "https://github.com/RustCrypto/KEMs"
PINNED_COMMIT = "b26db85a9b44e532a0167333ce34743b6886e22c"

HARNESS_MAIN_RS = r"""
use core::hint::black_box;
#[allow(deprecated)]
use ml_kem::{
    B32, Ciphertext, Decapsulate, DecapsulationKey, EncapsulationKey, ExpandedDecapsulationKey,
    ExpandedKeyEncoding, MlKem512, MlKem768, MlKem1024, Seed, SharedKey,
};

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem512_keygen(seed: Seed) -> DecapsulationKey<MlKem512> {
    DecapsulationKey::<MlKem512>::from_seed(seed)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem768_keygen(seed: Seed) -> DecapsulationKey<MlKem768> {
    DecapsulationKey::<MlKem768>::from_seed(seed)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem1024_keygen(seed: Seed) -> DecapsulationKey<MlKem1024> {
    DecapsulationKey::<MlKem1024>::from_seed(seed)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem512_encaps(
    ek: &EncapsulationKey<MlKem512>,
    m: &B32,
) -> (Ciphertext<MlKem512>, SharedKey) {
    ek.encapsulate_deterministic(m)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem768_encaps(
    ek: &EncapsulationKey<MlKem768>,
    m: &B32,
) -> (Ciphertext<MlKem768>, SharedKey) {
    ek.encapsulate_deterministic(m)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem1024_encaps(
    ek: &EncapsulationKey<MlKem1024>,
    m: &B32,
) -> (Ciphertext<MlKem1024>, SharedKey) {
    ek.encapsulate_deterministic(m)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem512_decaps(
    dk: &DecapsulationKey<MlKem512>,
    ct: &Ciphertext<MlKem512>,
) -> SharedKey {
    dk.decapsulate(ct)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem768_decaps(
    dk: &DecapsulationKey<MlKem768>,
    ct: &Ciphertext<MlKem768>,
) -> SharedKey {
    dk.decapsulate(ct)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem1024_decaps(
    dk: &DecapsulationKey<MlKem1024>,
    ct: &Ciphertext<MlKem1024>,
) -> SharedKey {
    dk.decapsulate(ct)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem768_dk_eq(
    a: &DecapsulationKey<MlKem768>,
    b: &DecapsulationKey<MlKem768>,
) -> bool {
    a == b
}

#[allow(deprecated)]
#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem768_from_expanded(
    exp: &ExpandedDecapsulationKey<MlKem768>,
) -> Result<DecapsulationKey<MlKem768>, ml_kem::InvalidKey> {
    DecapsulationKey::<MlKem768>::from_expanded_bytes(exp)
}

#[allow(deprecated)]
#[inline(never)]
#[unsafe(no_mangle)]
pub extern "Rust" fn audit_kem768_to_expanded(
    dk: &DecapsulationKey<MlKem768>,
) -> ExpandedDecapsulationKey<MlKem768> {
    dk.to_expanded_bytes()
}

fn main() {
    let seed: Seed = black_box([42u8; 64].into());
    let m: B32 = black_box([7u8; 32].into());

    let dk512 = audit_kem512_keygen(seed);
    let (ct512, k512) = audit_kem512_encaps(dk512.encapsulation_key(), &m);
    assert_eq!(k512, audit_kem512_decaps(&dk512, &ct512));

    let dk768 = audit_kem768_keygen(seed);
    let (ct768, k768) = audit_kem768_encaps(dk768.encapsulation_key(), &m);
    assert_eq!(k768, audit_kem768_decaps(&dk768, &ct768));
    assert!(black_box(audit_kem768_dk_eq(&dk768, &dk768)));
    let exp = audit_kem768_to_expanded(&dk768);
    black_box(audit_kem768_from_expanded(&exp).unwrap());

    let dk1024 = audit_kem1024_keygen(seed);
    let (ct1024, k1024) = audit_kem1024_encaps(dk1024.encapsulation_key(), &m);
    assert_eq!(k1024, audit_kem1024_decaps(&dk1024, &ct1024));
}
"""

DIV_OPS = {
    "div", "idiv", "divq", "divl", "divw", "divb",
    "idivq", "idivl", "idivw", "idivb",
}

# Allowed source-annotated branch sites in ml-kem itself (strictly public data or fixed loops):
# - algebra.rs:54,67,74,75,79  -> SampleNTT / rej_uniform on public seed `rho`
# - pke.rs:77                  -> stack probe loop in function prologue
# - pke.rs:253                 -> public encapsulation key modulus check
# - decapsulation_key.rs:70    -> public H(ek) validation in from_expanded
# - encapsulation_key.rs:119   -> public ek comparison in PartialEq
# - compress.rs:43,51          -> fixed 256-coefficient loop counters (`cmp $0x100/$0x300/$0x400`)
# - algebra/montgomery.rs:175,194,210,230 -> fixed NTT/InvNTT butterfly loop counters
ALLOWED_MLKEM_BRANCH_SITES = {
    "ml-kem/src/algebra.rs:54",
    "ml-kem/src/algebra.rs:67",
    "ml-kem/src/algebra.rs:74",
    "ml-kem/src/algebra.rs:75",
    "ml-kem/src/algebra.rs:79",
    "ml-kem/src/pke.rs:77",
    "ml-kem/src/pke.rs:253",
    "ml-kem/src/decapsulation_key.rs:70",
    "ml-kem/src/encapsulation_key.rs:119",
    "ml-kem/src/compress.rs:43",
    "ml-kem/src/compress.rs:51",
    "ml-kem/src/algebra/montgomery.rs:175",
    "ml-kem/src/algebra/montgomery.rs:194",
    "ml-kem/src/algebra/montgomery.rs:210",
    "ml-kem/src/algebra/montgomery.rs:230",
}

FIXED_LOOP_CMP_RE = re.compile(r"^cmp\s+\$0x[0-9a-f]+,%r[a-z0-9]+$")


def is_cond_jump(op: str) -> bool:
    return op.startswith("j") and op not in ("jmp", "jmpq")


def disassemble(binary: Path) -> dict[tuple[str, str], list[tuple[str, str, str, str]]]:
    out = subprocess.check_output(
        ["objdump", "-d", "-l", "--demangle", str(binary)],
        text=True,
        errors="replace",
    )
    funcs: dict[tuple[str, str], list[tuple[str, str, str, str]]] = {}
    cur_key = None
    cur_fl = ""
    cur_insns: list[tuple[str, str, str, str]] = []
    func_re = re.compile(r"^([0-9a-f]+) <(.+)>:$")
    insn_re = re.compile(r"^\s*([0-9a-f]+):\s+(?:[0-9a-f]{2}\s+)+\s*([a-z0-9]+)(?:\s+(.*))?$")
    for line in out.splitlines():
        m = func_re.match(line)
        if m:
            if cur_key is not None:
                funcs[cur_key] = cur_insns
            cur_key = (m.group(1).lstrip("0") or "0", m.group(2))
            cur_insns = []
            cur_fl = ""
            continue
        if cur_key is None:
            continue
        if line.startswith("/") and ":" in line:
            cur_fl = line.strip()
            continue
        m = insn_re.match(line)
        if m:
            cur_insns.append((m.group(1), m.group(2), (m.group(3) or "").strip(), cur_fl))
    if cur_key is not None:
        funcs[cur_key] = cur_insns
    return funcs


def build_and_audit(kems_dir: Path, mode_name: str, default_features: bool) -> tuple[int, list[str]]:
    failures: list[str] = []
    checks = 0
    with tempfile.TemporaryDirectory(prefix=f"mlkem_ct_{mode_name}_") as td:
        proj = Path(td)
        (proj / "src").mkdir()
        feat_str = 'features = ["hazmat"]' if default_features else 'default-features = false, features = ["hazmat"]'
        cargo_toml = f"""[package]
name = "mlkem_ct_harness"
version = "0.1.0"
edition = "2024"

[dependencies]
ml-kem = {{ path = "{(kems_dir / 'ml-kem').resolve()}", {feat_str} }}

[profile.release]
opt-level = 3
debug = 2
"""
        (proj / "Cargo.toml").write_text(cargo_toml, encoding="utf-8")
        (proj / "src" / "main.rs").write_text(HARNESS_MAIN_RS, encoding="utf-8")

        subprocess.run(["cargo", "build", "--release", "--quiet"], cwd=proj, check=True)
        binary = proj / "target" / "release" / "mlkem_ct_harness"
        subprocess.run([str(binary)], cwd=proj, check=True)
        checks += 1  # Round-trip runtime check (512/768/1024)

        funcs = disassemble(binary)
        crypto_syms = [
            k for k in sorted(funcs.keys(), key=lambda x: (x[1], x[0]))
            if not any(p in k[1] for p in ("core::ptr::drop_in_place", "core::fmt", "core::panicking"))
            and (
                any(w in k[1] for w in ("ml_kem", "module_lattice", "ctutils", "cmov", "keccak", "sha3", "shake", "sponge", "audit_"))
                or any("/ml-kem/" in fl or "/module-lattice-" in fl for _, _, _, fl in funcs[k])
            )
        ]

        # Check 1: Zero div/idiv across all crypto symbols
        div_hits = []
        for k in crypto_syms:
            for a, op, args, fl in funcs[k]:
                if op in DIV_OPS:
                    div_hits.append((k[1], a, op, args, fl))
        checks += 1
        if div_hits:
            failures.append(f"[{mode_name}] Found {len(div_hits)} div/idiv instruction(s): {div_hits[:3]}")

        # Check 2: Zero unexpected branches originating in ml-kem / module-lattice / ctutils / cmov
        unexpected_jccs = []
        for k in crypto_syms:
            insns = funcs[k]
            for idx, (a, op, args, fl) in enumerate(insns):
                if not is_cond_jump(op):
                    continue
                for marker in ("ml-kem/src/", "module-lattice-", "ctutils-", "cmov-"):
                    pos = fl.find(marker)
                    if pos != -1:
                        site = fl[pos:]
                        # Normalize crate versioned paths
                        if site in ALLOWED_MLKEM_BRANCH_SITES:
                            # For compress.rs and montgomery.rs, also require fixed-bound loop counter cmp
                            if site.startswith(("ml-kem/src/compress.rs:", "ml-kem/src/algebra/montgomery.rs:")):
                                prev = insns[idx - 1] if idx > 0 else ("", "", "", "")
                                prev_str = f"{prev[1]} {prev[2]}"
                                if not FIXED_LOOP_CMP_RE.match(prev_str):
                                    unexpected_jccs.append((k[1], a, prev_str, op, site))
                        else:
                            unexpected_jccs.append((k[1], a, op, args, site))
                        break
        checks += 1
        if unexpected_jccs:
            failures.append(f"[{mode_name}] Unexpected branches in crypto crates: {unexpected_jccs[:5]}")

        # Check 3: Straight-line zero-branch kernels
        zero_jcc_targets = [
            "<ml_kem::algebra::BaseField as module_lattice::algebra::Field>::small_reduce",
            "ml_kem::algebra::montgomery::canonicalize",
            "ml_kem::algebra::montgomery::add",
            "ml_kem::algebra::poly_add",
            "ml_kem::algebra::poly_sub",
            "audit_kem512_encaps",
            "audit_kem768_encaps",
            "audit_kem1024_encaps",
            "audit_kem512_decaps",
            "audit_kem768_decaps",
            "audit_kem1024_decaps",
        ]
        for target in zero_jcc_targets:
            matches = [k for k in crypto_syms if k[1] == target]
            checks += 1
            if not matches:
                failures.append(f"[{mode_name}] Missing expected symbol: {target}")
                continue
            for k in matches:
                jccs = [ins for ins in funcs[k] if is_cond_jump(ins[1])]
                if jccs:
                    failures.append(f"[{mode_name}] Expected 0 jcc in {target}, got {len(jccs)}")

        # Check 4: Decapsulate implicit rejection uses branchless cmovne and only 1 loop-counter jcc
        decaps_syms = [
            k for k in crypto_syms
            if k[1] == "<ml_kem::decapsulation_key::DecapsulationKey<P> as kem::Decapsulate>::decapsulate"
        ]
        checks += 1
        if len(decaps_syms) != 3:
            failures.append(f"[{mode_name}] Expected 3 decapsulate monomorphizations (512/768/1024), found {len(decaps_syms)}")
        for k in decaps_syms:
            checks += 1
            insns = funcs[k]
            jccs = [ins for ins in insns if is_cond_jump(ins[1])]
            cmovs = [ins for ins in insns if ins[1].startswith("cmov")]
            if len(jccs) != 1 or len(cmovs) < 5:
                failures.append(f"[{mode_name}] decapsulate {k[0]} unexpected structure: jcc={len(jccs)}, cmov={len(cmovs)}")

        # Check 5: canonicalize uses psraw (arithmetic sign-mask) with 0 jcc
        canon_syms = [k for k in crypto_syms if k[1] == "ml_kem::algebra::montgomery::canonicalize"]
        checks += 1
        if not canon_syms or not any(op == "psraw" for _, op, _, _ in funcs[canon_syms[0]]):
            failures.append(f"[{mode_name}] montgomery::canonicalize missing expected branchless psraw")

        # Check 6: sample_poly_cbd has at most 1 fixed loop-counter jcc and 0 LUT branches
        cbd_syms = [k for k in crypto_syms if k[1] == "ml_kem::algebra::sample_poly_cbd"]
        checks += 1
        if not cbd_syms:
            failures.append(f"[{mode_name}] Missing ml_kem::algebra::sample_poly_cbd")
        for k in cbd_syms:
            jccs = [ins for ins in funcs[k] if is_cond_jump(ins[1])]
            if len(jccs) > 1:
                failures.append(f"[{mode_name}] sample_poly_cbd has {len(jccs)} jccs (expected <= 1 loop counter)")

        # Check 7: keccak_p has exactly 1 jcc (24-round fixed loop) and 0 div
        keccak_syms = [k for k in crypto_syms if k[1] == "keccak::backends::soft::keccak_p"]
        checks += 1
        if not keccak_syms:
            failures.append(f"[{mode_name}] Missing keccak_p")
        for k in keccak_syms:
            jccs = [ins for ins in funcs[k] if is_cond_jump(ins[1])]
            if len(jccs) != 1:
                failures.append(f"[{mode_name}] keccak_p has {len(jccs)} jccs (expected 1)")

        print(f"[{mode_name}] Audited {len(crypto_syms)} crypto symbols, {checks} CT assertions: {'PASS' if not failures else 'FAIL'}")
    return checks, failures


def main() -> int:
    ap = argparse.ArgumentParser(description="Release x86-64 assembly CT audit for RustCrypto ml-kem")
    ap.add_argument("--kems-dir", type=Path, default=None, help="Existing checkout of RustCrypto/KEMs at pinned commit")
    args = ap.parse_args()

    tmp_ctx = None
    try:
        if args.kems_dir is None:
            tmp_ctx = tempfile.TemporaryDirectory(prefix="rustcrypto_kems_")
            kems_dir = Path(tmp_ctx.name) / "KEMs"
            subprocess.run(["git", "clone", "--filter=blob:none", UPSTREAM_REPO, str(kems_dir)], check=True)
            subprocess.run(["git", "-C", str(kems_dir), "checkout", "--quiet", PINNED_COMMIT], check=True)
        else:
            kems_dir = args.kems_dir.resolve()

        head = subprocess.check_output(["git", "-C", str(kems_dir), "rev-parse", "HEAD"], text=True).strip()
        if head != PINNED_COMMIT:
            print(f"ERROR: expected commit {PINNED_COMMIT}, got {head}", file=sys.stderr)
            return 1

        total_checks = 0
        all_failures: list[str] = []
        for mode_name, default_feat in (("default-alloc", True), ("no-std-no-alloc", False)):
            c, errs = build_and_audit(kems_dir, mode_name, default_feat)
            total_checks += c
            all_failures.extend(errs)

        if all_failures:
            print("\nAUDIT FAILED:", file=sys.stderr)
            for f in all_failures:
                print(" -", f, file=sys.stderr)
            return 1

        print(f"\nALL {total_checks} ML-KEM RELEASE-ASM CT CHECKS PASSED (commit {PINNED_COMMIT}).")
        return 0
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


if __name__ == "__main__":
    raise SystemExit(main())
