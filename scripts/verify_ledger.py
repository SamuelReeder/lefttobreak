#!/usr/bin/env python3
"""Public CI referee for break-ledger.

Verifies:
1. ledger/targets.json schema + artifact paths exist.
2. Optional locked_sha256 hashes on Spec/Model/Statement files are unchanged.
3. Every Lean 4 proof project under proofs/ builds with 0 errors, 0 warnings,
   0 sorry, and #print axioms strictly within [propext, Classical.choice, Quot.sound].
4. Syncs docs/data.js from ledger/targets.json so the static site works both on
   GitHub Pages and when opened directly from disk.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEDGER_PATH = ROOT / "ledger" / "targets.json"
DOCS_DATA_PATH = ROOT / "docs" / "data.js"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
VALID_STATUSES = {"proved", "open", "disproved", "assumed"}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_ledger_schema(data: dict) -> list[str]:
    errors: list[str] = []
    targets = data.get("targets")
    if not isinstance(targets, list) or not targets:
        return ["ledger/targets.json: 'targets' must be a non-empty list"]
    seen_targets: set[str] = set()
    for t in targets:
        tid = t.get("id", "<missing>")
        if tid in seen_targets:
            errors.append(f"Duplicate target id: {tid}")
        seen_targets.add(tid)
        for req in ("id", "name", "category", "upstream_repo", "rows"):
            if req not in t:
                errors.append(f"Target {tid}: missing field '{req}'")
        for lock_rel, expected_hash in t.get("locked_sha256", {}).items():
            p = ROOT / lock_rel
            if not p.exists():
                errors.append(f"Target {tid}: locked file missing: {lock_rel}")
            elif sha256_file(p) != expected_hash:
                errors.append(f"Target {tid}: locked file modified (hash mismatch): {lock_rel}")
        seen_rows: set[str] = set()
        for row in t.get("rows", []):
            rid = row.get("id", "<missing>")
            if rid in seen_rows:
                errors.append(f"Target {tid}: duplicate row id '{rid}'")
            seen_rows.add(rid)
            st = row.get("status")
            if st not in VALID_STATUSES:
                errors.append(f"Target {tid}/{rid}: invalid status '{st}'")
            art = row.get("artifact")
            if art and not (ROOT / art).exists():
                errors.append(f"Target {tid}/{rid}: artifact not found: {art}")
    return errors


def find_lake() -> str:
    for candidate in (
        os.environ.get("LAKE_BIN"),
        str(Path.home() / ".elan" / "bin" / "lake"),
        "lake",
    ):
        if candidate and (Path(candidate).exists() or candidate == "lake"):
            return candidate
    return "lake"


def strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def verify_lean_dir(proof_dir: Path) -> list[str]:
    errors: list[str] = []
    lake = find_lake()
    lean_files = sorted(proof_dir.rglob("*.lean"))
    for lf in lean_files:
        if ".lake" in lf.parts:
            continue
        code = strip_lean_comments(lf.read_text(encoding="utf-8"))
        if re.search(r"\b(sorry|admit|native_decide|bv_decide)\b", code):
            errors.append(f"{lf.relative_to(ROOT)}: contains forbidden token (sorry/admit/native_decide/bv_decide)")
        if re.search(r"^\s*axiom\s+", code, re.M):
            errors.append(f"{lf.relative_to(ROOT)}: declares a custom axiom")

    r = subprocess.run([lake, "build"], cwd=proof_dir, capture_output=True, text=True)
    combined = (r.stdout or "") + "\n" + (r.stderr or "")
    if r.returncode != 0:
        errors.append(f"{proof_dir.relative_to(ROOT)}: lake build failed (rc={r.returncode})\n{combined[-1500:]}")
        return errors

    for line in combined.splitlines():
        if "warning:" in line.lower():
            errors.append(f"{proof_dir.relative_to(ROOT)}: build warning: {line.strip()}")
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if m:
            axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            if bad:
                errors.append(f"{proof_dir.relative_to(ROOT)}: disallowed axioms {sorted(bad)} in: {line.strip()}")
    return errors


def sync_docs_data(data: dict) -> None:
    DOCS_DATA_PATH.parent.mkdir(parents=True, exist_ok=True)
    js = "// Auto-generated from ledger/targets.json by scripts/verify_ledger.py\n"
    js += "window.BREAK_LEDGER_DATA = " + json.dumps(data, indent=2) + ";\n"
    DOCS_DATA_PATH.write_text(js, encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-lean", action="store_true", help="Only validate JSON schema and sync docs/data.js")
    ap.add_argument("--sync", action="store_true", help="Regenerate docs/data.js from ledger/targets.json")
    args = ap.parse_args()

    data = json.loads(LEDGER_PATH.read_text(encoding="utf-8"))
    errors = check_ledger_schema(data)

    if not args.skip_lean:
        proofs_root = ROOT / "proofs"
        for lakefile in sorted(proofs_root.glob("*/lakefile.toml")):
            pdir = lakefile.parent
            print(f"[verify] lake build {pdir.relative_to(ROOT)} ...")
            errs = verify_lean_dir(pdir)
            if errs:
                errors.extend(errs)
            else:
                print(f"[ok]     {pdir.relative_to(ROOT)} passed (0 warnings, 0 sorry, standard axioms only)")

    if args.sync:
        sync_docs_data(data)
        print(f"[sync]   wrote {DOCS_DATA_PATH.relative_to(ROOT)}")

    if errors:
        print("\nVERIFICATION FAILED:", file=sys.stderr)
        for e in errors:
            print(" -", e, file=sys.stderr)
        return 1

    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
