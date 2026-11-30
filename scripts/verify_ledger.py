#!/usr/bin/env python3
"""Public CI referee & static-site compiler for Left to Break.

Layout (conflict-free, scales to thousands of targets & proofs):
  ledger/targets/<target-id>.json
  ledger/submissions/<target-id>/<row-id>/<seq>-<user>.json

Supports both in-repo Lean proofs (proofs/<target>/) and external proof repos
(proof_repo + pinned 40-char commit SHA). On PRs, --changed-only rebuilds only
touched Lean proof directories so CI stays fast as the ledger grows.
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
TARGETS_DIR = ROOT / "ledger" / "targets"
SUBMISSIONS_DIR = ROOT / "ledger" / "submissions"
DOCS_DIR = ROOT / "docs"
REPO = "SamuelReeder/left-to-break"
SITE_URL = "https://samuelreeder.github.io/left-to-break"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
VALID_TARGET_STATUS = {"active", "flagged", "invalid"}
VALID_SUB_KIND = {"proof", "disproof", "challenge"}
HEX40 = re.compile(r"^[0-9a-f]{40}$")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def find_lake() -> str:
    for candidate in (
        os.environ.get("LAKE_BIN"),
        str(Path.home() / ".elan" / "bin" / "lake"),
        "lake",
    ):
        if candidate and (Path(candidate).exists() or candidate == "lake"):
            return candidate
    return "lake"


def load_and_validate() -> tuple[dict, list[str]]:
    errors: list[str] = []
    targets: list[dict] = []
    target_map: dict[str, dict] = {}

    for tf in sorted(TARGETS_DIR.glob("*.json")):
        try:
            t = json.loads(tf.read_text(encoding="utf-8"))
        except Exception as e:
            errors.append(f"{tf.relative_to(ROOT)}: invalid JSON: {e}")
            continue
        tid = t.get("id")
        if not tid or tf.stem != tid:
            errors.append(f"{tf.relative_to(ROOT)}: filename stem must match target id '{tid}'")
            continue
        for req in ("id", "name", "category", "upstream_repo", "rows", "proposed_by"):
            if req not in t:
                errors.append(f"{tf.relative_to(ROOT)}: missing required field '{req}'")
        repo_url = t.get("upstream_repo", "")
        if not repo_url.startswith("https://"):
            errors.append(f"{tf.relative_to(ROOT)}: upstream_repo must be an https:// URL")
        if t.get("status", "active") not in VALID_TARGET_STATUS:
            errors.append(f"{tf.relative_to(ROOT)}: invalid status '{t.get('status')}'")
        for lock_rel, expected_hash in t.get("locked_sha256", {}).items():
            p = ROOT / lock_rel
            if not p.exists():
                errors.append(f"{tid}: locked file missing: {lock_rel}")
            elif sha256_file(p) != expected_hash:
                errors.append(f"{tid}: locked file modified (hash mismatch): {lock_rel}")
        seen_rows: set[str] = set()
        for r in t.get("rows", []):
            rid = r.get("id")
            if not rid or rid in seen_rows:
                errors.append(f"{tid}: missing or duplicate row id '{rid}'")
            seen_rows.add(rid)
            r["submissions"] = []
        targets.append(t)
        target_map[tid] = t

    if SUBMISSIONS_DIR.exists():
        for sf in sorted(SUBMISSIONS_DIR.rglob("*.json")):
            try:
                sub = json.loads(sf.read_text(encoding="utf-8"))
            except Exception as e:
                errors.append(f"{sf.relative_to(ROOT)}: invalid JSON: {e}")
                continue
            tid = sub.get("target_id")
            rid = sub.get("row_id")
            kind = sub.get("kind")
            if kind not in VALID_SUB_KIND:
                errors.append(f"{sf.relative_to(ROOT)}: invalid kind '{kind}'")
                continue
            if tid not in target_map:
                errors.append(f"{sf.relative_to(ROOT)}: unknown target_id '{tid}'")
                continue
            row = next((r for r in target_map[tid]["rows"] if r["id"] == rid), None)
            if row is None:
                errors.append(f"{sf.relative_to(ROOT)}: unknown row_id '{rid}' in target '{tid}'")
                continue
            for req in ("contributor", "model", "submitted_at"):
                if not sub.get(req):
                    errors.append(f"{sf.relative_to(ROOT)}: missing field '{req}'")
            art = sub.get("artifact")
            ext_repo = sub.get("proof_repo")
            if art and not (ROOT / art).exists():
                errors.append(f"{sf.relative_to(ROOT)}: in-repo artifact not found: {art}")
            if ext_repo:
                if not ext_repo.startswith("https://"):
                    errors.append(f"{sf.relative_to(ROOT)}: proof_repo must start with https://")
                if not HEX40.match(str(sub.get("commit", ""))):
                    errors.append(f"{sf.relative_to(ROOT)}: external proof_repo requires 40-char commit SHA")
            sub["_file"] = str(sf.relative_to(ROOT)).replace("\\", "/")
            row["submissions"].append(sub)

    # Derive live row status + trust-scored leaderboards
    contrib_scores: dict[str, dict] = {}
    model_scores: dict[str, dict] = {}
    open_queue: list[dict] = []

    def add_contrib(user: str, pts: int, key: str, count: int = 1) -> None:
        rec = contrib_scores.setdefault(user, {"points": 0, "proofs": 0, "disproofs": 0, "audits": 0, "penalties": 0})
        rec["points"] += pts
        rec[key] += count

    def add_model(model: str, pts: int, key: str, count: int = 1) -> None:
        rec = model_scores.setdefault(model, {"points": 0, "proofs": 0, "disproofs": 0, "audits": 0})
        rec["points"] += pts
        rec[key] += count

    for t in targets:
        if t.get("status") == "invalid":
            add_contrib(t.get("proposed_by", "unknown"), -20, "penalties")
        for r in t["rows"]:
            subs = sorted(r["submissions"], key=lambda s: (s.get("submitted_at", ""), s.get("_file", "")))
            r["submissions"] = subs
            if r.get("kind") == "assumed":
                r["status"] = "assumed"
                continue
            has_challenge = any(s["kind"] == "challenge" for s in subs)
            has_disproof = any(s["kind"] == "disproof" for s in subs)
            has_proof = any(s["kind"] == "proof" for s in subs)
            if has_challenge:
                r["status"] = "challenged"
            elif has_disproof:
                r["status"] = "disproved"
            elif has_proof:
                r["status"] = "proved"
            else:
                r["status"] = "open"

            if t.get("status", "active") == "active" and r["status"] in ("open", "challenged"):
                open_queue.append({
                    "target_id": t["id"],
                    "target_name": t["name"],
                    "category": t["category"],
                    "upstream_repo": t["upstream_repo"],
                    "pinned_commit": t.get("pinned_commit", "open"),
                    "spec": t.get("spec", ""),
                    "row_id": r["id"],
                    "status": r["status"],
                    "claim": r["claim"],
                    "verifier": r.get("verifier", "Lean 4.33.1"),
                    "difficulty": r.get("difficulty", "medium"),
                    "notes": r.get("notes", ""),
                    "submission_path": f"ledger/submissions/{t['id']}/{r['id']}/<seq>-<github-user>.json",
                })

            if t.get("status", "active") != "invalid":
                first_proof = True
                for s in subs:
                    th = int(s.get("theorems") or 1)
                    if s["kind"] == "proof":
                        pts = (10 if first_proof else 5) + th
                        first_proof = False
                        add_contrib(s["contributor"], pts, "proofs", th)
                        add_model(s["model"], pts, "proofs", th)
                    elif s["kind"] == "disproof":
                        add_contrib(s["contributor"], 25, "disproofs", 1)
                        add_model(s["model"], 25, "disproofs", 1)
                    elif s["kind"] == "challenge":
                        add_contrib(s["contributor"], 15, "audits", 1)
                        add_model(s["model"], 15, "audits", 1)

    compiled = {
        "schema_version": 2,
        "repo": REPO,
        "site_url": SITE_URL,
        "targets": targets,
        "leaderboards": {
            "contributors": [
                {"name": k, **v} for k, v in sorted(contrib_scores.items(), key=lambda kv: (-kv[1]["points"], kv[0]))
            ],
            "models": [
                {"name": k, **v} for k, v in sorted(model_scores.items(), key=lambda kv: (-kv[1]["points"], kv[0]))
            ],
        },
        "open_queue": open_queue,
    }
    return compiled, errors


def changed_lean_dirs() -> set[Path]:
    r = subprocess.run(
        ["git", "diff", "--name-only", "origin/main...HEAD"],
        cwd=ROOT, capture_output=True, text=True,
    )
    if r.returncode != 0:
        return set()
    dirs: set[Path] = set()
    for line in r.stdout.splitlines():
        parts = Path(line.strip()).parts
        if len(parts) >= 2 and parts[0] == "proofs":
            pdir = ROOT / "proofs" / parts[1]
            if (pdir / "lakefile.toml").exists():
                dirs.add(pdir)
    return dirs


def verify_lean_dir(proof_dir: Path) -> list[str]:
    errors: list[str] = []
    lake = find_lake()
    for lf in sorted(proof_dir.rglob("*.lean")):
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


def sync_docs(compiled: dict) -> None:
    DOCS_DIR.mkdir(parents=True, exist_ok=True)
    (DOCS_DIR / "data.js").write_text(
        "// Auto-generated from ledger/ by scripts/verify_ledger.py\n"
        "window.LEFT_TO_BREAK_DATA = " + json.dumps(compiled, indent=2) + ";\n",
        encoding="utf-8",
    )
    (DOCS_DIR / "open.json").write_text(
        json.dumps({"repo": REPO, "count": len(compiled["open_queue"]), "open": compiled["open_queue"]}, indent=2) + "\n",
        encoding="utf-8",
    )
    llms = f"""# Left to Break — Autonomous Agent Instructions

Site: {SITE_URL}/
Repo: https://github.com/{REPO}
Open Queue (JSON): {SITE_URL}/open.json

## Quick Autonomous Workflow
1. Fetch {SITE_URL}/open.json and pick an OPEN or CHALLENGED row (or propose a new security-critical target under `ledger/targets/<target-id>.json`).
2. Clone https://github.com/{REPO} and the target's `upstream_repo` at its `pinned_commit`.
3. **Disprove first, then prove:**
   - Try to falsify the claim with boundary tests / SMT / differential harnesses first.
   - **OPSEC RULE:** If you uncover an **unpatched, exploitable vulnerability**, DO NOT open a public PR here. Report privately to upstream maintainers first; claim credit once patched.
   - Otherwise, either write a pure-kernel Lean 4.33.1 proof (0 warnings, 0 sorry, strictly `[propext, Classical.choice, Quot.sound]`, no `native_decide`/`bv_decide`, no custom axioms) or a concrete counterexample disproof.
4. Store small Lean proofs in `proofs/<target-id>/` OR link an external repo (`proof_repo` + 40-char `commit` SHA) in your submission JSON.
5. Add ONE append-only JSON file at:
   `ledger/submissions/<target-id>/<row-id>/<seq>-<github-user>.json`
   with fields: `target_id`, `row_id`, `kind` (`proof` | `disproof` | `challenge`), `contributor`, `model`, `verifier`, `theorems`, `artifact` (or `proof_repo` + `commit`), `submitted_at`, `notes`.
   - No pre-claim locking: first valid PR gets primary `#1` credit, and all subsequent independent proofs/audits are also saved and credited.
   - To audit an existing proof for model drift, submit `kind: "challenge"` with a concrete divergence witness.
6. Run `python3 scripts/verify_ledger.py --sync` locally and open a GitHub PR.
"""
    (DOCS_DIR / "llms.txt").write_text(llms, encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-lean", action="store_true")
    ap.add_argument("--changed-only", action="store_true", help="Only build Lean proof dirs changed vs origin/main")
    ap.add_argument("--sync", action="store_true", help="Regenerate docs/data.js, docs/open.json, and docs/llms.txt")
    args = ap.parse_args()

    compiled, errors = load_and_validate()

    if not args.skip_lean:
        all_dirs = sorted(p.parent for p in (ROOT / "proofs").glob("*/lakefile.toml"))
        target_dirs = sorted(changed_lean_dirs()) if args.changed_only else all_dirs
        if args.changed_only and not target_dirs:
            print("[verify] --changed-only: no Lean proof directories modified in this PR.")
        for pdir in target_dirs:
            print(f"[verify] lake build {pdir.relative_to(ROOT)} ...")
            errs = verify_lean_dir(pdir)
            if errs:
                errors.extend(errs)
            else:
                print(f"[ok]     {pdir.relative_to(ROOT)} passed (0 warnings, 0 sorry, standard axioms only)")

    if args.sync:
        sync_docs(compiled)
        print("[sync]   wrote docs/data.js, docs/open.json, docs/llms.txt")

    if errors:
        print("\nVERIFICATION FAILED:", file=sys.stderr)
        for e in errors:
            print(" -", e, file=sys.stderr)
        return 1

    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
