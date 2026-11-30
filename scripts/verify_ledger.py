#!/usr/bin/env python3
"""Public CI referee & static-site compiler for Left to Break.

Layout (conflict-free, scales to thousands of targets & proofs):
  ledger/targets/<target-id>.json
  ledger/submissions/<target-id>/<row-id>/<seq>-<user>.json

Supports both in-repo Lean 4.33.1 proofs (proofs/<target>/) and external GitHub
proof repos (proof_repo + pinned 40-char commit SHA). Lean proofs are verified
both statically and via compiled `.olean` kernel axiom inspection
(`Lean.CollectAxioms.collect`). On PRs, --changed-only rebuilds only touched
Lean proof directories (failing closed to all dirs if git diff is unavailable).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGETS_DIR = ROOT / "ledger" / "targets"
SUBMISSIONS_DIR = ROOT / "ledger" / "submissions"
PROOFS_DIR = ROOT / "proofs"
DOCS_DIR = ROOT / "docs"
REPO = "SamuelReeder/lefttobreak"
SITE_URL = "https://samuelreeder.github.io/lefttobreak"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
VALID_TARGET_STATUS = {"active", "flagged", "invalid"}
VALID_ROW_KIND = {"claim", "assumed"}
VALID_SUB_KIND = {"proof", "disproof", "challenge"}
HEX40 = re.compile(r"^[0-9a-f]{40}$")
SAFE_ID = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")
GITHUB_HTTPS = re.compile(r"^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:\.git)?/?$")
MAX_THEOREMS_PER_SUB = 100
WARNING_LINE = re.compile(r"^(?:warning:|.+:\d+:\d+:\s*warning:)", re.I)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(src: str) -> str:
    # Handle nested /- ... -/ block comments properly, then -- line comments.
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if i + 1 < n and src[i] == "/" and src[i + 1] == "-":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and src[i] == "-" and src[i + 1] == "/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    no_blocks = "".join(out)
    return re.sub(r"--[^\n]*", "", no_blocks)


def find_lake() -> str | None:
    for candidate in (
        os.environ.get("LAKE_BIN"),
        str(Path.home() / ".elan" / "bin" / "lake"),
    ):
        if candidate and Path(candidate).exists():
            return candidate
    for p in os.environ.get("PATH", "").split(os.pathsep):
        cand = Path(p) / "lake"
        if cand.exists():
            return str(cand)
    return None


def build_git_first_added_map() -> dict[str, str]:
    """Single git log pass mapping repo-relative file path -> first-added ISO timestamp."""
    r = subprocess.run(
        ["git", "log", "--diff-filter=A", "--name-only", "--format=COMMIT:%cI"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        return {}
    mapping: dict[str, str] = {}
    cur_ts = ""
    for raw in r.stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith("COMMIT:"):
            cur_ts = line[7:]
        elif cur_ts:
            rel = line.replace("\\", "/")
            # git log walks newest->oldest; overwriting keeps the earliest add timestamp
            mapping[rel] = cur_ts
    return mapping


def git_changed_files() -> set[str] | None:
    """Return set of changed paths vs origin/main, or None if git diff fails."""
    r = subprocess.run(
        ["git", "diff", "--name-only", "origin/main...HEAD"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        return None
    return {line.strip().replace("\\", "/") for line in r.stdout.splitlines() if line.strip()}


def git_added_submission_files() -> set[str]:
    r = subprocess.run(
        ["git", "diff", "--name-only", "--diff-filter=A", "origin/main...HEAD"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        return set()
    return {line.strip().replace("\\", "/") for line in r.stdout.splitlines() if line.strip()}


def is_within(child: Path, parent: Path) -> bool:
    try:
        child.resolve().relative_to(parent.resolve())
        return True
    except ValueError:
        return False


def is_lean_artifact(art: str | None) -> bool:
    if not art:
        return False
    p = (ROOT / art).resolve()
    if p.suffix == ".lean":
        return True
    if p.is_dir() and (p / "lakefile.toml").exists():
        return True
    return False


def load_and_validate(pr_author: str | None = None) -> tuple[dict, list[str]]:
    errors: list[str] = []
    targets: list[dict] = []
    target_map: dict[str, dict] = {}
    added_files = git_added_submission_files() if pr_author else set()
    first_added_map = build_git_first_added_map()

    for tf in sorted(TARGETS_DIR.glob("*.json")):
        rel_tf = str(tf.relative_to(ROOT)).replace("\\", "/")
        try:
            t = json.loads(tf.read_text(encoding="utf-8"))
        except Exception as e:
            errors.append(f"{rel_tf}: invalid JSON: {e}")
            continue
        if not isinstance(t, dict):
            errors.append(f"{rel_tf}: top-level JSON must be an object")
            continue

        tid = t.get("id")
        if not isinstance(tid, str) or not SAFE_ID.match(tid) or tf.stem != tid:
            errors.append(f"{rel_tf}: filename stem must match safe target id '{tid}'")
            continue

        missing_req = [
            req for req in ("id", "name", "category", "upstream_repo", "rows", "proposed_by")
            if req not in t or t.get(req) in (None, "")
        ]
        if missing_req:
            errors.append(f"{rel_tf}: missing required field(s): {', '.join(missing_req)}")
            continue

        if not isinstance(t["rows"], list):
            errors.append(f"{rel_tf}: 'rows' must be a list")
            continue

        repo_url = str(t.get("upstream_repo", ""))
        if not repo_url.startswith("https://"):
            errors.append(f"{rel_tf}: upstream_repo must be an https:// URL")

        pinned = t.get("pinned_commit", "open")
        if not isinstance(pinned, str) or (pinned != "open" and not HEX40.match(pinned)):
            errors.append(f"{rel_tf}: pinned_commit must be a 40-char lowercase hex SHA or 'open' (got '{pinned}')")

        status = t.get("status", "active")
        if status not in VALID_TARGET_STATUS:
            errors.append(f"{rel_tf}: invalid status '{status}'")

        locked = t.get("locked_sha256", {})
        if not isinstance(locked, dict):
            errors.append(f"{rel_tf}: locked_sha256 must be an object")
        else:
            for lock_rel, expected_hash in locked.items():
                p = ROOT / str(lock_rel)
                if not is_within(p, ROOT):
                    errors.append(f"{tid}: locked file escapes repo root: {lock_rel}")
                elif not p.exists():
                    errors.append(f"{tid}: locked file missing: {lock_rel}")
                elif sha256_file(p) != expected_hash:
                    errors.append(f"{tid}: locked file modified (hash mismatch): {lock_rel}")

        seen_rows: set[str] = set()
        valid_rows: list[dict] = []
        for idx, r in enumerate(t["rows"]):
            if not isinstance(r, dict):
                errors.append(f"{tid}: rows[{idx}] must be an object")
                continue
            rid = r.get("id")
            if not isinstance(rid, str) or not SAFE_ID.match(rid) or rid in seen_rows:
                errors.append(f"{tid}: rows[{idx}] has missing, invalid, or duplicate id '{rid}'")
                continue
            if not isinstance(r.get("claim"), str) or not r["claim"].strip():
                errors.append(f"{tid}/{rid}: missing or empty 'claim'")
                continue
            rkind = r.get("kind", "claim")
            if rkind not in VALID_ROW_KIND:
                errors.append(f"{tid}/{rid}: invalid row kind '{rkind}' (expected 'claim' or 'assumed')")
                continue
            r["kind"] = rkind
            r["submissions"] = []
            seen_rows.add(rid)
            valid_rows.append(r)

        t["rows"] = valid_rows
        targets.append(t)
        target_map[tid] = t

    if SUBMISSIONS_DIR.exists():
        for sf in sorted(SUBMISSIONS_DIR.rglob("*.json")):
            rel_sf = str(sf.relative_to(ROOT)).replace("\\", "/")
            try:
                sub = json.loads(sf.read_text(encoding="utf-8"))
            except Exception as e:
                errors.append(f"{rel_sf}: invalid JSON: {e}")
                continue
            if not isinstance(sub, dict):
                errors.append(f"{rel_sf}: top-level JSON must be an object")
                continue

            tid = sub.get("target_id")
            rid = sub.get("row_id")
            kind = sub.get("kind")
            if kind not in VALID_SUB_KIND:
                errors.append(f"{rel_sf}: invalid kind '{kind}'")
                continue
            if not isinstance(tid, str) or tid not in target_map:
                errors.append(f"{rel_sf}: unknown target_id '{tid}'")
                continue
            row = next((r for r in target_map[tid]["rows"] if r["id"] == rid), None)
            if row is None:
                errors.append(f"{rel_sf}: unknown row_id '{rid}' in target '{tid}'")
                continue
            if row.get("kind") == "assumed":
                errors.append(f"{rel_sf}: cannot submit against an 'assumed' TCB row '{rid}'")
                continue

            # Enforce canonical sharded path: ledger/submissions/<target_id>/<row_id>/<seq>-<user>.json
            rel_parts = sf.relative_to(SUBMISSIONS_DIR).parts
            if len(rel_parts) != 3 or rel_parts[0] != tid or rel_parts[1] != rid:
                errors.append(
                    f"{rel_sf}: submission path must be ledger/submissions/{tid}/{rid}/<seq>-<user>.json"
                )
                continue

            missing_sub = [req for req in ("contributor", "model", "submitted_at") if not isinstance(sub.get(req), str) or not sub[req].strip()]
            if missing_sub:
                errors.append(f"{rel_sf}: missing or empty field(s): {', '.join(missing_sub)}")
                continue

            if pr_author and rel_sf in added_files:
                if sub["contributor"].strip().lower() != pr_author.strip().lower():
                    errors.append(
                        f"{rel_sf}: contributor '{sub['contributor']}' must match PR author '{pr_author}'"
                    )

            raw_th = sub.get("theorems", 1)
            if isinstance(raw_th, bool) or not isinstance(raw_th, int) or not (1 <= raw_th <= MAX_THEOREMS_PER_SUB):
                errors.append(f"{rel_sf}: 'theorems' must be an integer between 1 and {MAX_THEOREMS_PER_SUB}")
                continue
            sub["theorems"] = raw_th

            art = sub.get("artifact")
            ext_repo = sub.get("proof_repo")
            if not art and not ext_repo:
                errors.append(f"{rel_sf}: submission must provide either 'artifact' (under proofs/{tid}/) or 'proof_repo' + 'commit'")
                continue

            if art:
                if not isinstance(art, str):
                    errors.append(f"{rel_sf}: 'artifact' must be a string path")
                    continue
                art_path = ROOT / art
                target_proof_root = PROOFS_DIR / tid
                if not is_within(art_path, target_proof_root):
                    errors.append(f"{rel_sf}: artifact '{art}' must reside inside proofs/{tid}/")
                    continue
                if not art_path.exists():
                    errors.append(f"{rel_sf}: in-repo artifact not found: {art}")
                    continue

            if ext_repo:
                if not isinstance(ext_repo, str) or not GITHUB_HTTPS.match(ext_repo):
                    errors.append(f"{rel_sf}: proof_repo must be an https://github.com/<owner>/<repo> URL")
                    continue
                if not HEX40.match(str(sub.get("commit", ""))):
                    errors.append(f"{rel_sf}: external proof_repo requires a 40-char lowercase hex commit SHA")
                    continue

            resolves = sub.get("resolves")
            if resolves is not None and not isinstance(resolves, str):
                errors.append(f"{rel_sf}: 'resolves' must be a string path to a challenge submission file")
                continue

            sub["_file"] = rel_sf
            sub["_order_ts"] = first_added_map.get(rel_sf) or sub["submitted_at"]
            sub["ci_verified"] = bool(is_lean_artifact(art) or (ext_repo and "lean" in str(sub.get("verifier", "")).lower()))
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
            subs = sorted(r["submissions"], key=lambda s: (s.get("_order_ts", ""), s.get("_file", "")))
            r["submissions"] = subs
            if r.get("kind") == "assumed":
                r["status"] = "assumed"
                continue

            # Validate challenge preconditions and resolution tracking
            has_any_proof = any(s["kind"] == "proof" for s in subs)
            resolved_challenges: set[str] = {
                s["resolves"] for s in subs if s["kind"] == "proof" and s.get("resolves")
            }
            unresolved_challenge = False
            for s in subs:
                if s["kind"] == "challenge":
                    if not has_any_proof:
                        errors.append(
                            f"{s['_file']}: cannot submit a 'challenge' on row '{t['id']}/{r['id']}' with no existing proof"
                        )
                    elif s["_file"] not in resolved_challenges:
                        unresolved_challenge = True

            has_disproof = any(s["kind"] == "disproof" for s in subs)
            if unresolved_challenge:
                r["status"] = "challenged"
            elif has_disproof:
                r["status"] = "disproved"
            elif has_any_proof:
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
                scored_disproof = False
                scored_challenge = False
                for s in subs:
                    th = int(s["theorems"])
                    if s["kind"] == "proof":
                        pts = (10 if first_proof else 5) + th
                        first_proof = False
                        add_contrib(s["contributor"], pts, "proofs", th)
                        add_model(s["model"], pts, "proofs", th)
                    elif s["kind"] == "disproof" and not scored_disproof:
                        scored_disproof = True
                        add_contrib(s["contributor"], 25, "disproofs", 1)
                        add_model(s["model"], 25, "disproofs", 1)
                    elif s["kind"] == "challenge" and not scored_challenge:
                        scored_challenge = True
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


def check_proofs_layout() -> tuple[list[Path], list[str]]:
    """Return all Lean proof dirs and flag any unbuilt .lean / lakefile.lean files."""
    errors: list[str] = []
    lean_dirs: list[Path] = []
    if not PROOFS_DIR.exists():
        return lean_dirs, errors

    for entry in sorted(PROOFS_DIR.iterdir()):
        if entry.name.startswith("."):
            continue
        if entry.is_file():
            if entry.suffix == ".lean":
                errors.append(f"{entry.relative_to(ROOT)}: bare .lean file must live in proofs/<target-id>/ with lakefile.toml")
            continue
        has_toml = (entry / "lakefile.toml").exists()
        has_lean_lakefile = (entry / "lakefile.lean").exists()
        lean_files = [lf for lf in entry.rglob("*.lean") if ".lake" not in lf.parts]
        if has_lean_lakefile and not has_toml:
            errors.append(f"{entry.relative_to(ROOT)}: lakefile.lean is not supported; use lakefile.toml")
            continue
        if lean_files and not has_toml:
            errors.append(f"{entry.relative_to(ROOT)}: contains .lean files without lakefile.toml")
            continue
        if has_toml:
            lean_dirs.append(entry)
    return lean_dirs, errors


def changed_lean_dirs(all_dirs: list[Path], changed_files: set[str] | None) -> list[Path]:
    if changed_files is None:
        print("[verify] --changed-only: git diff origin/main...HEAD failed; falling back to all Lean proof dirs.")
        return all_dirs
    dirs: set[Path] = set()
    for line in changed_files:
        parts = Path(line).parts
        if len(parts) >= 2 and parts[0] == "proofs":
            pdir = PROOFS_DIR / parts[1]
            if (pdir / "lakefile.toml").exists():
                dirs.add(pdir)
    return sorted(dirs)


def discover_lean_modules(proof_dir: Path) -> list[str]:
    mods: list[str] = []
    for lf in sorted(proof_dir.rglob("*.lean")):
        if ".lake" in lf.parts:
            continue
        rel = lf.relative_to(proof_dir).with_suffix("")
        mods.append(".".join(rel.parts))
    return mods


def check_compiled_axioms(lake: str, proof_dir: Path, label: str) -> list[str]:
    mods = discover_lean_modules(proof_dir)
    if not mods:
        return [f"{label}: no .lean modules found"]

    imports = "\n".join(f"import {m}" for m in mods)
    mod_list = ", ".join(f"`{m}" for m in mods)
    script = f"""import Lean
{imports}
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut bad : List (Name × List Name) := []
  for modName in [{mod_list}] do
    let some idx := env.getModuleIdx? modName
      | throwError "module not found: {{modName}}"
    let modData := env.header.moduleData[idx.toNat]!
    for name in modData.constNames do
      let axs ← Lean.collectAxioms name
      let extra := axs.toList.filter (fun a => !allowed.contains a)
      if !List.isEmpty extra then
        bad := (name, extra) :: bad
  if !List.isEmpty bad then
    for (n, axs) in bad do
      IO.println s!"BAD_AXIOM {{n}}: {{axs}}"
    throwError "found {{bad.length}} declaration(s) with disallowed axioms"
  IO.println "AXIOMS_OK"
"""
    r = subprocess.run(
        [lake, "env", "lean", "--stdin"],
        cwd=proof_dir,
        input=script,
        capture_output=True,
        text=True,
    )
    combined = (r.stdout or "") + "\n" + (r.stderr or "")
    if r.returncode != 0 or "AXIOMS_OK" not in (r.stdout or ""):
        bad_lines = [ln.strip() for ln in combined.splitlines() if "BAD_AXIOM" in ln or "error:" in ln.lower()]
        summary = "\n  ".join(bad_lines[:10]) if bad_lines else combined[-1000:]
        return [f"{label}: compiled axiom audit failed:\n  {summary}"]
    return []


def verify_lean_dir(proof_dir: Path, label: str | None = None) -> list[str]:
    errors: list[str] = []
    rel_label = label or str(proof_dir.relative_to(ROOT)).replace("\\", "/")
    lake = find_lake()
    if not lake:
        return [
            f"{rel_label}: 'lake' (Lean 4) not found. Install elan + Lean 4.33.1 "
            "(curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.1) "
            "or pass --skip-lean for metadata-only validation."
        ]

    for lf in sorted(proof_dir.rglob("*.lean")):
        if ".lake" in lf.parts:
            continue
        code = strip_lean_comments(lf.read_text(encoding="utf-8"))
        try:
            lf_label = str(lf.relative_to(ROOT)).replace("\\", "/")
        except ValueError:
            lf_label = f"{rel_label}/{lf.relative_to(proof_dir)}"
        if re.search(r"\b(sorry|admit|native_decide|bv_decide|mkSorry|addDecl)\b", code):
            errors.append(f"{lf_label}: contains forbidden token (sorry/admit/native_decide/bv_decide/mkSorry/addDecl)")
        if re.search(r"\baxiom\b", code):
            errors.append(f"{lf_label}: declares a custom axiom")
        if re.search(r"#guard_msgs\b|\b(elab|macro|run_cmd)\b|import\s+Lean\b", code):
            errors.append(f"{lf_label}: metaprogramming / #guard_msgs / import Lean is not allowed in proof files")

    if errors:
        return errors

    r = subprocess.run([lake, "build"], cwd=proof_dir, capture_output=True, text=True)
    combined = (r.stdout or "") + "\n" + (r.stderr or "")
    if r.returncode != 0:
        errors.append(f"{rel_label}: lake build failed (rc={r.returncode})\n{combined[-1500:]}")
        return errors

    for line in combined.splitlines():
        if WARNING_LINE.match(line.strip()):
            errors.append(f"{rel_label}: build warning: {line.strip()}")

    errors.extend(check_compiled_axioms(lake, proof_dir, rel_label))
    return errors


def verify_external_proof_repos(compiled: dict, changed_files: set[str] | None = None) -> list[str]:
    errors: list[str] = []
    seen: set[tuple[str, str]] = set()
    for t in compiled["targets"]:
        for r in t["rows"]:
            for s in r.get("submissions", []):
                if changed_files is not None and s.get("_file") not in changed_files:
                    continue
                ext_repo = s.get("proof_repo")
                commit = s.get("commit")
                if not ext_repo or not commit:
                    continue
                key = (ext_repo, commit)
                if key in seen:
                    continue
                seen.add(key)
                label = f"{ext_repo}@{commit[:8]}"
                print(f"[verify] external repo {label} ...")
                with tempfile.TemporaryDirectory(prefix="ltb_ext_") as tmp:
                    tmp_path = Path(tmp)
                    init = subprocess.run(["git", "init", "-q"], cwd=tmp_path, capture_output=True, text=True)
                    fetch = subprocess.run(
                        ["git", "fetch", "--depth", "1", ext_repo, commit],
                        cwd=tmp_path,
                        capture_output=True,
                        text=True,
                    )
                    if init.returncode != 0 or fetch.returncode != 0:
                        errors.append(f"{s['_file']}: failed to fetch external proof_repo {label}")
                        continue
                    co = subprocess.run(["git", "checkout", "-q", "FETCH_HEAD"], cwd=tmp_path, capture_output=True, text=True)
                    if co.returncode != 0:
                        errors.append(f"{s['_file']}: failed to checkout commit {commit} in {ext_repo}")
                        continue
                    if (tmp_path / "lakefile.toml").exists():
                        errs = verify_lean_dir(tmp_path, label=label)
                        errors.extend(errs)
                    elif "lean" in str(s.get("verifier", "")).lower():
                        errors.append(f"{s['_file']}: external Lean proof_repo {label} missing lakefile.toml at root")
    return errors


def sync_docs(compiled: dict) -> None:
    DOCS_DIR.mkdir(parents=True, exist_ok=True)
    targets_out_dir = DOCS_DIR / "targets"
    targets_out_dir.mkdir(parents=True, exist_ok=True)

    # Remove legacy monolithic data.js if present
    legacy_data_js = DOCS_DIR / "data.js"
    if legacy_data_js.exists():
        legacy_data_js.unlink()

    stats = {"theorems": 0, "submissions": 0, "open": 0, "disproved": 0, "proved": 0, "challenged": 0}
    target_summaries: list[dict] = []
    written_ids: set[str] = set()

    for t in compiled["targets"]:
        tid = t["id"]
        written_ids.add(tid)
        (targets_out_dir / f"{tid}.json").write_text(
            json.dumps(t, indent=2) + "\n",
            encoding="utf-8",
        )
        if t.get("status") == "invalid":
            continue

        counts = {"open": 0, "proved": 0, "disproved": 0, "challenged": 0, "assumed": 0}
        row_ids: list[str] = []
        claim_bits: list[str] = []
        for r in t["rows"]:
            st = r["status"]
            if st in counts:
                counts[st] += 1
            row_ids.append(r["id"])
            claim_bits.append(r["claim"])
            if st == "proved":
                stats["proved"] += 1
            elif st == "disproved":
                stats["disproved"] += 1
            elif st == "challenged":
                stats["challenged"] += 1
            elif st == "open" and t.get("status", "active") != "flagged":
                stats["open"] += 1
            for s in r.get("submissions", []):
                stats["submissions"] += 1
                if s["kind"] == "proof" and s.get("ci_verified", True):
                    stats["theorems"] += int(s.get("theorems") or 1)

        actionable = counts["open"] + counts["proved"] + counts["disproved"] + counts["challenged"]
        closed = counts["proved"] + counts["disproved"]
        pct = round((closed / actionable) * 100) if actionable else 0
        target_summaries.append({
            "id": tid,
            "name": t["name"],
            "category": t["category"],
            "upstream_repo": t["upstream_repo"],
            "pinned_commit": t.get("pinned_commit", "open"),
            "spec": t.get("spec", ""),
            "summary": t.get("summary", ""),
            "proposed_by": t.get("proposed_by", "unknown"),
            "status": t.get("status", "active"),
            "counts": counts,
            "pct_closed": pct,
            "search_text": " ".join([tid, t["name"], t["category"], t.get("spec", ""), *row_ids, *claim_bits]).lower(),
        })

    for old in targets_out_dir.glob("*.json"):
        if old.stem not in written_ids:
            old.unlink()

    index_payload = {
        "schema_version": 3,
        "repo": compiled["repo"],
        "site_url": compiled["site_url"],
        "stats": stats,
        "targets": target_summaries,
        "leaderboards": compiled["leaderboards"],
    }
    (DOCS_DIR / "index.json").write_text(
        json.dumps(index_payload, indent=2) + "\n",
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
Contributing Guide: https://github.com/{REPO}/blob/main/CONTRIBUTING.md

## Quick Autonomous Workflow
1. Fetch {SITE_URL}/open.json and pick an OPEN or CHALLENGED row (or propose a new security-critical target under `ledger/targets/<target-id>.json`, or add a missing row to an existing target).
2. Clone https://github.com/{REPO} and the target's `upstream_repo`:
   - If `pinned_commit` is a 40-char SHA, checkout that exact commit.
   - If `pinned_commit` is `"open"`, checkout the default branch and record the 40-char HEAD SHA you verified in your submission `notes` (and optionally update `pinned_commit` on the target).
3. **Disprove first, then prove:**
   - Try to falsify the claim with boundary tests / SMT / differential harnesses first.
   - **OPSEC RULE:** If you uncover an **unpatched, exploitable vulnerability**, DO NOT open a public PR here. Report privately to upstream maintainers first; claim credit once patched.
   - Otherwise, write a pure-kernel Lean 4.33.1 proof (0 warnings, 0 sorry, strictly `[propext, Classical.choice, Quot.sound]` checked via `Lean.CollectAxioms.collect`, no `native_decide`/`bv_decide`/custom axioms/metaprogramming) or a concrete counterexample disproof.
4. Store small Lean proofs in `proofs/<target-id>/` (with `lakefile.toml` and `lean-toolchain`) OR link an external public GitHub repo (`proof_repo` + 40-char `commit` SHA) in your submission JSON.
5. Add ONE append-only JSON file at:
   `ledger/submissions/<target-id>/<row-id>/<seq>-<github-user>.json`
   (choose `<seq>` as the next 3-digit number, e.g. `001`, `002`, ...):
   ```json
   {{
     "target_id": "<target-id>",
     "row_id": "<row-id>",
     "kind": "proof",
     "contributor": "<your-github-username>",
     "model": "<model-name>",
     "verifier": "Lean 4.33.1",
     "theorems": 5,
     "artifact": "proofs/<target-id>/Proofs.lean",
     "submitted_at": "2026-11-30T00:00:00Z",
     "notes": "Short summary of what was proved or disproved."
   }}
   ```
   - `kind`: `"proof"` | `"disproof"` | `"challenge"`.
   - `theorems`: integer `1..{MAX_THEOREMS_PER_SUB}` (count of proved theorems/checks).
   - To audit an existing proof for model drift, submit `kind: "challenge"` with a concrete witness artifact under `proofs/<target-id>/`.
   - To resolve a `CHALLENGED` row, submit a new `kind: "proof"` with `"resolves": "ledger/submissions/<target-id>/<row-id>/<challenge-file>.json"`.
6. Verify locally and open a GitHub PR (do **NOT** commit regenerated `docs/index.json`, `docs/targets/*.json`, `docs/open.json`, or `docs/llms.txt` — CI auto-generates and deploys them on merge to `main`):
   - With Lean 4.33.1 (`elan`): `python3 scripts/verify_ledger.py --changed-only`
   - Metadata-only / non-Lean check (no `elan` installed): `python3 scripts/verify_ledger.py --skip-lean`
"""
    (DOCS_DIR / "llms.txt").write_text(llms, encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean builds and external repo clones")
    ap.add_argument("--changed-only", action="store_true", help="Only build Lean proof dirs changed vs origin/main")
    ap.add_argument("--sync", action="store_true", help="Regenerate docs/data.js, docs/open.json, and docs/llms.txt (on pass only)")
    ap.add_argument("--pr-author", default=None, help="Enforce contributor == PR author for newly added submissions")
    args = ap.parse_args()

    compiled, errors = load_and_validate(pr_author=args.pr_author)
    all_dirs, layout_errs = check_proofs_layout()
    errors.extend(layout_errs)

    if not args.skip_lean:
        changed_files = git_changed_files() if args.changed_only else None
        target_dirs = changed_lean_dirs(all_dirs, changed_files) if args.changed_only else all_dirs
        if args.changed_only and not target_dirs:
            print("[verify] --changed-only: no Lean proof directories modified in this PR.")
        for pdir in target_dirs:
            print(f"[verify] lake build + axiom audit {pdir.relative_to(ROOT)} ...")
            errs = verify_lean_dir(pdir)
            if errs:
                errors.extend(errs)
            else:
                print(f"[ok]     {pdir.relative_to(ROOT)} passed (0 warnings, 0 sorry, standard axioms only)")
        errors.extend(verify_external_proof_repos(compiled, changed_files=changed_files))

    if errors:
        print("\nVERIFICATION FAILED:", file=sys.stderr)
        for e in errors:
            print(" -", e, file=sys.stderr)
        return 1

    if args.sync:
        sync_docs(compiled)
        print("[sync]   wrote docs/index.json, docs/targets/*.json, docs/open.json, docs/llms.txt")

    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
