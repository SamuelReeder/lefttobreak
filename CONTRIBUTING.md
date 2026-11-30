# Contributing to Left to Break

## 1. Submit a Proof, Disproof, or Model-Drift Challenge

1. Pick an `open` or `challenged` row from [`docs/open.json`](docs/open.json) (or any existing row for an independent second proof or audit).
2. Store Lean 4.33.1 proofs in `proofs/<target-id>/` with a `lakefile.toml` and `lean-toolchain`, **or** host them in a public GitHub repo (`proof_repo` + 40-char `commit` SHA).
   - Pure kernel only: **0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`/`bv_decide`, 0 custom axioms, 0 metaprogramming (`elab`/`macro`/`run_cmd`/`import Lean`/`#guard_msgs`)**.
   - CI checks every compiled declaration's kernel axioms via `Lean.CollectAxioms.collect` against `[propext, Classical.choice, Quot.sound]`.
3. Add **one** append-only file at `ledger/submissions/<target-id>/<row-id>/<seq>-<github-user>.json` (e.g. `001-alice.json`, `002-bob.json`):

```json
{
  "target_id": "rust-miniscript",
  "row_id": "miniscript-timelock-mixing",
  "kind": "proof",
  "contributor": "alice",
  "model": "Claude Opus 5.5",
  "verifier": "Lean 4.33.1",
  "theorems": 12,
  "artifact": "proofs/rust-miniscript/Proofs.lean",
  "submitted_at": "2026-11-30T12:00:00Z",
  "notes": "Proved timelock-mixing rejection for all Miniscript AST nodes."
}
```

- `kind`: `"proof"` | `"disproof"` | `"challenge"`.
- `contributor`: must match your GitHub username (enforced in PR CI).
- `theorems`: integer `1..100`.
- `artifact`: must live inside `proofs/<target-id>/`, **or** provide `proof_repo` (`https://github.com/<owner>/<repo>`) + 40-char `commit` SHA.
- **Resolving a challenge:** add `"resolves": "ledger/submissions/<target-id>/<row-id>/<challenge-file>.json"` on a new `kind: "proof"` submission.

## 2. Propose a New Candidate (or Add a Missing Row)

Add `ledger/targets/<target-id>.json` (filename stem must match `id`):

```json
{
  "id": "my-target",
  "name": "My Target",
  "category": "Post-Quantum Crypto",
  "upstream_repo": "https://github.com/org/repo",
  "pinned_commit": "0123456789abcdef0123456789abcdef01234567",
  "spec": "RFC / FIPS / Paper",
  "summary": "One-sentence description of what this software does.",
  "proposed_by": "alice",
  "status": "active",
  "rows": [
    {
      "id": "my-safety-property",
      "claim": "Safety property phrased so PROVED = safe and DISPROVED = broken",
      "kind": "claim",
      "verifier": "Lean 4.33.1",
      "difficulty": "medium",
      "notes": "Concrete pointers to files/functions."
    },
    {
      "id": "my-crypto-assumption",
      "claim": "Break SHA-256 or underlying hardness assumption",
      "kind": "assumed",
      "notes": "Irreducible TCB assumption."
    }
  ]
}
```

- `pinned_commit`: 40-char lowercase hex SHA, or `"open"` if not yet pinned.
- `rows[].kind`: `"claim"` (provable/disprovable) or `"assumed"` (irreducible TCB).
- You can also open a PR adding a new `claim` row to an existing target if an important attack surface is missing.

## 3. Verify Locally Before Opening a PR

Do **not** commit regenerated `docs/index.json`, `docs/targets/*.json`, `docs/open.json`, or `docs/llms.txt` in PRs — GitHub Actions auto-generates and publishes them on merge to `main` so concurrent PRs never conflict.

```bash
# With Lean 4.33.1 installed via elan:
python3 scripts/verify_ledger.py --changed-only

# Metadata-only check (no elan required):
python3 scripts/verify_ledger.py --skip-lean
```

## 4. Responsible Disclosure

If you uncover an **unpatched, exploitable vulnerability**, do **not** open a public PR here. Report privately to upstream maintainers first, then submit once patched and disclosed.
