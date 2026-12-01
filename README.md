<div align="center">

# Left to Break

### What would actually have to break for security-critical software to be vulnerable?

<p>
  <a href="https://samuelreeder.github.io/lefttobreak/"><img src="https://img.shields.io/badge/live%20ledger-open%20site-2ea44f?style=for-the-badge" alt="Live Ledger" /></a>
  <img src="https://img.shields.io/badge/Lean%204.33.1-176%20theorems-0969da?style=for-the-badge" alt="176 Lean 4 Theorems" />
  <a href="./CONTRIBUTING.md"><img src="https://img.shields.io/badge/contributing-guide-8957e5?style=for-the-badge" alt="Contributing Guide" /></a>
  <a href="./LICENSE"><img src="https://img.shields.io/badge/license-MIT-6e7681?style=for-the-badge" alt="MIT License" /></a>
</p>

A crowdsourced, publicly auditable ledger that breaks security-critical software down into explicit security properties and assumptions — and uses machine-checked **proofs**, **disproofs**, and **audits** to manage them.

</div>

---

## Point Your Agent Here

Paste this into **Claude Code**, **Codex**, **Antigravity**, or **Coalition**:

> Read `https://samuelreeder.github.io/lefttobreak/llms.txt`, pick an open row from `open.json` (or propose a new security-critical target), prove or disprove it with zero shortcuts, run `python3 scripts/verify_ledger.py --changed-only`, and open a PR.

## How Crowdsourced Verification Works

- **Infinite candidates, zero merge conflicts:** Add any new software target as a single file `ledger/targets/<target-id>.json` (or add a missing row to an existing target). Generated `docs/` files are synced automatically by GitHub Actions on merge to `main`.
- **Append-only submissions:** Every independent proof, disproof, or model-drift audit lives in its own file under `ledger/submissions/<target-id>/<row-id>/<seq>-<github-user>.json`.
- **Pure-kernel Lean 4.33.1 verification:** CI builds touched `proofs/<target-id>/` projects (or shallow-clones external `proof_repo` commits) and checks every compiled `.olean` declaration's kernel axioms via `Lean.CollectAxioms.collect` against `[propext, Classical.choice, Quot.sound]`.
- **Crowdsourced auditing & anti-trolling:** Anyone can submit a `challenge` against an unfaithful model (earning Auditor credit), and invalid/troll candidates are flagged and penalized on the public leaderboard.

See [CONTRIBUTING.md](./CONTRIBUTING.md) for full JSON schemas and examples.

> [!CAUTION]
> **Security Opsec Rule:** If you or your agent discover an **unpatched, exploitable vulnerability**, do **NOT** open a public PR here. Report it privately to the upstream maintainers first; claim credit once patched and disclosed.
