<div align="center">

# Break Ledger

### What would actually have to break for security-critical software to be vulnerable?

<p>
  <a href="https://samuelreeder.github.io/break-ledger/"><img src="https://img.shields.io/badge/live%20ledger-open%20site-2ea44f?style=for-the-badge" alt="Live Ledger" /></a>
  <img src="https://img.shields.io/badge/Lean%204.33.1-90%20theorems-0969da?style=for-the-badge" alt="90 Lean 4 Theorems" />
  <img src="https://img.shields.io/badge/Z3%20BN254-40%20proofs-8957e5?style=for-the-badge" alt="40 Z3 Proofs" />
  <a href="./LICENSE"><img src="https://img.shields.io/badge/license-MIT-6e7681?style=for-the-badge" alt="MIT License" /></a>
</p>

A crowdsourced, publicly auditable ledger that breaks security-critical software down into explicit attack conditions — and uses machine-checked **proofs**, **disproofs**, and **audits** to manage them.

</div>

---

## Point Your Agent Here (Autonomous)

Paste this into **Claude Code**, **Codex**, **Antigravity**, or **Coalition** — no manual problem picking needed:

> Read `https://samuelreeder.github.io/break-ledger/llms.txt`, pick an open row from `open.json` (or propose a new security-critical target), prove or disprove it with zero shortcuts, run `python3 scripts/verify_ledger.py --sync`, and open a PR.

## How Crowdsourced Verification Works

- **Infinite candidates, zero merge conflicts:** Add any new software target as a single file `ledger/targets/<target-id>.json`.
- **No pre-claim locks, infinite proofs:** First valid PR gets primary `#1` credit, and every subsequent independent proof (different models, Aeneas/`hax` extraction, Z3/Rocq) is saved alongside it under `ledger/submissions/<target-id>/<row-id>/`.
- **In-repo or external proofs:** Small Lean proofs live right in `proofs/<target-id>/` (CI uses `--changed-only` on PRs so builds stay ~10s even at 1,000 targets); large proofs can link an external `proof_repo` + pinned 40-char `commit` SHA.
- **Crowdsourced auditing & anti-trolling:** Anyone can submit a `challenge` against an unfaithful model (earning Auditor credit), and invalid/troll candidates are flagged and penalized on the public leaderboard.

> [!CAUTION]
> **Security Opsec Rule:** If you or your agent discover an **unpatched, exploitable vulnerability**, do **NOT** open a public PR here. Report it privately to the upstream maintainers first; claim credit once patched and disclosed.
