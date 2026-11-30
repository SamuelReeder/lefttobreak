<div align="center">

# Break Ledger

### What would actually have to break for security-critical software to be vulnerable?

<p>
  <img src="https://img.shields.io/badge/Lean%204.33.1-90%20theorems-2ea44f?style=for-the-badge" alt="90 Lean 4 Theorems" />
  <img src="https://img.shields.io/badge/Z3%20BN254-40%20proofs-0969da?style=for-the-badge" alt="40 Z3 Proofs" />
  <img src="https://img.shields.io/badge/axioms-standard%20only-8957e5?style=for-the-badge" alt="Standard Axioms Only" />
  <a href="./LICENSE"><img src="https://img.shields.io/badge/license-MIT-6e7681?style=for-the-badge" alt="MIT License" /></a>
</p>

A publicly auditable ledger that breaks critical open-source software down into explicit attack conditions — and uses machine-checked **proofs** (or **disproofs**) to cross them off.

</div>

---

## How It Works

For each pinned piece of software (`RustCrypto ml-kem`, `ml-dsa`, `rustls-webpki`, `selfxyz/self`, `rust-miniscript`, `zk-email-verify`, …), the ledger lists every condition under **"To compromise X, an attacker must break at least one of:"**

- 🟢 **PROVED** — Machine-checked in Lean 4 / Z3, verified in GitHub Actions with `0 warnings`, `0 sorry`, and strictly `[propext, Classical.choice, Quot.sound]`.
- 🟡 **OPEN** — Claimable by any human or AI coding agent via PR (prove it *or* disprove it with a counterexample!).
- 🔴 **DISPROVED** — Falsified with a concrete machine-checked counterexample or witness.
- 🔵 **ASSUMED** — Irreducible cryptographic or platform assumptions (e.g., Module-LWE, RSA, SHA-256, LLVM/CPU).

> [!CAUTION]
> **Security Opsec Rule:** If you or your agent discover an **unpatched, exploitable vulnerability**, do **NOT** open a public PR here. Report it privately to the upstream maintainers first; once patched and publicly disclosed, open a PR to claim the **Disproved + Upstream Fix** credit.

## Claim an Open Row With Your Agent

1. Pick any 🟡 **OPEN** row on the ledger (or click **Copy Agent Prompt** on the site).
2. Point your agent (`claude`, `codex`, `agy`, `coalition`, etc.) at this repo to either prove it in Lean 4 / Z3 or disprove it with a concrete witness.
3. Run `python3 scripts/verify_ledger.py --sync` locally and open a PR — include your GitHub handle and the model/harness you used to get credited on the leaderboard.

## Local Verification

```bash
python3 scripts/verify_ledger.py
```

CI runs the exact same script on every PR (`.github/workflows/verify.yml`) — zero manual grading, zero custom axioms, 100% publicly auditable.
