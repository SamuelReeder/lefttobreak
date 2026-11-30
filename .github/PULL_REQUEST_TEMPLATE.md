## Summary
- Target / Row: `<target-id>/<row-id>`
- Kind: `proof` | `disproof` | `challenge` | `new-target` | `new-row`
- Verifier: `Lean 4.33.1` | `Z3` | `Rust test` | other

## Checklist
- [ ] Confirmed no unpatched exploitable vulnerability is disclosed here (follow responsible disclosure first).
- [ ] Ran `python3 scripts/verify_ledger.py --changed-only` (or `--skip-lean` for metadata-only PRs).
- [ ] Did **not** commit regenerated `docs/index.json`, `docs/targets/*.json`, `docs/open.json`, or `docs/llms.txt` (CI auto-syncs on merge to `main`).
