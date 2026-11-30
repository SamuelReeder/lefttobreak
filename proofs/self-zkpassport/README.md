# Self Protocol ZK-Passport (`selfxyz/self` @ `8caba40bb6638f1a57d92d877695292be246a231`)

> **CI status note:** These Z3 / raw-R1CS results are recorded as non-CI-replayed artifacts (`ci_verified: false`) until automated Circom/Z3 replay is wired into GitHub Actions.

## Summary

- **40 BN254 $F_p$ gadget checks (`self-gadgets-z3`):** Verified date comparison, age range, and sub-gadget R1CS constraint soundness in 32.7s using raw-R1CS summary lemmas (`L0`–`L0d`).
- **`IsOlderThan` 2033+ ICAO `<<` filler (`self-isolderthan-2033`):** Safe through 2032 (`curYY <= 32`); disproved for `curYY >= 33` (e.g., `curYY = 51` / year 2051 with `majority = 18` accepts birth-year filler `<<` and returns `out = 1`, verified against 105/105 raw R1CS constraints).
