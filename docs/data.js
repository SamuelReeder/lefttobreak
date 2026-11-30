// Auto-generated from ledger/ by scripts/verify_ledger.py
window.LEFT_TO_BREAK_DATA = {
  "schema_version": 2,
  "repo": "SamuelReeder/lefttobreak",
  "site_url": "https://samuelreeder.github.io/lefttobreak",
  "targets": [
    {
      "id": "rust-miniscript",
      "name": "rust-miniscript",
      "category": "Bitcoin Consensus",
      "upstream_repo": "https://github.com/rust-bitcoin/rust-miniscript",
      "pinned_commit": "open",
      "spec": "BIP-379 / Miniscript Type System",
      "summary": "Policy compiler and type system guaranteeing Bitcoin script soundness, non-malleability, and witness bounds.",
      "proposed_by": "SamuelReeder",
      "status": "active",
      "rows": [
        {
          "id": "miniscript-type-soundness",
          "claim": "B/V/K/W type rules guarantee every well-typed Miniscript compiles to a sound, non-malleable Bitcoin Script",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "difficulty": "medium",
          "notes": "Great first target for pure-kernel Lean 4 inductive AST proofs.",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "miniscript-timelock-mixing",
          "claim": "Timelock-mixing detector rejects all policies combining incompatible height-based and time-based locks",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "difficulty": "medium",
          "notes": "Claimable via PR with Lean 4 proof or Rust counterexample.",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "miniscript-crypto-hardness",
          "claim": "Break secp256k1 ECDSA/Schnorr, SHA-256, or Bitcoin Core script interpreter consensus",
          "kind": "assumed",
          "notes": "Irreducible cryptographic & consensus assumption.",
          "submissions": [],
          "status": "assumed"
        }
      ]
    },
    {
      "id": "rustcrypto-ml-dsa",
      "name": "RustCrypto ml-dsa",
      "category": "Post-Quantum Crypto",
      "upstream_repo": "https://github.com/RustCrypto/signatures",
      "pinned_commit": "c361a24d2360fc07ba6b5107fbf5aa94c5251442",
      "spec": "NIST FIPS 204 (ML-DSA-44/65/87)",
      "summary": "Pure-Rust FIPS 204 digital signatures (Power2Round, Decompose, MakeHint/UseHint, canonical HintBitPack/Unpack).",
      "proposed_by": "SamuelReeder",
      "status": "active",
      "rows": [
        {
          "id": "mldsa-power2round",
          "claim": "Power2Round (Alg 35) is panic-free, within spec bounds, and satisfies (r1 * 2^13 + r0) mod q = r for all r < q",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "notes": "Panic freedom, exact spec match, bounds, and (r1*2^13 + r0) % Q = r for all r < Q.",
          "submissions": [
            {
              "target_id": "rustcrypto-ml-dsa",
              "row_id": "mldsa-power2round",
              "kind": "proof",
              "contributor": "SamuelReeder",
              "model": "Gemini 4 Neon + Opus 5.5",
              "verifier": "Lean 4.33.1",
              "theorems": 3,
              "artifact": "proofs/rustcrypto-ml-dsa/Proofs.lean",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "Panic freedom, exact spec match, bounds, and (r1*2^13 + r0) % Q = r for all r < Q.",
              "_file": "ledger/submissions/rustcrypto-ml-dsa/mldsa-power2round/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": true
            }
          ],
          "status": "proved"
        },
        {
          "id": "mldsa-decompose",
          "claim": "Decompose / HighBits / LowBits (Algs 36-38), Barrett / ct_div, and the r - r0 = q - 1 wrap case match FIPS 204",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "notes": "Proved for both gamma2 = 95,232 (ML-DSA-44) and 261,888 (ML-DSA-65/87), including wrap-around edge case.",
          "submissions": [
            {
              "target_id": "rustcrypto-ml-dsa",
              "row_id": "mldsa-decompose",
              "kind": "proof",
              "contributor": "SamuelReeder",
              "model": "Gemini 4 Neon + Opus 5.5",
              "verifier": "Lean 4.33.1",
              "theorems": 12,
              "artifact": "proofs/rustcrypto-ml-dsa/Proofs.lean",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "Proved for both gamma2 = 95,232 (ML-DSA-44) and 261,888 (ML-DSA-65/87), including wrap-around edge case.",
              "_file": "ledger/submissions/rustcrypto-ml-dsa/mldsa-decompose/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": true
            }
          ],
          "status": "proved"
        },
        {
          "id": "mldsa-hints-reconstruct",
          "claim": "MakeHint / UseHint (Algs 39-40) match FIPS 204 and satisfy UseHint(MakeHint(z, r), r) = HighBits(r + z) for ||z||_inf <= gamma2",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "notes": "Proves UseHint(MakeHint(z, r), r) = HighBits(r + z) at both spec and Rust model levels.",
          "submissions": [
            {
              "target_id": "rustcrypto-ml-dsa",
              "row_id": "mldsa-hints-reconstruct",
              "kind": "proof",
              "contributor": "SamuelReeder",
              "model": "Gemini 4 Neon + Opus 5.5",
              "verifier": "Lean 4.33.1",
              "theorems": 8,
              "artifact": "proofs/rustcrypto-ml-dsa/Proofs.lean",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "Proves UseHint(MakeHint(z, r), r) = HighBits(r + z) at both spec and Rust model levels.",
              "_file": "ledger/submissions/rustcrypto-ml-dsa/mldsa-hints-reconstruct/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": true
            }
          ],
          "status": "proved"
        },
        {
          "id": "mldsa-hint-canonical",
          "claim": "HintBitPack / HintBitUnpack (Algs 20-21) form a canonical bijection and strictly reject all malformed/malleable encodings",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "notes": "Full bijection + non-malleability + strict rejection of all 4 malformed classes across ML-DSA-44/65/87.",
          "submissions": [
            {
              "target_id": "rustcrypto-ml-dsa",
              "row_id": "mldsa-hint-canonical",
              "kind": "proof",
              "contributor": "SamuelReeder",
              "model": "Gemini 4 Neon",
              "verifier": "Lean 4.33.1",
              "theorems": 9,
              "artifact": "proofs/rustcrypto-ml-dsa/Proofs.lean",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "Full bijection + non-malleability + strict rejection of all 4 malformed classes across ML-DSA-44/65/87.",
              "_file": "ledger/submissions/rustcrypto-ml-dsa/mldsa-hint-canonical/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": true
            }
          ],
          "status": "proved"
        },
        {
          "id": "mldsa-signing-loop",
          "claim": "Signing rejection loop norm bounds (||z||_inf < gamma1 - beta, ||r0||_inf < gamma2 - beta) and NTT correctness",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "difficulty": "hard",
          "notes": "Complemented today by 34,334+ Rust differential checks against libcrux-ml-dsa.",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "mldsa-constant-time",
          "claim": "No secret-dependent timing or memory access during signing in release assembly",
          "kind": "claim",
          "verifier": "checkct / asm",
          "difficulty": "medium",
          "notes": "Functional Lean proofs do not model timing side channels.",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "mldsa-crypto-hardness",
          "claim": "Break Module-LWE / Module-SIS or SHAKE256",
          "kind": "assumed",
          "notes": "Irreducible cryptographic hardness assumption.",
          "submissions": [],
          "status": "assumed"
        },
        {
          "id": "mldsa-platform",
          "claim": "Compromise rustc / LLVM codegen or CPU hardware integrity",
          "kind": "assumed",
          "notes": "Irreducible platform TCB.",
          "submissions": [],
          "status": "assumed"
        }
      ],
      "proof_dir": "proofs/rustcrypto-ml-dsa"
    },
    {
      "id": "rustcrypto-ml-kem",
      "name": "RustCrypto ml-kem",
      "category": "Post-Quantum Crypto",
      "upstream_repo": "https://github.com/RustCrypto/KEMs",
      "pinned_commit": "b26db85a9b44e532a0167333ce34743b6886e22c",
      "spec": "NIST FIPS 203 (ML-KEM-512/768/1024)",
      "summary": "Pure-Rust FIPS 203 key encapsulation mechanism (ml-kem + module-lattice + montgomery.rs).",
      "proposed_by": "SamuelReeder",
      "status": "active",
      "rows": [
        {
          "id": "mlkem-compress",
          "claim": "Compress / Decompress (all d <= 11) match exact FIPS 203 rational rounding without u64/u32 overflow",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "notes": "Proved exact rational rounding + no overflow for all canonical inputs.",
          "submissions": [
            {
              "target_id": "rustcrypto-ml-kem",
              "row_id": "mlkem-compress",
              "kind": "proof",
              "contributor": "SamuelReeder",
              "model": "Opus 5.5",
              "verifier": "Lean 4.33.1",
              "theorems": 6,
              "artifact": "proofs/rustcrypto-ml-kem/Proofs.lean",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "Proved exact rational rounding + no overflow for all canonical inputs.",
              "_file": "ledger/submissions/rustcrypto-ml-kem/mlkem-compress/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": true
            }
          ],
          "status": "proved"
        },
        {
          "id": "mlkem-encoding",
          "claim": "ByteEncode_12 / ByteDecode_12 form a bijection and encapsulation-key re-encode accepts iff every 12-bit field < 3329",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "notes": "Bijection + proves pke.rs:253 re-encode check accepts iff every 12-bit field < 3329.",
          "submissions": [
            {
              "target_id": "rustcrypto-ml-kem",
              "row_id": "mlkem-encoding",
              "kind": "proof",
              "contributor": "SamuelReeder",
              "model": "Opus 5.5",
              "verifier": "Lean 4.33.1",
              "theorems": 8,
              "artifact": "proofs/rustcrypto-ml-kem/Proofs.lean",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "Bijection + proves pke.rs:253 re-encode check accepts iff every 12-bit field < 3329.",
              "_file": "ledger/submissions/rustcrypto-ml-kem/mlkem-encoding/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": true
            }
          ],
          "status": "proved"
        },
        {
          "id": "mlkem-modular-ntt-bounds",
          "claim": "Montgomery / i16 Barrett reduction, butterfly arithmetic, and K <= 4 accumulation stay within bounds without overflow",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "notes": "Includes proving i16 wrapping_mul overflow is restored exactly by wrapping_sub.",
          "submissions": [
            {
              "target_id": "rustcrypto-ml-kem",
              "row_id": "mlkem-modular-ntt-bounds",
              "kind": "proof",
              "contributor": "SamuelReeder",
              "model": "Opus 5.5",
              "verifier": "Lean 4.33.1",
              "theorems": 13,
              "artifact": "proofs/rustcrypto-ml-kem/Proofs.lean",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "Includes proving i16 wrapping_mul overflow is restored exactly by wrapping_sub.",
              "_file": "ledger/submissions/rustcrypto-ml-kem/mlkem-modular-ntt-bounds/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": true
            }
          ],
          "status": "proved"
        },
        {
          "id": "mlkem-barrett-boundary",
          "claim": "Unconstrained module-lattice::barrett_reduce returns canonical output for all u32",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "notes": "Formal counterexample at x = 23,419,515 (returns 3329). Unreachable in ml-kem (inputs <= 11,075,584).",
          "submissions": [
            {
              "target_id": "rustcrypto-ml-kem",
              "row_id": "mlkem-barrett-boundary",
              "kind": "disproof",
              "contributor": "SamuelReeder",
              "model": "Opus 5.5",
              "verifier": "Lean 4.33.1",
              "theorems": 1,
              "artifact": "proofs/rustcrypto-ml-kem/Proofs.lean",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "Formal counterexample at x = 23,419,515 (returns 3329). Unreachable in ml-kem (inputs <= 11,075,584).",
              "_file": "ledger/submissions/rustcrypto-ml-kem/mlkem-barrett-boundary/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": true
            }
          ],
          "status": "disproved"
        },
        {
          "id": "mlkem-ntt-functional",
          "claim": "Full NTT / InvNTT loop + zeta table equals polynomial multiplication in Z_q[X]/(X^256 + 1)",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "difficulty": "hard",
          "notes": "Per-lane butterfly bounds are proved; full loop & zeta-table functional equivalence is open.",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "mlkem-constant-time",
          "claim": "No secret-dependent branches or memory accesses in compiled release assembly",
          "kind": "claim",
          "verifier": "checkct / asm",
          "difficulty": "medium",
          "notes": "Functional Lean proofs do not model timing side channels.",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "mlkem-translation-fidelity",
          "claim": "Mechanical Rust-to-Lean extraction (eliminating manual translation from TCB)",
          "kind": "claim",
          "verifier": "Aeneas / hax",
          "difficulty": "hard",
          "notes": "Currently hand-translated + cross-checked by 26,520+ live Rust differential tests vs. libcrux.",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "mlkem-crypto-hardness",
          "claim": "Break Module-LWE (ML-KEM-512/768/1024) or SHA3 / SHAKE256",
          "kind": "assumed",
          "notes": "Irreducible cryptographic hardness assumption.",
          "submissions": [],
          "status": "assumed"
        },
        {
          "id": "mlkem-platform",
          "claim": "Compromise rustc / LLVM codegen or CPU hardware integrity",
          "kind": "assumed",
          "notes": "Irreducible platform TCB.",
          "submissions": [],
          "status": "assumed"
        }
      ],
      "proof_dir": "proofs/rustcrypto-ml-kem"
    },
    {
      "id": "rustls-webpki",
      "name": "rustls-webpki",
      "category": "Web PKI / TLS",
      "upstream_repo": "https://github.com/rustls/webpki",
      "pinned_commit": "8a6733bcc8e574cf63daed2849eee68af453dfdd",
      "spec": "RFC 5280 (X.509 Name Constraints & DER)",
      "summary": "Pure-Rust X.509 certificate verification library used across the Rust TLS ecosystem.",
      "proposed_by": "SamuelReeder",
      "status": "active",
      "rows": [
        {
          "id": "webpki-name-constraints",
          "claim": "Name constraints enforce excluded-subtree dominance, permitted-subtree matching, IPv4/IPv6 CIDR masks, DNS label boundaries, and canonical DER lengths",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "notes": "30 pure-kernel theorems covering excluded dominance, CIDR masks, DNS label boundaries, and DER lengths up to 2^32 - 1.",
          "submissions": [
            {
              "target_id": "rustls-webpki",
              "row_id": "webpki-name-constraints",
              "kind": "proof",
              "contributor": "SamuelReeder",
              "model": "Astra 6.2",
              "verifier": "Lean 4.33.1",
              "theorems": 30,
              "artifact": "proofs/rustls-webpki/Conformance.lean",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "30 pure-kernel theorems covering excluded dominance, CIDR masks, DNS label boundaries, and DER lengths up to 2^32 - 1.",
              "_file": "ledger/submissions/rustls-webpki/webpki-name-constraints/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": true
            }
          ],
          "status": "proved"
        },
        {
          "id": "webpki-rollover",
          "claim": "Non-final self-issued rollover intermediates are exempt from name constraints per RFC 5280 \u00a74.2.1.10",
          "kind": "claim",
          "verifier": "Rust integration test",
          "notes": "Confirmed over-rejection (intentional stricter-than-spec policy, tracked in rustls/webpki#538 WONTFIX).",
          "submissions": [
            {
              "target_id": "rustls-webpki",
              "row_id": "webpki-rollover",
              "kind": "disproof",
              "contributor": "SamuelReeder",
              "model": "Opus 5.5",
              "verifier": "Rust integration test",
              "theorems": 1,
              "artifact": "proofs/rustls-webpki/README.md",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "Confirmed over-rejection (intentional stricter-than-spec policy, tracked in rustls/webpki#538 WONTFIX).",
              "_file": "ledger/submissions/rustls-webpki/webpki-rollover/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": false
            }
          ],
          "status": "disproved"
        },
        {
          "id": "webpki-path-building",
          "claim": "Certificate chain path-building termination, depth-limit enforcement, and key-usage/EKU checks",
          "kind": "claim",
          "verifier": "Lean 4.33.1",
          "difficulty": "medium",
          "notes": "Path-building state machine beyond single-step name-constraint matching is not yet formalized.",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "webpki-crypto-hardness",
          "claim": "Forge RSA / ECDSA / Ed25519 signatures or compromise a trusted Root CA",
          "kind": "assumed",
          "notes": "Irreducible cryptographic & PKI trust-store assumption.",
          "submissions": [],
          "status": "assumed"
        }
      ],
      "proof_dir": "proofs/rustls-webpki"
    },
    {
      "id": "self-zkpassport",
      "name": "Self Protocol ZK-Passport",
      "category": "ZK Circuits",
      "upstream_repo": "https://github.com/selfxyz/self",
      "pinned_commit": "8caba40bb6638f1a57d92d877695292be246a231",
      "spec": "ICAO 9303 ePassport + BN254 R1CS Soundness",
      "summary": "Circom ZK-proof-of-personhood circuits verifying ePassport dates, ages, and selective disclosures.",
      "proposed_by": "SamuelReeder",
      "status": "active",
      "rows": [
        {
          "id": "self-gadgets-z3",
          "claim": "Date comparison, age range, and sub-gadget constraint soundness (40 BN254 checks)",
          "kind": "claim",
          "verifier": "Z3 + raw R1CS replay",
          "notes": "40 BN254 F_p checks in 32.7s using proved raw-R1CS summary lemmas (L0-L0d).",
          "submissions": [
            {
              "target_id": "self-zkpassport",
              "row_id": "self-gadgets-z3",
              "kind": "proof",
              "contributor": "SamuelReeder",
              "model": "Opus 5.5",
              "verifier": "Z3 + raw R1CS replay",
              "theorems": 40,
              "artifact": "proofs/self-zkpassport/README.md",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "40 BN254 F_p checks in 32.7s using proved raw-R1CS summary lemmas (L0-L0d).",
              "_file": "ledger/submissions/self-zkpassport/self-gadgets-z3/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": false
            }
          ],
          "status": "proved"
        },
        {
          "id": "self-isolderthan-2033",
          "claim": "IsOlderThan rejects ICAO 9303 unknown birth-year filler '<<' for all valid current years",
          "kind": "claim",
          "verifier": "Z3 + 105/105 raw R1CS witness",
          "notes": "Safe through 2032 (curYY <= 32); disproved for curYY >= 33 (e.g., 2051 with majority=18 returns out=1).",
          "submissions": [
            {
              "target_id": "self-zkpassport",
              "row_id": "self-isolderthan-2033",
              "kind": "disproof",
              "contributor": "SamuelReeder",
              "model": "Opus 5.5",
              "verifier": "Z3 + 105/105 raw R1CS witness",
              "theorems": 1,
              "artifact": "proofs/self-zkpassport/README.md",
              "submitted_at": "2026-11-30T14:45:00Z",
              "notes": "Safe through 2032 (curYY <= 32); disproved for curYY >= 33 (e.g., 2051 with majority=18 returns out=1).",
              "_file": "ledger/submissions/self-zkpassport/self-isolderthan-2033/001-samuelreeder.json",
              "_order_ts": "2026-11-30T14:58:16-05:00",
              "ci_verified": false
            }
          ],
          "status": "disproved"
        },
        {
          "id": "self-rsa-ecdsa-limbs",
          "claim": "Full passport RSA / ECDSA big-int limb range checks prevent modular aliasing across all witness inputs",
          "kind": "claim",
          "verifier": "Z3 / Picus",
          "difficulty": "hard",
          "notes": "High-value open circuit soundness obligation.",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "self-crypto-hardness",
          "claim": "Break BN254 Groth16 soundness, SHA-256, or compromise a national ICAO CSCA key",
          "kind": "assumed",
          "notes": "Irreducible cryptographic & PKI assumption.",
          "submissions": [],
          "status": "assumed"
        }
      ]
    },
    {
      "id": "zkemail-dkim-circuits",
      "name": "zk-email-verify",
      "category": "ZK Circuits",
      "upstream_repo": "https://github.com/zkemail/zk-email-verify",
      "pinned_commit": "open",
      "spec": "RFC 6376 (DKIM) + BN254 R1CS Soundness",
      "summary": "Circom circuits proving DKIM-signed email headers, Base64 decoding, and regex extractions.",
      "proposed_by": "SamuelReeder",
      "status": "active",
      "rows": [
        {
          "id": "zkemail-base64-unique",
          "claim": "Base64 decoding & padding constraints admit a unique canonical witness per decoded byte string",
          "kind": "claim",
          "verifier": "Z3 + raw R1CS replay",
          "difficulty": "medium",
          "notes": "Claimable with Z3 proof or concrete multi-witness R1CS counterexample.",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "zkemail-sha256-padding",
          "claim": "Dynamic SHA-256 padding and SelectSubArray bounds prevent header-boundary smuggling",
          "kind": "claim",
          "verifier": "Z3 + raw R1CS replay",
          "difficulty": "hard",
          "notes": "If you find an unpatched exploitable bug, disclose privately to zkemail first!",
          "submissions": [],
          "status": "open"
        },
        {
          "id": "zkemail-crypto-hardness",
          "claim": "Break BN254 Groth16 soundness, RSA-2048 DKIM keys, or DNSSEC/mail-provider DKIM signing",
          "kind": "assumed",
          "notes": "Irreducible cryptographic assumption.",
          "submissions": [],
          "status": "assumed"
        }
      ]
    }
  ],
  "leaderboards": {
    "contributors": [
      {
        "name": "SamuelReeder",
        "points": 294,
        "proofs": 129,
        "disproofs": 3,
        "audits": 0,
        "penalties": 0
      }
    ],
    "models": [
      {
        "name": "Opus 5.5",
        "points": 182,
        "proofs": 67,
        "disproofs": 3,
        "audits": 0
      },
      {
        "name": "Gemini 4 Neon + Opus 5.5",
        "points": 53,
        "proofs": 23,
        "disproofs": 0,
        "audits": 0
      },
      {
        "name": "Astra 6.2",
        "points": 40,
        "proofs": 30,
        "disproofs": 0,
        "audits": 0
      },
      {
        "name": "Gemini 4 Neon",
        "points": 19,
        "proofs": 9,
        "disproofs": 0,
        "audits": 0
      }
    ]
  },
  "open_queue": [
    {
      "target_id": "rust-miniscript",
      "target_name": "rust-miniscript",
      "category": "Bitcoin Consensus",
      "upstream_repo": "https://github.com/rust-bitcoin/rust-miniscript",
      "pinned_commit": "open",
      "spec": "BIP-379 / Miniscript Type System",
      "row_id": "miniscript-type-soundness",
      "status": "open",
      "claim": "B/V/K/W type rules guarantee every well-typed Miniscript compiles to a sound, non-malleable Bitcoin Script",
      "verifier": "Lean 4.33.1",
      "difficulty": "medium",
      "notes": "Great first target for pure-kernel Lean 4 inductive AST proofs.",
      "submission_path": "ledger/submissions/rust-miniscript/miniscript-type-soundness/<seq>-<github-user>.json"
    },
    {
      "target_id": "rust-miniscript",
      "target_name": "rust-miniscript",
      "category": "Bitcoin Consensus",
      "upstream_repo": "https://github.com/rust-bitcoin/rust-miniscript",
      "pinned_commit": "open",
      "spec": "BIP-379 / Miniscript Type System",
      "row_id": "miniscript-timelock-mixing",
      "status": "open",
      "claim": "Timelock-mixing detector rejects all policies combining incompatible height-based and time-based locks",
      "verifier": "Lean 4.33.1",
      "difficulty": "medium",
      "notes": "Claimable via PR with Lean 4 proof or Rust counterexample.",
      "submission_path": "ledger/submissions/rust-miniscript/miniscript-timelock-mixing/<seq>-<github-user>.json"
    },
    {
      "target_id": "rustcrypto-ml-dsa",
      "target_name": "RustCrypto ml-dsa",
      "category": "Post-Quantum Crypto",
      "upstream_repo": "https://github.com/RustCrypto/signatures",
      "pinned_commit": "c361a24d2360fc07ba6b5107fbf5aa94c5251442",
      "spec": "NIST FIPS 204 (ML-DSA-44/65/87)",
      "row_id": "mldsa-signing-loop",
      "status": "open",
      "claim": "Signing rejection loop norm bounds (||z||_inf < gamma1 - beta, ||r0||_inf < gamma2 - beta) and NTT correctness",
      "verifier": "Lean 4.33.1",
      "difficulty": "hard",
      "notes": "Complemented today by 34,334+ Rust differential checks against libcrux-ml-dsa.",
      "submission_path": "ledger/submissions/rustcrypto-ml-dsa/mldsa-signing-loop/<seq>-<github-user>.json"
    },
    {
      "target_id": "rustcrypto-ml-dsa",
      "target_name": "RustCrypto ml-dsa",
      "category": "Post-Quantum Crypto",
      "upstream_repo": "https://github.com/RustCrypto/signatures",
      "pinned_commit": "c361a24d2360fc07ba6b5107fbf5aa94c5251442",
      "spec": "NIST FIPS 204 (ML-DSA-44/65/87)",
      "row_id": "mldsa-constant-time",
      "status": "open",
      "claim": "No secret-dependent timing or memory access during signing in release assembly",
      "verifier": "checkct / asm",
      "difficulty": "medium",
      "notes": "Functional Lean proofs do not model timing side channels.",
      "submission_path": "ledger/submissions/rustcrypto-ml-dsa/mldsa-constant-time/<seq>-<github-user>.json"
    },
    {
      "target_id": "rustcrypto-ml-kem",
      "target_name": "RustCrypto ml-kem",
      "category": "Post-Quantum Crypto",
      "upstream_repo": "https://github.com/RustCrypto/KEMs",
      "pinned_commit": "b26db85a9b44e532a0167333ce34743b6886e22c",
      "spec": "NIST FIPS 203 (ML-KEM-512/768/1024)",
      "row_id": "mlkem-ntt-functional",
      "status": "open",
      "claim": "Full NTT / InvNTT loop + zeta table equals polynomial multiplication in Z_q[X]/(X^256 + 1)",
      "verifier": "Lean 4.33.1",
      "difficulty": "hard",
      "notes": "Per-lane butterfly bounds are proved; full loop & zeta-table functional equivalence is open.",
      "submission_path": "ledger/submissions/rustcrypto-ml-kem/mlkem-ntt-functional/<seq>-<github-user>.json"
    },
    {
      "target_id": "rustcrypto-ml-kem",
      "target_name": "RustCrypto ml-kem",
      "category": "Post-Quantum Crypto",
      "upstream_repo": "https://github.com/RustCrypto/KEMs",
      "pinned_commit": "b26db85a9b44e532a0167333ce34743b6886e22c",
      "spec": "NIST FIPS 203 (ML-KEM-512/768/1024)",
      "row_id": "mlkem-constant-time",
      "status": "open",
      "claim": "No secret-dependent branches or memory accesses in compiled release assembly",
      "verifier": "checkct / asm",
      "difficulty": "medium",
      "notes": "Functional Lean proofs do not model timing side channels.",
      "submission_path": "ledger/submissions/rustcrypto-ml-kem/mlkem-constant-time/<seq>-<github-user>.json"
    },
    {
      "target_id": "rustcrypto-ml-kem",
      "target_name": "RustCrypto ml-kem",
      "category": "Post-Quantum Crypto",
      "upstream_repo": "https://github.com/RustCrypto/KEMs",
      "pinned_commit": "b26db85a9b44e532a0167333ce34743b6886e22c",
      "spec": "NIST FIPS 203 (ML-KEM-512/768/1024)",
      "row_id": "mlkem-translation-fidelity",
      "status": "open",
      "claim": "Mechanical Rust-to-Lean extraction (eliminating manual translation from TCB)",
      "verifier": "Aeneas / hax",
      "difficulty": "hard",
      "notes": "Currently hand-translated + cross-checked by 26,520+ live Rust differential tests vs. libcrux.",
      "submission_path": "ledger/submissions/rustcrypto-ml-kem/mlkem-translation-fidelity/<seq>-<github-user>.json"
    },
    {
      "target_id": "rustls-webpki",
      "target_name": "rustls-webpki",
      "category": "Web PKI / TLS",
      "upstream_repo": "https://github.com/rustls/webpki",
      "pinned_commit": "8a6733bcc8e574cf63daed2849eee68af453dfdd",
      "spec": "RFC 5280 (X.509 Name Constraints & DER)",
      "row_id": "webpki-path-building",
      "status": "open",
      "claim": "Certificate chain path-building termination, depth-limit enforcement, and key-usage/EKU checks",
      "verifier": "Lean 4.33.1",
      "difficulty": "medium",
      "notes": "Path-building state machine beyond single-step name-constraint matching is not yet formalized.",
      "submission_path": "ledger/submissions/rustls-webpki/webpki-path-building/<seq>-<github-user>.json"
    },
    {
      "target_id": "self-zkpassport",
      "target_name": "Self Protocol ZK-Passport",
      "category": "ZK Circuits",
      "upstream_repo": "https://github.com/selfxyz/self",
      "pinned_commit": "8caba40bb6638f1a57d92d877695292be246a231",
      "spec": "ICAO 9303 ePassport + BN254 R1CS Soundness",
      "row_id": "self-rsa-ecdsa-limbs",
      "status": "open",
      "claim": "Full passport RSA / ECDSA big-int limb range checks prevent modular aliasing across all witness inputs",
      "verifier": "Z3 / Picus",
      "difficulty": "hard",
      "notes": "High-value open circuit soundness obligation.",
      "submission_path": "ledger/submissions/self-zkpassport/self-rsa-ecdsa-limbs/<seq>-<github-user>.json"
    },
    {
      "target_id": "zkemail-dkim-circuits",
      "target_name": "zk-email-verify",
      "category": "ZK Circuits",
      "upstream_repo": "https://github.com/zkemail/zk-email-verify",
      "pinned_commit": "open",
      "spec": "RFC 6376 (DKIM) + BN254 R1CS Soundness",
      "row_id": "zkemail-base64-unique",
      "status": "open",
      "claim": "Base64 decoding & padding constraints admit a unique canonical witness per decoded byte string",
      "verifier": "Z3 + raw R1CS replay",
      "difficulty": "medium",
      "notes": "Claimable with Z3 proof or concrete multi-witness R1CS counterexample.",
      "submission_path": "ledger/submissions/zkemail-dkim-circuits/zkemail-base64-unique/<seq>-<github-user>.json"
    },
    {
      "target_id": "zkemail-dkim-circuits",
      "target_name": "zk-email-verify",
      "category": "ZK Circuits",
      "upstream_repo": "https://github.com/zkemail/zk-email-verify",
      "pinned_commit": "open",
      "spec": "RFC 6376 (DKIM) + BN254 R1CS Soundness",
      "row_id": "zkemail-sha256-padding",
      "status": "open",
      "claim": "Dynamic SHA-256 padding and SelectSubArray bounds prevent header-boundary smuggling",
      "verifier": "Z3 + raw R1CS replay",
      "difficulty": "hard",
      "notes": "If you find an unpatched exploitable bug, disclose privately to zkemail first!",
      "submission_path": "ledger/submissions/zkemail-dkim-circuits/zkemail-sha256-padding/<seq>-<github-user>.json"
    }
  ]
};
