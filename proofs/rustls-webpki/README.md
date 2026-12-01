# RFC 5280 name constraints and DER lengths

Target `rustls-webpki` at `8a6733bcc8e574cf63daed2849eee68af453dfdd`. Lean 4.33.1 checks four models against the source locations below. The Rust-to-Lean translation is manual.

## Results

| Property | Machine-checked result |
|---|---|
| Excluded and permitted subtrees | For every name, both lists, and every comparison budget, an excluded match rules out every successful return. Success with any applicable permitted entry requires a permitted match. An earlier parse, budget, or permitted-subtree failure can determine which error the caller sees. |
| IPv4 and IPv6 | For every 4- or 16-byte address, base, and mask, the raw-slice matcher returns true exactly when the mask is contiguous and the two masked byte sequences are equal. The XOR identity also holds for every 8-, 32-, and 128-bit word. Base host bits have no effect. |
| DNS | For a longer name and a nonempty undotted constraint, a match requires a dot in the byte immediately before the suffix. For a leading-dot constraint the entire aligned suffix, including the dot, must compare equal after ASCII folding. The case-equivalence theorem characterizes all 256 byte values on both sides. |
| DER | Length decoding and minimal encoding are mutual inverses for `0 ≤ n < 2^32`, preserving arbitrary unread bytes. Framed TLVs also round-trip for low tags and `n < size_limit`. Every accepted frame reconstructs with the unique minimal length. |

**IP error ordering.** An invalid address length gives `BadDer`. With a valid address length, a constraint length outside 8 or 32 gives `InvalidNetworkMaskConstraint`. Opposite families give `Ok(false)` before any mask inspection. Within one family, a malformed mask byte gives an error if reached. An earlier masked-address mismatch gives `Ok(false)` for every possible remaining suffix. Consequently an invalid mask can never return `Ok(true)`, but the stronger unconditional mask-error claim is false. Section 4.2.1.10 specifies CIDR encoding without prescribing a Rust error code for malformed input. [RFC 5280 §4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.10)

**DNS roles.** Only an entire first label may be a wildcard, with at least two following labels. Against a specific child constraint, a wildcard can intersect an excluded subtree while failing the permitted-containment check. A trailing dot is malformed in either constraint-comparison operand. The empty constraint matches every valid presented DNS name. A leading-dot constraint requires a proper subdomain. The source documents these last two conventions at `src/subject_name/dns_name.rs:166–182,204–210`. RFC 5280 gives the ordinary whole-label suffix rule and leaves wildcard semantics unspecified. [RFC 5280 §§4.2.1.6, 4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.6)

**DER limits.** The decoder supports one short-form length octet and long forms `81` through `84`. It rejects indefinite length, longer forms, truncated input, and redundant length octets. Its default exclusive limit is `65535`, so the largest default payload is `65534` bytes. The largest payload under the library's `MAX_DER_SIZE` limit is `4294967294`. The length-field bijection includes the canonical header for `4294967295`. [ITU-T X.690 §10.1](https://www.itu.int/rec/T-REC-X.690/en)

## Conformance discrepancies and witnesses

- **Self-issued rollover intermediate.** Supply initial permitted DNS subtree `a`. The old CA signs a new CA certificate with identical issuer and subject DNs, a distinct key, and DNS SAN `b`. The new CA signs the final certificate with DNS SAN `a`. Section 4.2.1.10 exempts the non-final self-issued certificate. The pinned implementation applies the constraint to both path nodes and rejects. The same test with intermediate SAN `a` succeeds. These are the two cases in `tests/rollover.rs`. The public path builder reports `InvalidSignatureForPublicKey` because the shorter candidate path to the same-name anchor produces a higher-ranked error. See `src/subject_name/mod.rs:51–80`, `src/verify_cert.rs:121–136,365–383,1020–1035` and `src/error.rs:256–280`. [RFC 5280 §4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.10)
- **DNS syntax compatibility.** Presented dNSName `_` (one octet, `5f`) against permitted base `_` returns `Ok(true)`. A one-octet underscore falls outside the required preferred host-name syntax. The implementation deliberately admits it at `src/subject_name/dns_name.rs:392–394,454–460`. `DNS.examples` checks this minimal nonempty witness. This is a syntax difference at issuance/validation, independent of subtree precedence. [RFC 5280 §4.2.1.6](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.6) · [RFC 1034 §3.5](https://www.rfc-editor.org/rfc/rfc1034#section-3.5)
- **DER defaults.** In an extension's optional `critical BOOLEAN DEFAULT FALSE` slot, the three octets `01 01 00` decode to false. DER requires omission of a component equal to its default. This documented compatibility behavior is in `src/der.rs:436–453`, called at `src/x509.rs:20–25`. The encoded length itself is minimal. [RFC 5280 §4.1](https://www.rfc-editor.org/rfc/rfc5280#section-4.1) · [ITU-T X.690 §11.5](https://www.itu.int/rec/T-REC-X.690/en)
- **Legacy subject email.** Upstream records a separate coverage gap for subject-DN email constraints in `tests/tls_server_certs.rs:235–245`. It concerns which identities the caller enumerates. The dominance theorem begins with a presented name supplied to the inner routine. [RFC 5280 §4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.10)

## TCB and assumptions

All paths and inclusive line spans below refer to the pinned Rust revision. Lean identifiers are relative to `WebPKI`. The table covers every model definition, including representations and test input conversion.

| Lean definition or proof layer | Rust source | Correspondence or assumption |
|---|---|---|
| `Constraints.Name`, `Error`, `Event`, `event` | `src/subject_name/mod.rs:96–98,109–189,200–206,271–315` | Input consists of parsed GeneralNames or a subtree parse error. Unsupported tags retain their normalized tag. Directory and URI payloads are unused. A parse error carries an opaque code. Skip, error, and both comparison outcomes are distinct. |
| `Constraints.permitted`, `excluded`, `check` | `src/subject_name/mod.rs:85–110,191–217`, `src/verify_cert.rs:421–428` | Permitted pass first, two accumulating flags, first error wins, one budget debit per attempted subtree including different forms. Success carries the remaining budget, corresponding to Rust's mutated budget and `None`. The proof observes only rejection on errors. Absent fields become empty lists. The outer parser rejects present empty fields and an empty extension at `mod.rs:27–49`. |
| `IP.Byte`, `Octet`, `Result`, `octets`, `check` | `src/subject_name/ip_address.rs:81–121,146–154` | Network-order byte slices, family and length dispatch, equal-sized address and mask halves. Zipped triples represent the three advancing readers after length checks. |
| `IP.maskByteOK`, `canonical`, `scan` | `src/subject_name/ip_address.rs:114–154` | Counts leading ones as leading zeros of the complement and counts trailing zeros. Carries the seen-zero flag. `canonical` states validity over the full sequence. `scan` preserves the original early returns. The nine possible prefix bytes and the across-byte rule are proved exhaustively. |
| `DNS.Bytes`, `fold`, `digit`, `labelOK`, `valid` | `src/subject_name/dns_name.rs:229–238,332–345,394–517` | Splitting into labels summarizes the validation counters for the presented and constraint roles. Folding ASCII before validation preserves punctuation, digits, byte lengths, and the two accepted letter ranges. The reference-ID role has a separate absolute-name rule. |
| `DNS.Result`, `aligned`, `matchFolded`, `check` | `src/subject_name/dns_name.rs:224–249,275–298,308–368` | Input validation precedes alignment and wildcard handling. Dropping the first constraint label retains its separator. Equality of the remaining folded byte lists consumes both readers. Role Boolean is true for excluded. |
| `DNS.ascii` | `src/subject_name/dns_name.rs:525–530,885–895,963–976` | Test-only conversion from ASCII string literals to their octets. The theorems quantify over arbitrary byte lists. |
| `DER.Byte`, `width`, `digits`, `encode` | `src/der.rs:213–245,709–726` | Base-256 big-endian digits, discarding leading zero octets. The mathematical encoder's specified domain is the decoder's four-byte range. |
| `DER.readDigits`, `minimum`, `decode` | `src/der.rs:151–199,269–295` | Multiplying a high octet by its place value and adding disjoint lower octets represents the Rust shifts and ORs. Each length form has its own lower bound. Assumes a supported Rust target with at least 32-bit `usize`. |
| `DER.readTLV` | `src/der.rs:135–149,201–206,250–267` | Low five tag bits via modulo 32, caller limit, available payload, and unread tail. Reader failures collapse to `none`. Framing does not validate the ASN.1 value's type or contents. |
| Lean kernel and tactics | All rows | Pinned Lean 4.33.1 with bundled libraries, no external Lake packages. Bitwise distribution is proved bit by bit in pure Lean core (`BitVec.xor_eq_zero_iff`). All exported theorems have an axiom report in `Conformance.lean`. Their combined dependencies are `propext`, `Classical.choice`, and `Quot.sound`. |
| Source fidelity and runtime | `src/subject_name/mod.rs:18–83,226–264,284–315`, `src/der.rs:40–42` | The kernel checks the hand translation. Raw GeneralSubtree parsing, path enumeration, Rust compilation, reader implementation, allocation, and hardware are outside the proof. The Rust rollover test exercises the public path builder separately. |

## Path building (`Conformance/PathBuilding.lean`, row `webpki-path-building`)

This models `build_chain_inner`, `check_signed_chain`, `Budget`, `loop_while_non_fatal_error`, error ranking and `is_fatal`, and `check_issuer_independent_properties`. The source is `src/verify_cert.rs:94–620` and `src/error.rs:255–354`. Name matching, signature verification and the EKU validator are parameters, so the theorems hold for every certificate pool. `rustConfiguration` instantiates them for the configuration Rust uses: byte-equality name matching and an arbitrary distrusted-SPKI list (Rust ships 8 entries).

| Theorem | Machine-checked result |
|---|---|
| `buildBounds`, `resourceBounds`, `exhaustedStops` | Termination with an exact accounting. Recursive entries, plus failed pushes at full depth, plus remaining call credit equal the initial `build_chain_calls` allowance; the first entry is free. Signature and examination counters never exceed their allowances (defaults 100 / 200 000 / 500 000). Exhaustion is fatal and stops the search immediately. |
| `returnedPath`, `returnedRoute`, `runOffers` | Every returned chain has at most `MAX_SUB_CA_COUNT = 6` intermediates and respects every issuer's `pathLenConstraint`. No two certificates share a `(subject, SPKI)`. Each issuer's name equals the subject of the certificate above it. It ends at a trust anchor, and no certificate or anchor in it has a distrusted SPKI. Each intermediate passed the issuer checks (cA, `keyCertSign` if KU is present, EKU) and the end entity passed the end-entity checks. Every signature edge verified. |
| `properties_iff` | The local check succeeds exactly when the validity period, role, path length, KU and EKU conditions hold. |
| `complete`, `completeOrFatal`, `planNoHalt`, `purposeRecoverable` | If a valid route exists and the budget covers the ordered search, the builder succeeds, possibly with a different valid path, for both built-in EKU policies. |
| `recoverableErrorsInvariant` | Replacing recoverable diagnostics does not change the success path or fatal error, the charge trace, or the remaining budget. |
| `fatalValidatorCounterexample`, `pathOnlyBudgetInsufficient`, `anchorCanShareIdentity` | Witnesses for the limits. A custom EKU validator returning a fatal error can hide a later valid route. A budget sized only for the witness path is not enough, because a failed earlier anchor uses up a signature check. A separately stored anchor may share the leaf's identity. |

**Abstractions.** DER parsing, cryptography, revocation, name constraints (covered above) and the optional `verify_path` callback are outside this model. Malformed or non-matching intermediates give `UnknownIssuer` here, where Rust returns a ranked parse error, and all signature failures collapse to rank 260. `recoverableErrorsInvariant` shows that only the final recoverable diagnostic can differ; success and fatal outcomes cannot. An independent read-only audit (Claude Opus 5.5) checked search order, loop identity, depth, budget order, error ranks and the issuer checks line by line against the pinned source and found no behavioural mismatch.

## Reproduction

From the repository root, build the default target. The build treats warnings as errors and prints axiom dependencies for every exported theorem.

```sh
cd proofs/rustls-webpki
lake build
```

Run the upstream library tests and the rollover characterization against an archive of the pinned source. Keep the archive, Cargo cache, and Rust build outputs local to the proof directory.

```sh
source_repo=https://github.com/rustls/webpki
mkdir -p .lake/rust-src .lake/tmp
git -C "$source_repo" archive 8a6733bcc8e574cf63daed2849eee68af453dfdd | tar -x -C .lake/rust-src
cp tests/rollover.rs .lake/rust-src/tests/rollover.rs
export TMPDIR="$PWD/.lake/tmp" CARGO_HOME="$PWD/.lake/cargo-home" CARGO_TARGET_DIR="$PWD/.lake/cargo-target"
cargo test --manifest-path .lake/rust-src/Cargo.toml --locked --lib --test rollover
```

Verified output ends with `Build completed successfully (7 jobs).` Rust reports 181 upstream unit tests and one rollover test passed, zero failed. A passing rollover test confirms the observed rejection.
