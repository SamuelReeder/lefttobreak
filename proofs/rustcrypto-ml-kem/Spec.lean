/-!
# FIPS 203 mathematical specification (no implementation tricks)

Everything here is stated over unbounded `Nat` / `Int`, directly from NIST FIPS 203.
-/

namespace Spec

/-- The ML-KEM modulus `q` (FIPS 203 §2.4). -/
def q : Nat := 3329

/-- FIPS 203 §2.3: `⌈x⌋ = ⌊x + 1/2⌋` (round half up), for the rational `x = n / d`.
`⌊n/d + 1/2⌋ = ⌊(2n + d) / (2d)⌋`. -/
def roundDiv (n d : Nat) : Nat := (2 * n + d) / (2 * d)

/-- Characterisation of `roundDiv` as the unique integer `r` with `r - 1/2 ≤ n/d < r + 1/2`. -/
theorem roundDiv_spec (n d : Nat) (hd : 0 < d) :
    2 * d * roundDiv n d ≤ 2 * n + d ∧ 2 * n + d < 2 * d * (roundDiv n d + 1) := by
  unfold roundDiv
  have h2d : 0 < 2 * d := by omega
  refine ⟨Nat.mul_div_le _ _, ?_⟩
  have := Nat.lt_mul_div_succ (2 * n + d) h2d
  simpa [Nat.mul_comm] using this

/-- FIPS 203 Eq. (4.7): `Compress_d(x) = ⌈(2^d / q) · x⌋ mod 2^d`. -/
def compress (d x : Nat) : Nat := roundDiv (2 ^ d * x) q % 2 ^ d

/-- FIPS 203 Eq. (4.8): `Decompress_d(y) = ⌈(q / 2^d) · y⌋`. -/
def decompress (d y : Nat) : Nat := roundDiv (q * y) (2 ^ d)

/-- Little-endian value of a 3-byte string, i.e. the integer whose bit string is
`BytesToBits(B)` (FIPS 203 Alg. 4): bit `8i+j` of the result is bit `j` of `B[i]`. -/
def leValue3 (b0 b1 b2 : Nat) : Nat := b0 + 256 * b1 + 65536 * b2

/-- Raw 12-bit fields of a 3-byte group: `Σ_{j<12} b[12i+j] 2^j` for `i = 0, 1`
(FIPS 203 Alg. 6 `ByteDecode_12`, before the final `mod m`). -/
def raw12 (b0 b1 b2 : Nat) : Nat × Nat :=
  (leValue3 b0 b1 b2 % 4096, leValue3 b0 b1 b2 / 4096 % 4096)

/-- FIPS 203 Alg. 6 `ByteDecode_12` on one 3-byte group: `F[i] = (Σ ...) mod q`
(for `d = 12`, `m = q`). -/
def byteDecode12 (b0 b1 b2 : Nat) : Nat × Nat :=
  ((raw12 b0 b1 b2).1 % q, (raw12 b0 b1 b2).2 % q)

/-- FIPS 203 Alg. 5 `ByteEncode_12` on one pair of coefficients in `[0, q)`:
the 24-bit little-endian concatenation of the two 12-bit fields, split into bytes. -/
def byteEncode12 (a b : Nat) : Nat × Nat × Nat :=
  let n := a + 4096 * b
  (n % 256, n / 256 % 256, n / 65536 % 256)

/-- FIPS 203 §7.2 "Modulus check" on one group:
`ByteEncode_12(ByteDecode_12(B)) = B`. -/
def modulusCheck (b0 b1 b2 : Nat) : Bool :=
  let (a, b) := byteDecode12 b0 b1 b2
  byteEncode12 a b == (b0, b1, b2)

end Spec
