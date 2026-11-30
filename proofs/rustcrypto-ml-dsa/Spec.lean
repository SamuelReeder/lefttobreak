/-!
# FIPS 204 (ML-DSA) reference specification — pure mathematics, no implementation tricks

Transcribed from NIST FIPS 204 (August 2024):

* §2.3  `mod±`                           ↦ `Spec.modPM`
* Alg 35 `Power2Round`                   ↦ `Spec.power2round`
* Alg 36 `Decompose`                     ↦ `Spec.decompose`
* Alg 37 `HighBits` / Alg 38 `LowBits`   ↦ `Spec.highBits` / `Spec.lowBits`
* Alg 39 `MakeHint`                      ↦ `Spec.makeHint`
* Alg 40 `UseHint`                       ↦ `Spec.useHint`
* Alg 20 `HintBitPack` (closed form)     ↦ `Spec.hintBitPack`

All arithmetic is over unbounded `Int` (FIPS 204 works in `ℤ` / `ℤ_q`); `Int.emod` with a
positive modulus is the mathematical `mod` (result in `[0, m)`).
-/

namespace Spec

/-- FIPS 204 §4 Table 1: `q = 2^23 - 2^13 + 1`. -/
def q : Int := 8380417

/-- FIPS 204 §4 Table 1: `d = 13` dropped bits of `t`. -/
def d : Nat := 13

/-- FIPS 204 §2.3: for even (or odd) `α > 0`, `r mod± α` is the unique `r'` with
`-⌈α/2⌉ < r' ≤ ⌊α/2⌋` and `r' ≡ r (mod α)`. -/
def modPM (r α : Int) : Int :=
  let t := r % α
  if t ≤ α / 2 then t else t - α

/-- Canonical representative in `[0, q)` of an element of `ℤ_q`; this is how the Rust code stores
"signed" field values (`Elem(u32)` with `Elem(q - x)` standing for `-x`). -/
def toZq (z : Int) : Nat := (z % q).toNat

/-- FIPS 204 Algorithm 35 `Power2Round(r)`. -/
def power2round (r : Int) : Int × Int :=
  let rp := r % q
  let r0 := modPM rp (2 ^ d)
  ((rp - r0) / 2 ^ d, r0)

/-- FIPS 204 Algorithm 36 `Decompose(r)` for the parameter `γ₂`. -/
def decompose (γ2 r : Int) : Int × Int :=
  let rp := r % q
  let r0 := modPM rp (2 * γ2)
  if rp - r0 = q - 1 then (0, r0 - 1) else ((rp - r0) / (2 * γ2), r0)

/-- FIPS 204 Algorithm 37 `HighBits(r)`. -/
def highBits (γ2 r : Int) : Int := (decompose γ2 r).1

/-- FIPS 204 Algorithm 38 `LowBits(r)`. -/
def lowBits (γ2 r : Int) : Int := (decompose γ2 r).2

/-- FIPS 204 Algorithm 39 `MakeHint(z, r)`: `r1 ← HighBits(r); v1 ← HighBits(r + z);
return [[r1 ≠ v1]]` (the addition is in `ℤ_q`; `decompose` reduces mod `q` first). -/
def makeHint (γ2 z r : Int) : Bool := decide (highBits γ2 r ≠ highBits γ2 (r + z))

/-- FIPS 204 Algorithm 40 `UseHint(h, r)`. -/
def useHint (γ2 : Int) (h : Bool) (r : Int) : Int :=
  let m := (q - 1) / (2 * γ2)
  let r1 := (decompose γ2 r).1
  let r0 := (decompose γ2 r).2
  if h = true ∧ r0 > 0 then (r1 + 1) % m
  else if h = true ∧ r0 ≤ 0 then (r1 - 1) % m
  else r1

/-- FIPS 204 Table 1: `γ₂ = (q-1)/88` (ML-DSA-44). -/
def gamma2_44 : Int := (q - 1) / 88
/-- FIPS 204 Table 1: `γ₂ = (q-1)/32` (ML-DSA-65, ML-DSA-87). -/
def gamma2_65_87 : Int := (q - 1) / 32

/-- `‖z‖∞ ≤ b` for a single coefficient `z ∈ ℤ_q` given by its canonical representative:
FIPS 204 §2.3 `‖w‖∞ = |w mod± q|`. -/
def normLe (z : Nat) (b : Nat) : Prop := z ≤ b ∨ q - b ≤ z

/-! ## Hints and their byte encoding (FIPS 204 Alg 20 / 21) -/

/-- A hint vector `h ∈ R_2^k`: `h i j` is coefficient `j` of polynomial `i`
(meaningful for `i < k`, `j < 256`). -/
abbrev HintVec := Nat → Nat → Bool

/-- A byte string `y ∈ B^{ω+k}` (`y p` meaningful for `p < ω + k`). -/
abbrev Bytes := Nat → Nat

/-- A hint is well formed for `k` rows when all set coefficients lie in `[0,k) × [0,256)`. -/
def HintWF (k : Nat) (h : HintVec) : Prop := ∀ i j, h i j = true → i < k ∧ j < 256

/-- Indices of the non-zero coefficients of polynomial `i`, in increasing order. -/
def rowIdx (h : HintVec) (i : Nat) : List Nat := (List.range 256).filter (h i ·)

/-- Cumulative hint count after the first `n` polynomials. -/
def cut (h : HintVec) : Nat → Nat
  | 0 => 0
  | n + 1 => cut h n + (rowIdx h n).length

/-- Hamming weight of the first `k` polynomials of the hint. -/
def weight (k : Nat) (h : HintVec) : Nat := cut h k

/-- FIPS 204 Algorithm 20 `HintBitPack(h)` in closed form: the first `ω` bytes are the indices
of the non-zero coefficients (polynomial by polynomial, increasing within each polynomial) padded
with zeros, and byte `ω + i` is the cumulative count after polynomial `i`.
Requires `weight k h ≤ ω`. -/
def hintBitPack (ω k : Nat) (h : HintVec) : Bytes := fun p =>
  if p < ω then ((List.range k).flatMap (rowIdx h)).getD p 0
  else if p < ω + k then cut h (p - ω + 1)
  else 0

end Spec
