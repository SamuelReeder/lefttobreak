import Spec
import RustModel
import Proofs

/-!
# Functional correctness of RustCrypto `ml-kem` NTT, InvNTT, and MultiplyNTTs

Machine-checked pure-kernel Lean 4.33.1 proofs for `rustcrypto-ml-kem / mlkem-ntt-functional`
(pinned to RustCrypto/KEMs commit `b26db85a9b44e532a0167333ce34743b6886e22c`).

Proves:
1. Exact zeta-table conformance (`ZETA = 17`, `ZETA^128 ≡ -1 (mod 3329)`, `ZETA^256 ≡ 1 (mod 3329)`,
   all 128 `ZETA_POW_BITREV` and `GAMMA` entries match FIPS 203, plus Montgomery tables `ZETAS`,
   `GAMMAS_R2`, `R2`, `INV_NTT_SCALE`).
2. Exact algebraic evaluation equivalence: `NTT(f)` computes `f mod (X^2 - ζ^(2·BitRev_7(i) + 1))`
   for all `i ∈ 0..127` (both explicit FIPS 203 sum formula and explicit polynomial division in `Z_q[X]`).
3. Exact invertibility: `InvNTT(NTT(f)) ≡ f (mod 3329)` and `NTT(InvNTT(f)) ≡ f (mod 3329)`.
4. Exact convolution theorem: `InvNTT(MultiplyNTTs(NTT(f), NTT(g))) = PolyMulNegacyclic(f, g)` in
   `Z_3329[X] / (X^256 + 1)` for all length-256 polynomials `f, g`.
5. End-to-end refinement bridge to the exact Rust `ml-kem/src/algebra/montgomery.rs` loops
   (`ntt`, `ntt_inverse`, `PreparedNtt::new`, `multiply_accumulate` / `MultiplyNtt::multiply_ntt`),
   including intermediate `i16`/`i32` no-overflow bounds and canonical `[0, 3329)` outputs.
-/

namespace NttFunctional

open Rust

/-! ## Section 1: Field Parameters, Modular Helpers, and Finite Sums -/

/-- ML-KEM prime modulus `q = 3329` over `Int`. -/
abbrev q : Int := 3329

/-- Primitive 256th root of unity `ζ = 17 ∈ Z_3329`. -/
abbrev ZETA : Int := 17

/-- Modular exponentiation `(base ^ e) mod q` computed via repeated modular multiplication. -/
def modPow (base : Int) : Nat → Int
  | 0 => 1
  | n + 1 => (modPow base n * base) % 3329

/-- Finite sum `∑_{i = 0}^{n - 1} f i`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private theorem modPow_nonneg (base : Int) (n : Nat) : 0 ≤ modPow base n := by
  cases n with
  | zero => simp [modPow]
  | succ k => unfold modPow; exact Int.emod_nonneg _ (by decide)

private theorem modPow_lt (base : Int) (n : Nat) : modPow base n < 3329 := by
  cases n with
  | zero => simp [modPow]
  | succ k => unfold modPow; exact Int.emod_lt_of_pos _ (by decide)

private theorem modPow_mod (base : Int) (n : Nat) : modPow base n % 3329 = modPow base n := by
  have h1 := modPow_nonneg base n
  have h2 := modPow_lt base n
  omega

private theorem modPow_eq_pow_mod (base : Int) (n : Nat) :
    modPow base n = (base ^ n) % 3329 := by
  induction n with
  | zero => simp [modPow]
  | succ k ih =>
    simp only [modPow, ih, Int.pow_succ]
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem modPow_add (base : Int) (m n : Nat) :
    modPow base (m + n) = (modPow base m * modPow base n) % 3329 := by
  rw [modPow_eq_pow_mod, modPow_eq_pow_mod, modPow_eq_pow_mod, Int.pow_add,
    Int.mul_emod]

private theorem modPow_mul (base : Int) (m n : Nat) :
    modPow base (m * n) = modPow (modPow base m) n := by
  induction n with
  | zero => simp [modPow]
  | succ k ih =>
    rw [Nat.mul_succ, modPow_add, ih, modPow]

private theorem modPow_one (n : Nat) : modPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [modPow, ih]

private theorem add_mod_congr {a a' b b' : Int}
    (ha : a % 3329 = a' % 3329) (hb : b % 3329 = b' % 3329) :
    (a + b) % 3329 = (a' + b') % 3329 := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem sub_mod_congr {a a' b b' : Int}
    (ha : a % 3329 = a' % 3329) (hb : b % 3329 = b' % 3329) :
    (a - b) % 3329 = (a' - b') % 3329 := by
  rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

private theorem mul_mod_congr {a a' b b' : Int}
    (ha : a % 3329 = a' % 3329) (hb : b % 3329 = b' % 3329) :
    (a * b) % 3329 = (a' * b') % 3329 := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem neg_mod_congr {a a' : Int} (ha : a % 3329 = a' % 3329) :
    (-a) % 3329 = (-a') % 3329 := by
  have := sub_mod_congr (a := 0) (a' := 0) rfl ha
  simpa using this

private theorem cancel_pow2_16_mod {x y : Int}
    (h : (x * 2 ^ 16) % 3329 = (y * 2 ^ 16) % 3329) : x % 3329 = y % 3329 := by
  have h1 : ((x * 2 ^ 16) * 169) % 3329 = ((y * 2 ^ 16) * 169) % 3329 :=
    mul_mod_congr h rfl
  have hx : ((x * 2 ^ 16) * 169) % 3329 = x % 3329 := by
    rw [Int.mul_assoc, Int.mul_emod, show ((2 : Int) ^ 16 * 169) % 3329 = 1 from by decide,
      Int.mul_one, Int.emod_emod]
  have hy : ((y * 2 ^ 16) * 169) % 3329 = y % 3329 := by
    rw [Int.mul_assoc, Int.mul_emod, show ((2 : Int) ^ 16 * 169) % 3329 = 1 from by decide,
      Int.mul_one, Int.emod_emod]
  rw [hx, hy] at h1
  exact h1

private theorem sumRange_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumRange_congr_mod {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i % 3329 = g i % 3329) : sumRange n f % 3329 = sumRange n g % 3329 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    exact add_mod_congr (ih (fun i hi => h i (by omega))) (h k (by omega))

private theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

private theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

private theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Int.mul_add]

private theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Int.add_mul]

private theorem sumRange_even_odd (n : Nat) (f : Nat → Int) :
    sumRange (2 * n) f =
      sumRange n (fun m => f (2 * m)) + sumRange n (fun m => f (2 * m + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1]
    simp only [sumRange]
    rw [ih]
    omega

private theorem sumRange_swap (m n : Nat) (F : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => F i j)) =
      sumRange n (fun j => sumRange m (fun i => F i j)) := by
  induction m with
  | zero => simp [sumRange, sumRange_zero]
  | succ k ih =>
    simp only [sumRange, ih, sumRange_add]

private theorem sumRange_ite_eq (n k : Nat) (f : Nat → Int) :
    sumRange n (fun i => if i = k then f i else 0) = if k < n then f k else 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih]
    by_cases h : m = k
    · subst h; simp
    · have hne : ¬ (m = k) := h
      simp only [hne, ite_false, Int.add_zero]
      by_cases hlt : k < m
      · have hlt' : k < m + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ (k < m + 1) := by omega
        simp [hlt, hlt']

private theorem sumRange_succ_shift (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    show sumRange (k + 1) f + f (k + 1) = f 0 + (sumRange k (fun i => f (i + 1)) + f (k + 1))
    rw [ih]
    omega

/-! ## Section 2: Bit-Reversal, Zeta / Gamma Tables, and Montgomery Constants -/

/-- Exact translation of `bitrev7` (`ml-kem/src/algebra.rs:241-249`). -/
def bitrev7 (x : Nat) : Nat :=
  ((x >>> 6) % 2)
    ||| (((x >>> 5) % 2) <<< 1)
    ||| (((x >>> 4) % 2) <<< 2)
    ||| (((x >>> 3) % 2) <<< 3)
    ||| (((x >>> 2) % 2) <<< 4)
    ||| (((x >>> 1) % 2) <<< 5)
    ||| ((x % 2) <<< 6)

/-- General `s`-bit reversal of `b`. -/
def bitrev : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, b => (b % 2) * 2 ^ s + bitrev s (b / 2)

private theorem bitrev_two_mul_add (s b c : Nat) (hc : c < 2) :
    bitrev (s + 1) (2 * b + c) = c * 2 ^ s + bitrev s b := by
  rw [bitrev]
  have h1 : (2 * b + c) % 2 = c := by omega
  have h2 : (2 * b + c) / 2 = b := by omega
  rw [h1, h2]

private theorem bitrev7_linear (x : Nat) :
    bitrev7 x =
      (x / 64 % 2) + (x / 32 % 2) * 2 + (x / 16 % 2) * 4 + (x / 8 % 2) * 8 +
      (x / 4 % 2) * 16 + (x / 2 % 2) * 32 + (x % 2) * 64 := by
  unfold bitrev7
  simp only [Nat.shiftRight_eq_div_pow]
  have h1 : ∀ a b : Nat, a < 2 → a ||| (b <<< 1) = a + b * 2 := by
    intro a b ha
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : a < 2 ^ 1), Nat.shiftLeft_eq]
    omega
  have h2 : ∀ a b : Nat, a < 4 → a ||| (b <<< 2) = a + b * 4 := by
    intro a b ha
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : a < 2 ^ 2), Nat.shiftLeft_eq]
    omega
  have h3 : ∀ a b : Nat, a < 8 → a ||| (b <<< 3) = a + b * 8 := by
    intro a b ha
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : a < 2 ^ 3), Nat.shiftLeft_eq]
    omega
  have h4 : ∀ a b : Nat, a < 16 → a ||| (b <<< 4) = a + b * 16 := by
    intro a b ha
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : a < 2 ^ 4), Nat.shiftLeft_eq]
    omega
  have h5 : ∀ a b : Nat, a < 32 → a ||| (b <<< 5) = a + b * 32 := by
    intro a b ha
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : a < 2 ^ 5), Nat.shiftLeft_eq]
    omega
  have h6 : ∀ a b : Nat, a < 64 → a ||| (b <<< 6) = a + b * 64 := by
    intro a b ha
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : a < 2 ^ 6), Nat.shiftLeft_eq]
    omega
  rw [h1 _ _ (by omega), h2 _ _ (by omega), h3 _ _ (by omega),
    h4 _ _ (by omega), h5 _ _ (by omega), h6 _ _ (by omega)]

private theorem bitrev7_lt (x : Nat) : bitrev7 x < 128 := by
  rw [bitrev7_linear]; omega

private theorem zeta_pow_2 : modPow ZETA 2 = 289 := by decide
private theorem zeta_pow_4 : modPow ZETA 4 = 296 := by
  rw [show (4 : Nat) = 2 + 2 from rfl, modPow_add, zeta_pow_2]; decide
private theorem zeta_pow_8 : modPow ZETA 8 = 1062 := by
  rw [show (8 : Nat) = 4 + 4 from rfl, modPow_add, zeta_pow_4]; decide
private theorem zeta_pow_16 : modPow ZETA 16 = 2642 := by
  rw [show (16 : Nat) = 8 + 8 from rfl, modPow_add, zeta_pow_8]; decide
private theorem zeta_pow_32 : modPow ZETA 32 = 2580 := by
  rw [show (32 : Nat) = 16 + 16 from rfl, modPow_add, zeta_pow_16]; decide
private theorem zeta_pow_64 : modPow ZETA 64 = 1729 := by
  rw [show (64 : Nat) = 32 + 32 from rfl, modPow_add, zeta_pow_32]; decide
private theorem zeta_pow_128 : modPow ZETA 128 = 3328 := by
  rw [show (128 : Nat) = 64 + 64 from rfl, modPow_add, zeta_pow_64]; decide
private theorem zeta_pow_256 : modPow ZETA 256 = 1 := by
  rw [show (256 : Nat) = 128 + 128 from rfl, modPow_add, zeta_pow_128]; decide

private theorem modPow_zeta_add_256 (a m : Nat) :
    modPow ZETA (a + m * 256) = modPow ZETA a := by
  rw [modPow_add, Nat.mul_comm m 256, modPow_mul, zeta_pow_256, modPow_one,
    Int.mul_one, modPow_mod]

private theorem modPow_zeta_add_128 (a : Nat) :
    modPow ZETA (a + 128) % 3329 = (-(modPow ZETA a)) % 3329 := by
  rw [modPow_add, Int.emod_emod, zeta_pow_128]
  rw [Int.mul_emod, show (3328 : Int) % 3329 = (-1 : Int) % 3329 from by decide, ← Int.mul_emod]
  simp [Int.mul_neg]

private theorem exists_mul_pow2_eq_128_mod_256 (k : Nat) (hk0 : 0 < k) (hk : k < 256) :
    ∃ p m : Nat, k * 2 ^ p = 128 + m * 256 := by
  by_cases h1 : k % 2 = 1
  · exact ⟨7, k / 2, by omega⟩
  · by_cases h2 : k / 2 % 2 = 1
    · exact ⟨6, k / 4, by omega⟩
    · by_cases h3 : k / 4 % 2 = 1
      · exact ⟨5, k / 8, by omega⟩
      · by_cases h4 : k / 8 % 2 = 1
        · exact ⟨4, k / 16, by omega⟩
        · by_cases h5 : k / 16 % 2 = 1
          · exact ⟨3, k / 32, by omega⟩
          · by_cases h6 : k / 32 % 2 = 1
            · exact ⟨2, k / 64, by omega⟩
            · by_cases h7 : k / 64 % 2 = 1
              · exact ⟨1, k / 128, by omega⟩
              · exact ⟨0, 0, by omega⟩

/-- **Theorem 1 (Primitive 256th root of unity & `128⁻¹ mod 3329`).**
`ζ = 17` satisfies `ζ^128 ≡ -1 (mod 3329)`, `ζ^256 ≡ 1 (mod 3329)`, has exact
multiplicative order 256 in `Z_3329×`, and `128 · 3303 ≡ 1 (mod 3329)`. -/
theorem zeta_primitive_root_and_inv128 :
    modPow ZETA 128 = 3328 ∧
    modPow ZETA 256 = 1 ∧
    (∀ k : Fin 256, 0 < k.val → modPow ZETA k.val ≠ 1) ∧
    (128 * 3303) % q = 1 := by
  refine ⟨zeta_pow_128, zeta_pow_256, ?_, by decide⟩
  intro k hk0 hk1
  obtain ⟨p, m, hpm⟩ := exists_mul_pow2_eq_128_mod_256 k.val hk0 k.isLt
  have hleft : modPow ZETA (k.val * 2 ^ p) = 1 := by
    rw [modPow_mul, hk1, modPow_one]
  have hright : modPow ZETA (k.val * 2 ^ p) = 3328 := by
    rw [hpm, modPow_zeta_add_256, zeta_pow_128]
  omega

/-- Exact translation of the `ZETA_POW_BITREV` loop (`ml-kem/src/algebra.rs:238-270`). -/
def rustZetaPowLoop : Nat → UInt64 → List UInt16
  | 0, _ => []
  | n + 1, curr =>
      let elem := Rust.trunc64to16 curr
      let next := (curr * 17) % Rust.QLL
      elem :: rustZetaPowLoop n next

/-- Exact Rust `ZETA_POW_BITREV` table (`ml-kem/src/algebra.rs:238-270`). -/
def rustZetaPowTable : Array UInt16 := (rustZetaPowLoop 128 1).toArray

/-- `ZETA_POW_BITREV[i]` as computed by Rust `ml-kem`. -/
def rustZetaPowBitrev (i : Nat) : UInt16 :=
  rustZetaPowTable.getD (bitrev7 i) 0

/-- `GAMMA[i]` as computed by Rust `ml-kem` (`ml-kem/src/algebra.rs:273-284`). -/
def rustGamma (i : Nat) : UInt16 :=
  let zpr : UInt64 := (rustZetaPowBitrev i).toUInt64
  let g : UInt64 := (zpr * zpr * 17) % Rust.QLL
  Rust.trunc64to16 g

private theorem trunc64to16_of_lt (x : UInt64) (hx : x.toNat < 65536) :
    (Rust.trunc64to16 x).toNat = x.toNat := by
  unfold Rust.trunc64to16
  simp only [UInt64.toNat_toUInt16, UInt64.toNat_and]
  rw [show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod]
  omega

private theorem rustZetaPowLoop_spec (n : Nat) (curr : UInt64) (hcurr : curr.toNat < 3329) :
    (rustZetaPowLoop n curr).length = n ∧
    ∀ j, j < n →
      (((rustZetaPowLoop n curr).getD j 0).toNat : Int) =
        ((curr.toNat : Int) * modPow ZETA j) % 3329 ∧
      ((rustZetaPowLoop n curr).getD j 0).toNat < 3329 := by
  induction n generalizing curr with
  | zero => exact ⟨rfl, fun j hj => by omega⟩
  | succ m ih =>
    have hmul : (curr * 17).toNat = curr.toNat * 17 := by
      rw [UInt64.toNat_mul]; simp; omega
    have hnext : ((curr * 17) % Rust.QLL).toNat = curr.toNat * 17 % 3329 := by
      rw [UInt64.toNat_mod, hmul]; rfl
    have hnext_lt : ((curr * 17) % Rust.QLL).toNat < 3329 := by
      rw [hnext]; omega
    obtain ⟨hlen, hrec⟩ := ih ((curr * 17) % Rust.QLL) hnext_lt
    refine ⟨by simp [rustZetaPowLoop, hlen], fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [rustZetaPowLoop, List.getD, List.getElem?_cons_zero, Option.getD_some, modPow]
      rw [trunc64to16_of_lt curr (by omega)]
      refine ⟨by omega, hcurr⟩
    | succ k =>
      simp only [rustZetaPowLoop, List.getD, List.getElem?_cons_succ]
      obtain ⟨heq, hlt⟩ := hrec k (by omega)
      simp only [List.getD] at heq hlt
      refine ⟨?_, hlt⟩
      rw [heq, hnext]
      simp only [modPow]
      have hcast : ((curr.toNat * 17 % 3329 : Nat) : Int) = ((curr.toNat : Int) * 17) % 3329 := by
        omega
      rw [hcast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
        Int.mul_emod (curr.toNat : Int), Int.emod_emod, ← Int.mul_emod]
      congr 1
      rw [Int.mul_assoc, Int.mul_comm (17 : Int) (modPow ZETA k), ← Int.mul_assoc]

/-- **Theorem 2 (`ZETA_POW_BITREV` FIPS 203 conformance).**
Every entry `i ∈ 0..127` of Rust `ZETA_POW_BITREV` is canonical (`< 3329`) and equals
`17^(BitRev_7(i)) mod 3329`. -/
theorem rustZetaPowBitrev_conforms :
    ∀ i : Fin 128,
      ((rustZetaPowBitrev i.val).toNat : Int) = modPow ZETA (bitrev7 i.val) ∧
      (rustZetaPowBitrev i.val).toNat < 3329 := by
  intro i
  obtain ⟨hlen, hspec⟩ := rustZetaPowLoop_spec 128 1 (by decide)
  have hbr := bitrev7_lt i.val
  have hget : rustZetaPowBitrev i.val = (rustZetaPowLoop 128 1).getD (bitrev7 i.val) 0 := by
    unfold rustZetaPowBitrev rustZetaPowTable Array.getD List.getD
    simp [hlen, hbr]
  rw [hget]
  obtain ⟨heq, hlt⟩ := hspec (bitrev7 i.val) hbr
  refine ⟨?_, hlt⟩
  rw [heq]
  rw [show ((1 : UInt64).toNat : Int) = 1 from rfl, Int.one_mul, modPow_mod]

/-- **Theorem 3 (`GAMMA` FIPS 203 conformance).**
Every entry `i ∈ 0..127` of Rust `GAMMA` is canonical (`< 3329`), equals
`17^(2·BitRev_7(i) + 1) mod 3329`, and satisfies `GAMMA[i]^128 ≡ -1 (mod 3329)`. -/
theorem rustGamma_conforms :
    ∀ i : Fin 128,
      ((rustGamma i.val).toNat : Int) = modPow ZETA (2 * bitrev7 i.val + 1) ∧
      (rustGamma i.val).toNat < 3329 ∧
      modPow ((rustGamma i.val).toNat : Int) 128 = 3328 := by
  intro i
  obtain ⟨hz_eq, hz_lt⟩ := rustZetaPowBitrev_conforms i
  unfold rustGamma
  dsimp only
  have hz_nat : (rustZetaPowBitrev i.val).toUInt64.toNat = (rustZetaPowBitrev i.val).toNat :=
    UInt16.toNat_toUInt64 _
  have hmul1 : ((rustZetaPowBitrev i.val).toUInt64 * (rustZetaPowBitrev i.val).toUInt64).toNat =
      (rustZetaPowBitrev i.val).toNat * (rustZetaPowBitrev i.val).toNat := by
    rw [UInt64.toNat_mul, hz_nat]
    have : (rustZetaPowBitrev i.val).toNat * (rustZetaPowBitrev i.val).toNat ≤ 3328 * 3328 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmul2 : ((rustZetaPowBitrev i.val).toUInt64 * (rustZetaPowBitrev i.val).toUInt64 * 17).toNat =
      (rustZetaPowBitrev i.val).toNat * (rustZetaPowBitrev i.val).toNat * 17 := by
    rw [UInt64.toNat_mul, hmul1]
    have : (rustZetaPowBitrev i.val).toNat * (rustZetaPowBitrev i.val).toNat ≤ 3328 * 3328 :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [show (17 : UInt64).toNat = 17 from rfl]
    omega
  have hmod : (((rustZetaPowBitrev i.val).toUInt64 * (rustZetaPowBitrev i.val).toUInt64 * 17) %
      Rust.QLL).toNat =
      (rustZetaPowBitrev i.val).toNat * (rustZetaPowBitrev i.val).toNat * 17 % 3329 := by
    rw [UInt64.toNat_mod, hmul2]; rfl
  have hlt : (((rustZetaPowBitrev i.val).toUInt64 * (rustZetaPowBitrev i.val).toUInt64 * 17) %
      Rust.QLL).toNat < 3329 := by
    rw [hmod]; omega
  rw [trunc64to16_of_lt _ (by omega), hmod]
  have hgamma_eq :
      (((rustZetaPowBitrev i.val).toNat * (rustZetaPowBitrev i.val).toNat * 17 % 3329 : Nat) : Int) =
      modPow ZETA (2 * bitrev7 i.val + 1) := by
    have hcast :
        (((rustZetaPowBitrev i.val).toNat * (rustZetaPowBitrev i.val).toNat * 17 % 3329 : Nat) : Int) =
        (((rustZetaPowBitrev i.val).toNat : Int) * ((rustZetaPowBitrev i.val).toNat : Int) * 17) % 3329 := by
      omega
    rw [hcast, hz_eq, show 2 * bitrev7 i.val + 1 = (bitrev7 i.val + bitrev7 i.val) + 1 by omega]
    simp only [modPow]
    rw [modPow_add, Int.mul_emod (modPow ZETA (bitrev7 i.val) * modPow ZETA (bitrev7 i.val)) 17,
      show (17 : Int) % 3329 = 17 from rfl]
  refine ⟨hgamma_eq, by omega, ?_⟩
  rw [hgamma_eq, ← modPow_mul]
  have hexp : (2 * bitrev7 i.val + 1) * 128 = 128 + bitrev7 i.val * 256 := by omega
  rw [hexp, modPow_zeta_add_256, zeta_pow_128]

/-- **Theorem 4 (Bit-reversal layer & inverse-pairing identities).**
Connects `bitrev7` to general `s`-bit reversal across all 7 NTT layers and proves the
inverse pairing `BitRev_7(2^s + b) + BitRev_7(2^(s+1) - 1 - b) = 128`. -/
theorem bitrev7_layer_identities :
    (∀ i : Fin 128, bitrev 7 i.val = bitrev7 i.val) ∧
    (∀ s : Fin 7, ∀ b : Fin 128, b.val < 2 ^ s.val →
      bitrev7 (2 ^ s.val + b.val) = (2 * bitrev s.val b.val + 1) * 2 ^ (6 - s.val)) ∧
    (∀ s : Fin 7, ∀ b : Fin 128, b.val < 2 ^ s.val →
      bitrev7 (2 ^ s.val + b.val) + bitrev7 (2 ^ (s.val + 1) - 1 - b.val) = 128) := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### Rust Montgomery Constants (`ml-kem/src/algebra/montgomery.rs:14-80`) -/

/-- `R = 2^16 mod q` (`montgomery.rs:16`). -/
def rustRModQ : Int := (2 ^ 16 : Int) % q

/-- `centered(x)` mapping `[0, q)` to `[-(q-1)/2, (q-1)/2]` (`montgomery.rs:29-35`). -/
def rustCentered (x : Int) : Int :=
  if x > (q - 1) / 2 then x - q else x

/-- `R2 = centered((R_MOD_Q * R_MOD_Q) % Q)` (`montgomery.rs:20`). -/
def rustR2 : Int := rustCentered ((rustRModQ * rustRModQ) % q)

/-- `INV_NTT_SCALE = centered((3303 * R_MOD_Q) % Q)` (`montgomery.rs:24`). -/
def rustInvNttScale : Int := rustCentered ((3303 * rustRModQ) % q)

/-- `ZETAS[i] = centered((ZETA_POW_BITREV[i] * R_MOD_Q) % Q)` (`montgomery.rs:39-47`). -/
def rustZetas (i : Nat) : Int :=
  rustCentered ((((rustZetaPowBitrev i).toNat : Int) * rustRModQ) % q)

/-- `ZETAS_QINV[i] = qinv_multiple(ZETAS[i])` (`montgomery.rs:49-57`). -/
def rustZetasQinv (i : Nat) : Int := Rust.qinvMultiple (rustZetas i)

/-- `GAMMAS_R2[i] = centered((GAMMA[i] * R2_mod_q) % Q)` (`montgomery.rs:61-70`). -/
def rustGammasR2 (i : Nat) : Int :=
  let r2 := (rustRModQ * rustRModQ) % q
  rustCentered ((((rustGamma i).toNat : Int) * r2) % q)

/-- `GAMMAS_R2_QINV[i] = qinv_multiple(GAMMAS_R2[i])` (`montgomery.rs:72-80`). -/
def rustGammasR2Qinv (i : Nat) : Int := Rust.qinvMultiple (rustGammasR2 i)

private theorem rustCentered_spec (x : Int) (hx : 0 ≤ x ∧ x < 3329) :
    -1664 ≤ rustCentered x ∧ rustCentered x ≤ 1664 ∧ rustCentered x % 3329 = x % 3329 := by
  unfold rustCentered q
  split <;> omega

/-- **Theorem 5 (Montgomery tables conformance & centered bounds).**
All 128 `ZETAS`, all 128 `GAMMAS_R2`, `R2`, and `INV_NTT_SCALE` lie in `[-1664, 1664]`
and match their exact Montgomery-scaled residues modulo `q = 3329`. -/
theorem rust_montgomery_tables_conform :
    (-1664 ≤ rustR2 ∧ rustR2 ≤ 1664 ∧ rustR2 % q = (2 ^ 16 * 2 ^ 16 : Int) % q) ∧
    (-1664 ≤ rustInvNttScale ∧ rustInvNttScale ≤ 1664 ∧
      rustInvNttScale % q = (3303 * 2 ^ 16 : Int) % q) ∧
    (∀ i : Fin 128,
      -1664 ≤ rustZetas i.val ∧ rustZetas i.val ≤ 1664 ∧
      rustZetas i.val % q = (modPow ZETA (bitrev7 i.val) * 2 ^ 16) % q) ∧
    (∀ i : Fin 128,
      -1664 ≤ rustGammasR2 i.val ∧ rustGammasR2 i.val ≤ 1664 ∧
      rustGammasR2 i.val % q =
        (modPow ZETA (2 * bitrev7 i.val + 1) * (2 ^ 16 * 2 ^ 16)) % q) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i
    obtain ⟨hz_eq, _⟩ := rustZetaPowBitrev_conforms i
    unfold rustZetas
    have hrem : 0 ≤ (((rustZetaPowBitrev i.val).toNat : Int) * rustRModQ) % 3329 ∧
        (((rustZetaPowBitrev i.val).toNat : Int) * rustRModQ) % 3329 < 3329 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    obtain ⟨h1, h2, h3⟩ := rustCentered_spec _ hrem
    refine ⟨h1, h2, ?_⟩
    rw [h3, Int.emod_emod, hz_eq]
    unfold rustRModQ
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  · intro i
    obtain ⟨hg_eq, _, _⟩ := rustGamma_conforms i
    unfold rustGammasR2
    dsimp only
    have hrem : 0 ≤ (((rustGamma i.val).toNat : Int) * ((rustRModQ * rustRModQ) % 3329)) % 3329 ∧
        (((rustGamma i.val).toNat : Int) * ((rustRModQ * rustRModQ) % 3329)) % 3329 < 3329 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    obtain ⟨h1, h2, h3⟩ := rustCentered_spec _ hrem
    refine ⟨h1, h2, ?_⟩
    rw [h3, Int.emod_emod, hg_eq]
    have hr2_mod : ((rustRModQ * rustRModQ) % 3329) % 3329 = (2 ^ 16 * 2 ^ 16 : Int) % 3329 := by
      decide
    exact mul_mod_congr rfl hr2_mod

/-! ## Section 3: Algebraic NTT / InvNTT / MultiplyNTTs & Negacyclic Polynomial Multiplication -/

/-- Exponent `e(s, b) = (2 · bitrev_s(b) + 1) · 2^(7 - s)` for block `b < 2^s` at stage `s ≤ 7`. -/
def stageExp (s b : Nat) : Nat := (2 * bitrev s b + 1) * 2 ^ (7 - s)

/-- Expected remainder coefficient `j` of `f(X) mod (X^(2^(8-s)) - ζ^e(s, b))`. -/
def stageEval (f : Nat → Int) (s b j : Nat) : Int :=
  sumRange (2 ^ s) (fun m => f (m * 2 ^ (8 - s) + j) * modPow ZETA (m * stageExp s b))

/-- One algebraic forward NTT layer `s ∈ {0..6}` (`len = 2^(7 - s)`, `2^s` blocks). -/
def specNttLayer (s : Nat) (a : Nat → Int) : Nat → Int :=
  let len := 2 ^ (7 - s)
  fun idx =>
    let b := idx / (2 * len)
    let off := idx % (2 * len)
    let z : Int := modPow ZETA (bitrev7 (2 ^ s + b))
    if off < len then
      a idx + z * a (idx + len)
    else
      a (idx - len) - z * a idx

/-- Stage `s` forward NTT (`s = 0..7`): applies layers `0, ..., s - 1`. -/
def specNttStage : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | s + 1, f => specNttLayer s (specNttStage s f)

/-- Full 7-layer FIPS 203 Algorithm 9 NTT modulo `q`. -/
def specNtt (f : Nat → Int) (i : Nat) : Int :=
  specNttStage 7 f i % q

/-- One algebraic inverse NTT layer `s ∈ {0..6}` (`len = 2^(7 - s)`, `2^s` blocks). -/
def specInvNttLayer (s : Nat) (a : Nat → Int) : Nat → Int :=
  let len := 2 ^ (7 - s)
  fun idx =>
    let b := idx / (2 * len)
    let off := idx % (2 * len)
    let z : Int := modPow ZETA (bitrev7 (2 ^ (s + 1) - 1 - b))
    if off < len then
      a idx + a (idx + len)
    else
      z * (a idx - a (idx - len))

/-- Reverse layers `s - 1, s - 2, ..., 0`. -/
def specInvNttLayers : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | s + 1, f => specInvNttLayers s (specInvNttLayer s f)

/-- Full 7-layer FIPS 203 Algorithm 10 `NTT⁻¹` modulo `q`. -/
def specInvNtt (f : Nat → Int) (i : Nat) : Int :=
  (3303 * specInvNttLayers 7 f i) % q

/-- FIPS 203 Algorithms 11 & 12 (`MultiplyNTTs` / `BaseCaseMultiply`). -/
def specMultiplyNtts (a b : Nat → Int) (idx : Nat) : Int :=
  let i := idx / 2
  let gamma : Int := modPow ZETA (2 * bitrev7 i + 1)
  if idx % 2 = 0 then
    (a (2 * i) * b (2 * i) + a (2 * i + 1) * b (2 * i + 1) * gamma) % q
  else
    (a (2 * i) * b (2 * i + 1) + a (2 * i + 1) * b (2 * i)) % q

/-- Exact negacyclic polynomial multiplication in `Z_q[X] / (X^256 + 1)`. -/
def polyMulNegacyclic (f g : Nat → Int) (k : Nat) : Int :=
  sumRange 256 (fun u =>
    sumRange 256 (fun v =>
      if u + v = k then f u * g v
      else if u + v = k + 256 then -(f u * g v)
      else 0))

/-- **Theorem 6 (Single-sum formula for negacyclic multiplication).**
For `k < 256`, `polyMulNegacyclic f g k` equals the standard convolution sum
`∑_{u ≤ k} f_u g_{k-u} - ∑_{u > k} f_u g_{k+256-u}`. -/
theorem polyMulNegacyclic_single_sum (f g : Nat → Int) (k : Nat) (hk : k < 256) :
    polyMulNegacyclic f g k =
      sumRange 256 (fun u =>
        if u ≤ k then f u * g (k - u) else -(f u * g (k + 256 - u))) := by
  unfold polyMulNegacyclic
  apply sumRange_congr
  intro u hu
  by_cases hle : u ≤ k
  · simp only [hle, ite_true]
    have hinner :
        sumRange 256 (fun v =>
          if u + v = k then f u * g v
          else if u + v = k + 256 then -(f u * g v)
          else 0) =
        sumRange 256 (fun v => if v = k - u then f u * g v else 0) := by
      apply sumRange_congr
      intro v hv
      by_cases hv1 : v = k - u
      · rw [if_pos (by omega : u + v = k), if_pos hv1]
      · rw [if_neg (by omega : u + v ≠ k), if_neg (by omega : u + v ≠ k + 256), if_neg hv1]
    rw [hinner, sumRange_ite_eq, if_pos (by omega : k - u < 256)]
  · simp only [hle, ite_false]
    have hinner :
        sumRange 256 (fun v =>
          if u + v = k then f u * g v
          else if u + v = k + 256 then -(f u * g v)
          else 0) =
        sumRange 256 (fun v => if v = k + 256 - u then -(f u * g v) else 0) := by
      apply sumRange_congr
      intro v hv
      by_cases hv2 : v = k + 256 - u
      · rw [if_neg (by omega : u + v ≠ k), if_pos (by omega : u + v = k + 256), if_pos hv2]
      · rw [if_neg (by omega : u + v ≠ k), if_neg (by omega : u + v ≠ k + 256), if_neg hv2]
    rw [hinner, sumRange_ite_eq, if_pos (by omega : k + 256 - u < 256)]

/-! ### Algebraic Evaluation Equivalence (`specNtt` = `f mod (X^2 - γ_i)`) -/

private theorem stageExp_children (s b : Nat) (hs : s < 7) (hb : b < 2 ^ s) :
    stageExp (s + 1) (2 * b) = bitrev7 (2 ^ s + b) ∧
    stageExp (s + 1) (2 * b + 1) = bitrev7 (2 ^ s + b) + 128 ∧
    stageExp s b = 2 * bitrev7 (2 ^ s + b) := by
  have hb128 : b < 128 := by
    have : 2 ^ s ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hbr := bitrev7_layer_identities.2.1 ⟨s, hs⟩ ⟨b, hb128⟩ hb
  simp only at hbr
  have hpow : 2 ^ (7 - s) = 2 * 2 ^ (6 - s) := by
    have : 7 - s = (6 - s) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (7 - (s + 1)) = 2 ^ (6 - s) := by
    congr 1; omega
  have hmulpow : 2 ^ s * 2 ^ (6 - s) = 64 := by
    rw [← Nat.pow_add, show s + (6 - s) = 6 by omega]
  refine ⟨?_, ?_, ?_⟩
  · unfold stageExp
    have hbr0 : bitrev (s + 1) (2 * b) = bitrev s b := by
      simpa using bitrev_two_mul_add s b 0 (by omega)
    rw [hbr0, hpow2, hbr]
  · unfold stageExp
    rw [bitrev_two_mul_add s b 1 (by omega), hpow2, hbr]
    have hdistrib : (2 * (1 * 2 ^ s + bitrev s b) + 1) * 2 ^ (6 - s) =
        (2 * bitrev s b + 1) * 2 ^ (6 - s) + 2 * (2 ^ s * 2 ^ (6 - s)) := by
      have hlin : 2 * (1 * 2 ^ s + bitrev s b) + 1 = (2 * bitrev s b + 1) + 2 * 2 ^ s := by omega
      rw [hlin, Nat.add_mul, Nat.mul_assoc]
    rw [hdistrib, hmulpow]
  · unfold stageExp
    rw [hpow, hbr, Nat.mul_comm 2 (2 ^ (6 - s)), ← Nat.mul_assoc, Nat.mul_comm _ 2]

/-- **Theorem 7 (Layer-by-layer algebraic NTT invariant).**
After `s` forward NTT layers (`s ≤ 7`), block `b < 2^s` holds the exact remainder
`f(X) mod (X^(2^(8-s)) - ζ^e(s, b))` modulo `q = 3329`. -/
theorem specNttStage_eval (f : Nat → Int) (s : Nat) (hs : s ≤ 7) :
    ∀ b j, b < 2 ^ s → j < 2 ^ (8 - s) →
      specNttStage s f (b * 2 ^ (8 - s) + j) % q = stageEval f s b j % q := by
  induction s with
  | zero =>
    intro b j hb hj
    have hb0 : b = 0 := by omega
    subst hb0
    simp [specNttStage, stageEval, sumRange, modPow]
  | succ s ih =>
    intro b' j hb' hj
    have hs7 : s < 7 := by omega
    have ih' := ih (by omega)
    let len := 2 ^ (7 - s)
    have hlen_pos : 0 < len := Nat.two_pow_pos _
    have h2len : 2 * len = 2 ^ (8 - s) := by
      have : 8 - s = (7 - s) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hj_len : j < len := by
      have : 8 - (s + 1) = 7 - s := by omega
      rwa [this] at hj
    have h8s1 : 2 ^ (8 - (s + 1)) = len := by congr 1; omega
    rw [h8s1]
    let b := b' / 2
    let c := b' % 2
    have hb_lt : b < 2 ^ s := by
      have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hc_lt : c < 2 := Nat.mod_lt _ (by omega)
    have hb'_eq : b' = 2 * b + c := by omega
    obtain ⟨he0, he1, hep⟩ := stageExp_children s b hs7 hb_lt
    have hclt_2len : c * len + j < 2 * len := by
      rcases (by omega : c = 0 ∨ c = 1) with hc0 | hc1
      · rw [hc0, Nat.zero_mul]; omega
      · rw [hc1, Nat.one_mul]; omega
    have hidx : b' * len + j = b * (2 * len) + (c * len + j) := by
      rw [hb'_eq, Nat.add_mul, Nat.mul_comm 2 b, Nat.mul_assoc b 2 len, Nat.add_assoc]
    have hdiv : (b' * len + j) / (2 * len) = b := by
      rw [hidx, Nat.mul_comm b (2 * len), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hclt_2len, Nat.add_zero]
    have hmod : (b' * len + j) % (2 * len) = c * len + j := by
      rw [hidx, Nat.mul_comm b (2 * len), Nat.mul_add_mod,
        Nat.mod_eq_of_lt hclt_2len]
    change (specNttLayer s (specNttStage s f) (b' * len + j)) % 3329 = stageEval f (s + 1) b' j % 3329
    unfold specNttLayer
    dsimp only
    change (if (b' * len + j) % (2 * len) < len then
        specNttStage s f (b' * len + j) +
          modPow ZETA (bitrev7 (2 ^ s + (b' * len + j) / (2 * len))) *
            specNttStage s f (b' * len + j + len)
      else
        specNttStage s f (b' * len + j - len) -
          modPow ZETA (bitrev7 (2 ^ s + (b' * len + j) / (2 * len))) *
            specNttStage s f (b' * len + j)) % 3329 = _
    rw [hdiv, hmod]
    have hlo : specNttStage s f (b * (2 * len) + j) % 3329 = stageEval f s b j % 3329 := by
      simpa [h2len] using ih' b j hb_lt (by omega)
    have hhi : specNttStage s f (b * (2 * len) + (len + j)) % 3329 =
        stageEval f s b (len + j) % 3329 := by
      simpa [h2len] using ih' b (len + j) hb_lt (by omega)
    unfold stageEval
    rw [show 2 ^ (s + 1) = 2 * 2 ^ s by rw [Nat.pow_succ, Nat.mul_comm],
      sumRange_even_odd, h8s1]
    by_cases hc0 : c = 0
    · have hclt : c * len + j < len := by rw [hc0, Nat.zero_mul]; omega
      rw [if_pos hclt]
      have hidx0 : b' * len + j = b * (2 * len) + j := by
        rw [hidx, hc0, Nat.zero_mul, Nat.zero_add]
      have hidx0' : b * (2 * len) + j + len = b * (2 * len) + (len + j) := by omega
      rw [hidx0, hidx0']
      have hstep := add_mod_congr hlo
        (mul_mod_congr (a := modPow ZETA (bitrev7 (2 ^ s + b))) rfl hhi)
      rw [hstep]
      unfold stageEval
      rw [← sumRange_mul_left]
      apply add_mod_congr
      · apply sumRange_congr_mod
        intro m _
        have hm1 : m * 2 ^ (8 - s) + j = 2 * m * len + j := by
          rw [← h2len, Nat.mul_left_comm, Nat.mul_assoc]
        have hm2 : m * stageExp s b = 2 * m * stageExp (s + 1) b' := by
          have hb'0 : b' = 2 * b := by omega
          rw [hb'0, he0, hep, Nat.mul_left_comm, Nat.mul_assoc]
        rw [hm1, hm2]
      · apply sumRange_congr_mod
        intro m _
        have hm1 : m * 2 ^ (8 - s) + (len + j) = (2 * m + 1) * len + j := by
          rw [← h2len, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]
        have hm2 : bitrev7 (2 ^ s + b) + m * stageExp s b =
            (2 * m + 1) * stageExp (s + 1) b' := by
          have hb'0 : b' = 2 * b := by omega
          rw [hb'0, he0, hep, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm m 2, Nat.mul_assoc,
            Nat.add_comm]
        rw [hm1, ← Int.mul_left_comm]
        exact mul_mod_congr rfl (by rw [← modPow_add, hm2, modPow_mod])
    · have hc1 : c = 1 := by omega
      have hcnlt : ¬ (c * len + j < len) := by rw [hc1, Nat.one_mul]; omega
      rw [if_neg hcnlt]
      have hidx1' : b' * len + j = b * (2 * len) + (len + j) := by
        rw [hidx, hc1, Nat.one_mul]
      have hidx1 : b * (2 * len) + (len + j) - len = b * (2 * len) + j := by omega
      rw [hidx1', hidx1]
      have hstep := sub_mod_congr hlo
        (mul_mod_congr (a := modPow ZETA (bitrev7 (2 ^ s + b))) rfl hhi)
      rw [hstep]
      unfold stageEval
      rw [← sumRange_mul_left, Int.sub_eq_add_neg]
      apply add_mod_congr
      · apply sumRange_congr_mod
        intro m _
        have hm1 : m * 2 ^ (8 - s) + j = 2 * m * len + j := by
          rw [← h2len, Nat.mul_left_comm, Nat.mul_assoc]
        have hm2 : 2 * m * stageExp (s + 1) b' = m * stageExp s b + m * 256 := by
          have hb'1 : b' = 2 * b + 1 := by omega
          rw [hb'1, he1, hep, Nat.mul_add, Nat.mul_left_comm m 2, Nat.mul_assoc]
          have h2 : 2 * m * 128 = m * 256 := by omega
          rw [h2]
        rw [hm1, hm2, modPow_zeta_add_256]
      · have hneg : -(sumRange (2 ^ s) (fun m =>
            modPow ZETA (bitrev7 (2 ^ s + b)) *
              (f (m * 2 ^ (8 - s) + (len + j)) * modPow ZETA (m * stageExp s b)))) =
            sumRange (2 ^ s) (fun m =>
              -(modPow ZETA (bitrev7 (2 ^ s + b)) *
                (f (m * 2 ^ (8 - s) + (len + j)) * modPow ZETA (m * stageExp s b)))) := by
          rw [show ∀ x : Int, -x = (-1) * x from fun x => by omega, ← sumRange_mul_left]
          apply sumRange_congr; intro m _; omega
        rw [hneg]
        apply sumRange_congr_mod
        intro m _
        have hm1 : m * 2 ^ (8 - s) + (len + j) = (2 * m + 1) * len + j := by
          rw [← h2len, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]
        have hm2 : (2 * m + 1) * stageExp (s + 1) b' =
            ((bitrev7 (2 ^ s + b) + m * stageExp s b) + 128) + m * 256 := by
          have hb'1 : b' = 2 * b + 1 := by omega
          rw [hb'1, he1, hep, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm m 2,
            Nat.mul_assoc]
          have h2 : 2 * m * 128 = m * 256 := by omega
          omega
        rw [hm1, hm2, modPow_zeta_add_256]
        have hpow128 := modPow_zeta_add_128 (bitrev7 (2 ^ s + b) + m * stageExp s b)
        have hlhs : -(modPow ZETA (bitrev7 (2 ^ s + b)) *
              (f ((2 * m + 1) * len + j) * modPow ZETA (m * stageExp s b))) =
            f ((2 * m + 1) * len + j) *
              (-(modPow ZETA (bitrev7 (2 ^ s + b)) * modPow ZETA (m * stageExp s b))) := by
          rw [← Int.mul_left_comm, ← Int.mul_neg]
        rw [hlhs]
        apply mul_mod_congr rfl
        rw [hpow128, modPow_add]
        exact neg_mod_congr (by rw [Int.emod_emod])

/-- **Theorem 8 (FIPS 203 Eq. (4.9)-(4.10) explicit NTT evaluation formula).**
For all `f` and `i < 128`, `(specNtt f (2*i), specNtt f (2*i+1))` equals
`(∑_{m<128} f_{2m} · γ_i^m, ∑_{m<128} f_{2m+1} · γ_i^m) mod q`
where `γ_i = ζ^(2·BitRev_7(i) + 1)`. -/
theorem specNtt_eval_formula (f : Nat → Int) (i : Fin 128) :
    let gamma := modPow ZETA (2 * bitrev7 i.val + 1)
    specNtt f (2 * i.val) =
      sumRange 128 (fun m => f (2 * m) * gamma ^ m) % q ∧
    specNtt f (2 * i.val + 1) =
      sumRange 128 (fun m => f (2 * m + 1) * gamma ^ m) % q := by
  intro gamma
  have hbr : bitrev 7 i.val = bitrev7 i.val := bitrev7_layer_identities.1 i
  have hexp : stageExp 7 i.val = 2 * bitrev7 i.val + 1 := by
    unfold stageExp; rw [hbr]; simp
  have h0 := specNttStage_eval f 7 (by omega) i.val 0 i.isLt (by decide)
  have h1 := specNttStage_eval f 7 (by omega) i.val 1 i.isLt (by decide)
  have hpow : ∀ m : Nat, modPow ZETA (m * stageExp 7 i.val) % 3329 = (gamma ^ m) % 3329 := by
    intro m
    rw [hexp, Nat.mul_comm, modPow_mul, modPow_mod, modPow_eq_pow_mod]
  constructor
  · unfold specNtt
    have hi : i.val * 2 ^ (8 - 7) + 0 = 2 * i.val := by omega
    rw [← hi, h0]
    unfold stageEval
    apply sumRange_congr_mod
    intro m _
    rw [show m * 2 ^ (8 - 7) + 0 = 2 * m by omega]
    exact mul_mod_congr rfl (hpow m)
  · unfold specNtt
    have hi : i.val * 2 ^ (8 - 7) + 1 = 2 * i.val + 1 := by omega
    rw [← hi, h1]
    unfold stageEval
    apply sumRange_congr_mod
    intro m _
    rw [show m * 2 ^ (8 - 7) + 1 = 2 * m + 1 by omega]
    exact mul_mod_congr rfl (hpow m)

/-- Coefficient `k` of `Q(X) * (X^2 - gamma) + (r0 + r1 * X)` in `Z[X]`. -/
def quadDivReconstruct (Q : Nat → Int) (gamma r0 r1 : Int) (k : Nat) : Int :=
  (if 2 ≤ k then Q (k - 2) else 0) - gamma * Q k +
  (if k = 0 then r0 else if k = 1 then r1 else 0)

/-- Explicit quotient polynomial `Q(X)` of degree `< 254` for dividing `f(X)` by `X^2 - gamma`. -/
def quadDivQuot (f : Nat → Int) (gamma : Int) (k : Nat) : Int :=
  if k < 254 then
    sumRange (127 - k / 2) (fun t => f (k + 2 + 2 * t) * gamma ^ t)
  else 0

/-- **Theorem 9 (Exact polynomial remainder in `Z_q[X] / (X^2 - γ_i)`).**
For every polynomial `f` of degree `< 256` and every `i : Fin 128`, the linear polynomial
`specNtt f (2*i) + specNtt f (2*i+1) · X` is the exact remainder of `f(X)` modulo
`X^2 - ζ^(2·BitRev_7(i) + 1)` in `Z_3329[X]`:
`f(X) ≡ Q_i(X) · (X^2 - γ_i) + (f̂_{2i} + f̂_{2i+1} · X) (mod 3329)` at every degree `k < 256`. -/
theorem specNtt_eq_poly_mod_quad (f : Nat → Int) (i : Fin 128) :
    let gamma := modPow ZETA (2 * bitrev7 i.val + 1)
    let Q := quadDivQuot f gamma
    ∀ k, k < 256 →
      quadDivReconstruct Q gamma (specNtt f (2 * i.val)) (specNtt f (2 * i.val + 1)) k % q =
        f k % q := by
  intro gamma Q k hk
  obtain ⟨hr0, hr1⟩ := specNtt_eval_formula f i
  unfold quadDivReconstruct
  by_cases hk0 : k = 0
  · subst hk0
    simp only [show ¬ (2 ≤ 0) by omega, ite_false, ite_true, Int.zero_sub]
    have hq0 : gamma * Q 0 = sumRange 127 (fun t => f (2 * (t + 1)) * gamma ^ (t + 1)) := by
      unfold Q quadDivQuot
      simp only [show (0 : Nat) < 254 by omega, ite_true, Nat.zero_div, Nat.sub_zero,
        ← sumRange_mul_left]
      apply sumRange_congr
      intro t _
      rw [show 0 + 2 + 2 * t = 2 * (t + 1) by omega, Int.pow_succ,
        Int.mul_comm (gamma ^ t) gamma, ← Int.mul_assoc, Int.mul_comm gamma (f _), Int.mul_assoc]
    have hsplit : sumRange 128 (fun m => f (2 * m) * gamma ^ m) = f 0 + gamma * Q 0 := by
      rw [show (128 : Nat) = 127 + 1 by rfl, sumRange_succ_shift, hq0]
      simp only [Nat.mul_zero, Int.pow_zero, Int.mul_one]
    rw [Int.add_emod, hr0, Int.emod_emod, hsplit, ← Int.add_emod]
    rw [show -(gamma * Q 0) + (f 0 + gamma * Q 0) = f 0 by omega]
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [show ¬ (2 ≤ 1) by omega, show (1 : Nat) ≠ 0 by omega, ite_false, ite_true,
        Int.zero_sub]
      have hq1 : gamma * Q 1 = sumRange 127 (fun t => f (2 * (t + 1) + 1) * gamma ^ (t + 1)) := by
        unfold Q quadDivQuot
        simp only [show (1 : Nat) < 254 by omega, ite_true, show 1 / 2 = 0 by rfl, Nat.sub_zero,
          ← sumRange_mul_left]
        apply sumRange_congr
        intro t _
        rw [show 1 + 2 + 2 * t = 2 * (t + 1) + 1 by omega, Int.pow_succ,
          Int.mul_comm (gamma ^ t) gamma, ← Int.mul_assoc, Int.mul_comm gamma (f _), Int.mul_assoc]
      have hsplit : sumRange 128 (fun m => f (2 * m + 1) * gamma ^ m) = f 1 + gamma * Q 1 := by
        rw [show (128 : Nat) = 127 + 1 by rfl, sumRange_succ_shift, hq1]
        simp only [Nat.mul_zero, Nat.zero_add, Int.pow_zero, Int.mul_one]
      rw [Int.add_emod, hr1, Int.emod_emod, hsplit, ← Int.add_emod]
      rw [show -(gamma * Q 1) + (f 1 + gamma * Q 1) = f 1 by omega]
    · have hk2 : 2 ≤ k := by omega
      simp only [hk2, hk0, hk1, ite_true, ite_false, Int.add_zero]
      have htel : Q (k - 2) - gamma * Q k = f k := by
        by_cases hk254 : k < 254
        · unfold Q quadDivQuot
          simp only [show k - 2 < 254 by omega, hk254, ite_true]
          have hn : 127 - (k - 2) / 2 = (127 - k / 2) + 1 := by omega
          rw [hn, sumRange_succ_shift, ← sumRange_mul_left]
          have h0 : f (k - 2 + 2 + 2 * 0) * gamma ^ 0 = f k := by
            rw [show k - 2 + 2 + 2 * 0 = k by omega]; simp
          have htail :
              sumRange (127 - k / 2) (fun i => f (k - 2 + 2 + 2 * (i + 1)) * gamma ^ (i + 1)) =
              sumRange (127 - k / 2) (fun t => gamma * (f (k + 2 + 2 * t) * gamma ^ t)) := by
            apply sumRange_congr
            intro t _
            rw [show k - 2 + 2 + 2 * (t + 1) = k + 2 + 2 * t by omega, Int.pow_succ,
              Int.mul_comm (gamma ^ t) gamma, ← Int.mul_assoc, Int.mul_comm (f _) gamma,
              Int.mul_assoc]
          rw [h0, htail]
          omega
        · unfold Q quadDivQuot
          simp only [show k - 2 < 254 by omega, hk254, ite_true, ite_false, Int.mul_zero,
            Int.sub_zero]
          have hn : 127 - (k - 2) / 2 = 1 := by omega
          rw [hn]
          simp only [sumRange, Int.zero_add, Int.pow_zero, Int.mul_one]
          congr 1; omega
      rw [htel]

/-! ### Exact Invertibility (`InvNTT ∘ NTT = id` and `NTT ∘ InvNTT = id` mod `q`) -/

private theorem two_mul_pow_7_sub_mul (s : Nat) (hs : s < 7) :
    2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by
  rw [Nat.mul_left_comm, ← Nat.pow_add, show s + (7 - s) = 7 by omega]

private theorem layer_hi_lt_256 (s i : Nat) (hs : s < 7) (hi : i < 256)
    (hoff : i % (2 * 2 ^ (7 - s)) < 2 ^ (7 - s)) :
    i + 2 ^ (7 - s) < 256 := by
  have hlen_pos : 0 < 2 ^ (7 - s) := Nat.two_pow_pos _
  have h256 := two_mul_pow_7_sub_mul s hs
  have hdiv : i / (2 * 2 ^ (7 - s)) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul (by omega), h256]; exact hi
  have hdm : i / (2 * 2 ^ (7 - s)) * (2 * 2 ^ (7 - s)) + i % (2 * 2 ^ (7 - s)) = i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i (2 * 2 ^ (7 - s))
  have hblk : (i / (2 * 2 ^ (7 - s)) + 1) * (2 * 2 ^ (7 - s)) ≤ 256 := by
    rw [← h256]; exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hblk
  generalize i / (2 * 2 ^ (7 - s)) * (2 * 2 ^ (7 - s)) = q0 at hdm hblk
  omega

private theorem specNttLayer_congr_mod (s : Nat) {a b : Nat → Int}
    (h : ∀ i, i < 256 → a i % 3329 = b i % 3329) (hs : s < 7) :
    ∀ i, i < 256 → specNttLayer s a i % 3329 = specNttLayer s b i % 3329 := by
  intro i hi
  unfold specNttLayer
  dsimp only
  split
  · rename_i hoff
    exact add_mod_congr (h i hi) (mul_mod_congr rfl (h _ (layer_hi_lt_256 s i hs hi hoff)))
  · exact sub_mod_congr (h _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)) (mul_mod_congr rfl (h i hi))

private theorem specInvNttLayer_congr_mod (s : Nat) {a b : Nat → Int}
    (h : ∀ i, i < 256 → a i % 3329 = b i % 3329) (hs : s < 7) :
    ∀ i, i < 256 → specInvNttLayer s a i % 3329 = specInvNttLayer s b i % 3329 := by
  intro i hi
  unfold specInvNttLayer
  dsimp only
  split
  · rename_i hoff
    exact add_mod_congr (h i hi) (h _ (layer_hi_lt_256 s i hs hi hoff))
  · exact mul_mod_congr rfl (sub_mod_congr (h i hi) (h _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)))

private theorem specInvNttLayer_scale (s : Nat) (c : Int) (a : Nat → Int) (i : Nat) :
    specInvNttLayer s (fun j => c * a j) i = c * specInvNttLayer s a i := by
  unfold specInvNttLayer
  dsimp only
  split
  · rw [Int.mul_add]
  · rw [← Int.mul_sub, Int.mul_left_comm]

private theorem specNttLayer_scale (s : Nat) (c : Int) (a : Nat → Int) (i : Nat) :
    specNttLayer s (fun j => c * a j) i = c * specNttLayer s a i := by
  unfold specNttLayer
  dsimp only
  split
  · rw [Int.mul_add, Int.mul_left_comm]
  · rw [Int.mul_sub, Int.mul_left_comm]

private theorem specInvNttLayers_congr_mod (n : Nat) (hn : n ≤ 7) {a b : Nat → Int}
    (h : ∀ i, i < 256 → a i % 3329 = b i % 3329) :
    ∀ i, i < 256 → specInvNttLayers n a i % 3329 = specInvNttLayers n b i % 3329 := by
  induction n generalizing a b with
  | zero => exact h
  | succ s ih =>
    intro i hi
    exact ih (by omega) (specInvNttLayer_congr_mod s h (by omega)) i hi

private theorem specInvNttLayers_scale (n : Nat) (c : Int) (a : Nat → Int) (i : Nat) :
    specInvNttLayers n (fun j => c * a j) i = c * specInvNttLayers n a i := by
  induction n generalizing a with
  | zero => rfl
  | succ s ih =>
    simp only [specInvNttLayers]
    have heq : specInvNttLayer s (fun j => c * a j) = fun j => c * specInvNttLayer s a j :=
      funext (specInvNttLayer_scale s c a)
    rw [heq, ih]

private theorem layer_zeta_prod (s b : Nat) (hs : s < 7) (hb : b < 2 ^ s) :
    (modPow ZETA (bitrev7 (2 ^ (s + 1) - 1 - b)) * modPow ZETA (bitrev7 (2 ^ s + b))) % 3329 =
      (-1 : Int) % 3329 := by
  have hb128 : b < 128 := by
    have : 2 ^ s ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsum := bitrev7_layer_identities.2.2 ⟨s, hs⟩ ⟨b, hb128⟩ hb
  simp only at hsum
  rw [← modPow_add, Nat.add_comm, hsum, zeta_pow_128]
  decide

/-- **Theorem 10 (Single-layer inverse cancellation `InvLayer_s ∘ FwdLayer_s ≡ 2·id`).** -/
theorem specInvNttLayer_specNttLayer (s : Nat) (hs : s < 7) (a : Nat → Int) (i : Nat)
    (hi : i < 256) :
    specInvNttLayer s (specNttLayer s a) i % q = (2 * a i) % q := by
  unfold specInvNttLayer specNttLayer
  dsimp only
  let len := 2 ^ (7 - s)
  have hlen_pos : 0 < len := Nat.two_pow_pos _
  have h256 := two_mul_pow_7_sub_mul s hs
  let b := i / (2 * len)
  let off := i % (2 * len)
  have hb_lt : b < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul (by omega), h256]; exact hi
  have hbase : b * (2 * len) + off = i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i (2 * len)
  have hprod := layer_zeta_prod s b hs hb_lt
  by_cases hoff : off < len
  · have hdiv2 : (i + len) / (2 * len) = b := by
      have : i + len = b * (2 * len) + (off + len) := by omega
      rw [this, Nat.mul_comm b (2 * len), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega : off + len < 2 * len), Nat.add_zero]
    have hmod2 : (i + len) % (2 * len) = off + len := by
      have : i + len = b * (2 * len) + (off + len) := by omega
      rw [this, Nat.mul_comm b (2 * len), Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : off + len < 2 * len)]
    have hnlt : ¬ (off + len < len) := by omega
    rw [if_pos hoff, if_pos hoff, hdiv2, hmod2, if_neg hnlt,
      show i + len - len = i by omega]
    dsimp only [b, len]
    congr 1; omega
  · have hoff_ge : len ≤ off := Nat.not_lt.mp hoff
    have hi_ge : len ≤ i := by
      have h1 : b * (2 * len) + off = i := hbase
      generalize b * (2 * len) = q0 at h1
      omega
    have hdiv1 : (i - len) / (2 * len) = b := by
      have : i - len = b * (2 * len) + (off - len) := by
        have h1 : b * (2 * len) + off = i := hbase
        omega
      rw [this, Nat.mul_comm b (2 * len), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by have := Nat.mod_lt i (by omega : 0 < 2 * len); omega : off - len < 2 * len),
        Nat.add_zero]
    have hmod1 : (i - len) % (2 * len) = off - len := by
      have : i - len = b * (2 * len) + (off - len) := by
        have h1 : b * (2 * len) + off = i := hbase
        omega
      rw [this, Nat.mul_comm b (2 * len), Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by have := Nat.mod_lt i (by omega : 0 < 2 * len); omega : off - len < 2 * len)]
    have hlt1 : off - len < len := by
      have : off < 2 * len := Nat.mod_lt _ (by omega)
      omega
    rw [if_neg hoff, if_neg hoff, hdiv1, hmod1, if_pos hlt1,
      show i - len + len = i by omega]
    let zf := modPow ZETA (bitrev7 (2 ^ s + b))
    let zi := modPow ZETA (bitrev7 (2 ^ (s + 1) - 1 - b))
    have halg : zi * (a (i - len) - zf * a i - (a (i - len) + zf * a i)) =
        (-2) * ((zi * zf) * a i) := by
      rw [show a (i - len) - zf * a i - (a (i - len) + zf * a i) = -(2 * (zf * a i)) by omega]
      rw [Int.mul_neg, ← Int.mul_assoc, Int.mul_comm zi 2, Int.mul_assoc, Int.mul_assoc, Int.neg_mul]
    change (zi * (a (i - len) - zf * a i - (a (i - len) + zf * a i))) % 3329 = (2 * a i) % 3329
    rw [halg]
    have h1 : ((-2) * ((zi * zf) * a i)) % 3329 = ((-2) * ((-1) * a i)) % 3329 :=
      mul_mod_congr rfl (mul_mod_congr hprod rfl)
    rw [h1]
    congr 1; omega

/-- **Theorem 11 (Single-layer forward cancellation `FwdLayer_s ∘ InvLayer_s ≡ 2·id`).** -/
theorem specNttLayer_specInvNttLayer (s : Nat) (hs : s < 7) (a : Nat → Int) (i : Nat)
    (hi : i < 256) :
    specNttLayer s (specInvNttLayer s a) i % q = (2 * a i) % q := by
  unfold specNttLayer specInvNttLayer
  dsimp only
  let len := 2 ^ (7 - s)
  have hlen_pos : 0 < len := Nat.two_pow_pos _
  have h256 := two_mul_pow_7_sub_mul s hs
  let b := i / (2 * len)
  let off := i % (2 * len)
  have hb_lt : b < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul (by omega), h256]; exact hi
  have hbase : b * (2 * len) + off = i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i (2 * len)
  have hprod : (modPow ZETA (bitrev7 (2 ^ s + b)) *
      modPow ZETA (bitrev7 (2 ^ (s + 1) - 1 - b))) % 3329 = (-1 : Int) % 3329 := by
    rw [Int.mul_comm]; exact layer_zeta_prod s b hs hb_lt
  by_cases hoff : off < len
  · have hdiv2 : (i + len) / (2 * len) = b := by
      have : i + len = b * (2 * len) + (off + len) := by omega
      rw [this, Nat.mul_comm b (2 * len), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega : off + len < 2 * len), Nat.add_zero]
    have hmod2 : (i + len) % (2 * len) = off + len := by
      have : i + len = b * (2 * len) + (off + len) := by omega
      rw [this, Nat.mul_comm b (2 * len), Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : off + len < 2 * len)]
    have hnlt : ¬ (off + len < len) := by omega
    rw [if_pos hoff, if_pos hoff, hdiv2, hmod2, if_neg hnlt,
      show i + len - len = i by omega, ← Int.mul_assoc]
    have h1 : (a i + a (i + len) +
        modPow ZETA (bitrev7 (2 ^ s + b)) * modPow ZETA (bitrev7 (2 ^ (s + 1) - 1 - b)) *
          (a (i + len) - a i)) % 3329 =
        (a i + a (i + len) + (-1) * (a (i + len) - a i)) % 3329 :=
      add_mod_congr rfl (mul_mod_congr hprod rfl)
    rw [h1]; congr 1; omega
  · have hoff_ge : len ≤ off := Nat.not_lt.mp hoff
    have hi_ge : len ≤ i := by
      have h1 : b * (2 * len) + off = i := hbase
      generalize b * (2 * len) = q0 at h1
      omega
    have hdiv1 : (i - len) / (2 * len) = b := by
      have : i - len = b * (2 * len) + (off - len) := by
        have h1 : b * (2 * len) + off = i := hbase
        omega
      rw [this, Nat.mul_comm b (2 * len), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by have := Nat.mod_lt i (by omega : 0 < 2 * len); omega : off - len < 2 * len),
        Nat.add_zero]
    have hmod1 : (i - len) % (2 * len) = off - len := by
      have : i - len = b * (2 * len) + (off - len) := by
        have h1 : b * (2 * len) + off = i := hbase
        omega
      rw [this, Nat.mul_comm b (2 * len), Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by have := Nat.mod_lt i (by omega : 0 < 2 * len); omega : off - len < 2 * len)]
    have hlt1 : off - len < len := by
      have : off < 2 * len := Nat.mod_lt _ (by omega)
      omega
    rw [if_neg hoff, if_neg hoff, hdiv1, hmod1, if_pos hlt1,
      show i - len + len = i by omega, ← Int.mul_assoc]
    have h1 : (a (i - len) + a i -
        modPow ZETA (bitrev7 (2 ^ s + b)) * modPow ZETA (bitrev7 (2 ^ (s + 1) - 1 - b)) *
          (a i - a (i - len))) % 3329 =
        (a (i - len) + a i - (-1) * (a i - a (i - len))) % 3329 :=
      sub_mod_congr rfl (mul_mod_congr hprod rfl)
    rw [h1]; congr 1; omega

private theorem specInvNttLayers_specNttStage (n : Nat) (hn : n ≤ 7) (f : Nat → Int) :
    ∀ i, i < 256 → specInvNttLayers n (specNttStage n f) i % 3329 = ((2 : Int) ^ n * f i) % 3329 := by
  induction n with
  | zero =>
    intro i _
    simp [specInvNttLayers, specNttStage]
  | succ s ih =>
    intro i hi
    simp only [specInvNttLayers, specNttStage]
    have hstep := specInvNttLayers_congr_mod s (by omega)
      (fun j hj => specInvNttLayer_specNttLayer s (by omega) (specNttStage s f) j hj) i hi
    rw [hstep, specInvNttLayers_scale]
    have hmul := mul_mod_congr (a := 2) (a' := 2) rfl (ih (by omega) i hi)
    rw [hmul, ← Int.mul_assoc, show (2 : Int) * 2 ^ s = 2 ^ (s + 1) by
      rw [Int.pow_succ, Int.mul_comm]]

/-- **Theorem 12 (Exact left-invertibility `InvNTT(NTT(f)) = f mod q`).** -/
theorem specInvNtt_specNtt (f : Nat → Int) (i : Nat) (hi : i < 256) :
    specInvNtt (specNtt f) i = f i % q := by
  unfold specInvNtt
  have hdrop := specInvNttLayers_congr_mod 7 (by omega)
    (a := specNtt f) (b := specNttStage 7 f)
    (fun j _ => by unfold specNtt; exact Int.emod_emod _ _) i hi
  have h1 := mul_mod_congr (a := 3303) (a' := 3303) rfl hdrop
  have h2 := mul_mod_congr (a := 3303) (a' := 3303) rfl
    (specInvNttLayers_specNttStage 7 (by omega) f i hi)
  rw [h1, h2, ← Int.mul_assoc, Int.mul_emod,
    show (3303 * (2 : Int) ^ 7) % 3329 = 1 from by decide, Int.one_mul, Int.emod_emod]

/-- **Theorem 13 (Exact right-invertibility `NTT(InvNTT(f)) = f mod q`).** -/
theorem specNtt_specInvNtt (f : Nat → Int) (i : Nat) (hi : i < 256) :
    specNtt (specInvNtt f) i = f i % q := by
  have hstage_congr : ∀ s, s ≤ 7 → ∀ a b : Nat → Int,
      (∀ j, j < 256 → a j % 3329 = b j % 3329) →
      ∀ j, j < 256 → specNttStage s a j % 3329 = specNttStage s b j % 3329 := by
    intro s hs
    induction s with
    | zero => intro a b h j hj; exact h j hj
    | succ k ih =>
      intro a b h j hj
      exact specNttLayer_congr_mod k (ih (by omega) a b h) (by omega) j hj
  have hstage_scale : ∀ s (c : Int) (a : Nat → Int) (j : Nat),
      specNttStage s (fun k => c * a k) j = c * specNttStage s a j := by
    intro s c a
    induction s with
    | zero => intro j; rfl
    | succ k ih =>
      intro j
      simp only [specNttStage]
      have heq : specNttStage k (fun m => c * a m) = fun m => c * specNttStage k a m := funext ih
      rw [heq, specNttLayer_scale]
  let g6 := specInvNttLayer 6 f
  let g5 := specInvNttLayer 5 g6
  let g4 := specInvNttLayer 4 g5
  let g3 := specInvNttLayer 3 g4
  let g2 := specInvNttLayer 2 g3
  let g1 := specInvNttLayer 1 g2
  let g0 := specInvNttLayer 0 g1
  have h0 : ∀ j, j < 256 → specNttLayer 0 g0 j % 3329 = (2 * g1 j) % 3329 :=
    specNttLayer_specInvNttLayer 0 (by omega) g1
  have h1 : ∀ j, j < 256 → specNttLayer 1 (specNttLayer 0 g0) j % 3329 = (4 * g2 j) % 3329 := by
    intro j hj
    rw [specNttLayer_congr_mod 1 h0 (by omega) j hj, specNttLayer_scale]
    rw [mul_mod_congr rfl (specNttLayer_specInvNttLayer 1 (by omega) g2 j hj), ← Int.mul_assoc]; rfl
  have h2 : ∀ j, j < 256 →
      specNttLayer 2 (specNttLayer 1 (specNttLayer 0 g0)) j % 3329 = (8 * g3 j) % 3329 := by
    intro j hj
    rw [specNttLayer_congr_mod 2 h1 (by omega) j hj, specNttLayer_scale]
    rw [mul_mod_congr rfl (specNttLayer_specInvNttLayer 2 (by omega) g3 j hj), ← Int.mul_assoc]; rfl
  have h3 : ∀ j, j < 256 →
      specNttLayer 3 (specNttLayer 2 (specNttLayer 1 (specNttLayer 0 g0))) j % 3329 =
        (16 * g4 j) % 3329 := by
    intro j hj
    rw [specNttLayer_congr_mod 3 h2 (by omega) j hj, specNttLayer_scale]
    rw [mul_mod_congr rfl (specNttLayer_specInvNttLayer 3 (by omega) g4 j hj), ← Int.mul_assoc]; rfl
  have h4 : ∀ j, j < 256 →
      specNttLayer 4 (specNttLayer 3 (specNttLayer 2 (specNttLayer 1 (specNttLayer 0 g0)))) j % 3329 =
        (32 * g5 j) % 3329 := by
    intro j hj
    rw [specNttLayer_congr_mod 4 h3 (by omega) j hj, specNttLayer_scale]
    rw [mul_mod_congr rfl (specNttLayer_specInvNttLayer 4 (by omega) g5 j hj), ← Int.mul_assoc]; rfl
  have h5 : ∀ j, j < 256 →
      specNttLayer 5 (specNttLayer 4 (specNttLayer 3 (specNttLayer 2 (specNttLayer 1
        (specNttLayer 0 g0))))) j % 3329 = (64 * g6 j) % 3329 := by
    intro j hj
    rw [specNttLayer_congr_mod 5 h4 (by omega) j hj, specNttLayer_scale]
    rw [mul_mod_congr rfl (specNttLayer_specInvNttLayer 5 (by omega) g6 j hj), ← Int.mul_assoc]; rfl
  have h6 : ∀ j, j < 256 → specNttStage 7 (specInvNttLayers 7 f) j % 3329 = (128 * f j) % 3329 := by
    intro j hj
    change specNttLayer 6 (specNttLayer 5 (specNttLayer 4 (specNttLayer 3
      (specNttLayer 2 (specNttLayer 1 (specNttLayer 0 g0)))))) j % 3329 = _
    rw [specNttLayer_congr_mod 6 h5 (by omega) j hj, specNttLayer_scale]
    rw [mul_mod_congr rfl (specNttLayer_specInvNttLayer 6 (by omega) f j hj), ← Int.mul_assoc]; rfl
  unfold specNtt
  have hdrop := hstage_congr 7 (by omega) (specInvNtt f) (fun j => 3303 * specInvNttLayers 7 f j)
    (fun j _ => by unfold specInvNtt; exact Int.emod_emod _ _) i hi
  rw [hdrop, hstage_scale, mul_mod_congr rfl (h6 i hi), ← Int.mul_assoc, Int.mul_emod,
    show (3303 * 128 : Int) % 3329 = 1 from by decide, Int.one_mul, Int.emod_emod]

/-! ### Exact Convolution Theorem (`InvNTT(MultiplyNTTs(NTT(f), NTT(g))) = PolyMulNegacyclic(f, g)`) -/

private theorem negacyclic_eval_even (f g : Nat → Int) (gamma : Int)
    (hg : gamma ^ 128 % 3329 = (-1 : Int) % 3329) :
    sumRange 128 (fun m => polyMulNegacyclic f g (2 * m) * gamma ^ m) % 3329 =
      (sumRange 128 (fun u => f (2 * u) * gamma ^ u) *
          sumRange 128 (fun v => g (2 * v) * gamma ^ v) +
        sumRange 128 (fun u => f (2 * u + 1) * gamma ^ u) *
          sumRange 128 (fun v => g (2 * v + 1) * gamma ^ v) * gamma) % 3329 := by
  have hpush :
      sumRange 128 (fun m => polyMulNegacyclic f g (2 * m) * gamma ^ m) =
      sumRange 256 (fun u => sumRange 256 (fun v =>
        sumRange 128 (fun m =>
          (if u + v = 2 * m then f u * g v
           else if u + v = 2 * m + 256 then -(f u * g v)
           else 0) * gamma ^ m))) := by
    have h1 :
        sumRange 128 (fun m => polyMulNegacyclic f g (2 * m) * gamma ^ m) =
        sumRange 128 (fun m => sumRange 256 (fun u => sumRange 256 (fun v =>
          (if u + v = 2 * m then f u * g v
           else if u + v = 2 * m + 256 then -(f u * g v)
           else 0) * gamma ^ m))) := by
      apply sumRange_congr
      intro m _
      unfold polyMulNegacyclic
      rw [← sumRange_mul_right]
      apply sumRange_congr
      intro u _
      rw [← sumRange_mul_right]
    rw [h1, sumRange_swap]
    apply sumRange_congr
    intro u _
    rw [sumRange_swap]
  rw [hpush]
  have hinner : ∀ u v, u < 256 → v < 256 →
      sumRange 128 (fun m =>
        (if u + v = 2 * m then f u * g v
         else if u + v = 2 * m + 256 then -(f u * g v)
         else 0) * gamma ^ m) % 3329 =
      (if (u + v) % 2 = 0 then f u * g v * gamma ^ ((u + v) / 2) else 0) % 3329 := by
    intro u v hu hv
    by_cases heven : (u + v) % 2 = 0
    · rw [if_pos heven]
      by_cases hlt : u + v < 256
      · have hrew :
            sumRange 128 (fun m =>
              (if u + v = 2 * m then f u * g v
               else if u + v = 2 * m + 256 then -(f u * g v)
               else 0) * gamma ^ m) =
            sumRange 128 (fun m => if m = (u + v) / 2 then f u * g v * gamma ^ m else 0) := by
          apply sumRange_congr
          intro m _
          by_cases hm : m = (u + v) / 2
          · rw [if_pos (by omega : u + v = 2 * m), if_pos hm]
          · rw [if_neg (by omega : u + v ≠ 2 * m), if_neg (by omega : u + v ≠ 2 * m + 256),
              Int.zero_mul, if_neg hm]
        rw [hrew, sumRange_ite_eq, if_pos (by omega : (u + v) / 2 < 128)]
      · have hrew :
            sumRange 128 (fun m =>
              (if u + v = 2 * m then f u * g v
               else if u + v = 2 * m + 256 then -(f u * g v)
               else 0) * gamma ^ m) =
            sumRange 128 (fun m =>
              if m = (u + v - 256) / 2 then -(f u * g v) * gamma ^ m else 0) := by
          apply sumRange_congr
          intro m _
          by_cases hm : m = (u + v - 256) / 2
          · rw [if_neg (by omega : u + v ≠ 2 * m), if_pos (by omega : u + v = 2 * m + 256),
              if_pos hm]
          · rw [if_neg (by omega : u + v ≠ 2 * m), if_neg (by omega : u + v ≠ 2 * m + 256),
              Int.zero_mul, if_neg hm]
        rw [hrew, sumRange_ite_eq, if_pos (by omega : (u + v - 256) / 2 < 128)]
        have hpow : gamma ^ ((u + v) / 2) = gamma ^ ((u + v - 256) / 2) * gamma ^ 128 := by
          rw [show (u + v) / 2 = (u + v - 256) / 2 + 128 by omega, Int.pow_add]
        rw [hpow, ← Int.mul_assoc]
        symm
        have hstep := mul_mod_congr (a := f u * g v * gamma ^ ((u + v - 256) / 2)) rfl hg
        rw [hstep, Int.mul_neg, Int.mul_one, Int.neg_mul]
    · rw [if_neg heven]
      have hzero :
          sumRange 128 (fun m =>
            (if u + v = 2 * m then f u * g v
             else if u + v = 2 * m + 256 then -(f u * g v)
             else 0) * gamma ^ m) = sumRange 128 (fun _ => 0) := by
        apply sumRange_congr
        intro m _
        rw [if_neg (by omega : u + v ≠ 2 * m), if_neg (by omega : u + v ≠ 2 * m + 256),
          Int.zero_mul]
      rw [hzero, sumRange_zero]
  have houter :
      sumRange 256 (fun u => sumRange 256 (fun v =>
        sumRange 128 (fun m =>
          (if u + v = 2 * m then f u * g v
           else if u + v = 2 * m + 256 then -(f u * g v)
           else 0) * gamma ^ m))) % 3329 =
      sumRange 256 (fun u => sumRange 256 (fun v =>
        if (u + v) % 2 = 0 then f u * g v * gamma ^ ((u + v) / 2) else 0)) % 3329 := by
    apply sumRange_congr_mod
    intro u hu
    apply sumRange_congr_mod
    intro v hv
    exact hinner u v hu hv
  rw [houter]
  have h256 : (256 : Nat) = 2 * 128 := rfl
  rw [h256, sumRange_even_odd]
  have heven_u :
      sumRange 128 (fun u => sumRange (2 * 128) (fun v =>
        if (2 * u + v) % 2 = 0 then f (2 * u) * g v * gamma ^ ((2 * u + v) / 2) else 0)) =
      sumRange 128 (fun u => f (2 * u) * gamma ^ u) *
        sumRange 128 (fun v => g (2 * v) * gamma ^ v) := by
    rw [← sumRange_mul_right]
    apply sumRange_congr
    intro u _
    rw [sumRange_even_odd]
    have hodd_v :
        sumRange 128 (fun v =>
          if (2 * u + (2 * v + 1)) % 2 = 0 then
            f (2 * u) * g (2 * v + 1) * gamma ^ ((2 * u + (2 * v + 1)) / 2)
          else 0) = 0 := by
      have h0 : sumRange 128 (fun v =>
          if (2 * u + (2 * v + 1)) % 2 = 0 then
            f (2 * u) * g (2 * v + 1) * gamma ^ ((2 * u + (2 * v + 1)) / 2)
          else 0) = sumRange 128 (fun _ => 0) :=
        sumRange_congr fun v _ => if_neg (by omega)
      rw [h0, sumRange_zero]
    rw [hodd_v, Int.add_zero, ← sumRange_mul_left]
    apply sumRange_congr
    intro v _
    rw [if_pos (by omega : (2 * u + 2 * v) % 2 = 0),
      show (2 * u + 2 * v) / 2 = u + v by omega, Int.pow_add]
    rw [Int.mul_assoc (f (2 * u)) (g (2 * v)), ← Int.mul_assoc (g (2 * v)),
      Int.mul_comm (g (2 * v)) (gamma ^ u), Int.mul_assoc (gamma ^ u),
      ← Int.mul_assoc (f (2 * u))]
  have hodd_u :
      sumRange 128 (fun u => sumRange (2 * 128) (fun v =>
        if (2 * u + 1 + v) % 2 = 0 then
          f (2 * u + 1) * g v * gamma ^ ((2 * u + 1 + v) / 2)
        else 0)) =
      sumRange 128 (fun u => f (2 * u + 1) * gamma ^ u) *
        sumRange 128 (fun v => g (2 * v + 1) * gamma ^ v) * gamma := by
    rw [Int.mul_assoc, ← sumRange_mul_right]
    apply sumRange_congr
    intro u _
    rw [sumRange_even_odd]
    have heven_v :
        sumRange 128 (fun v =>
          if (2 * u + 1 + 2 * v) % 2 = 0 then
            f (2 * u + 1) * g (2 * v) * gamma ^ ((2 * u + 1 + 2 * v) / 2)
          else 0) = 0 := by
      have h0 : sumRange 128 (fun v =>
          if (2 * u + 1 + 2 * v) % 2 = 0 then
            f (2 * u + 1) * g (2 * v) * gamma ^ ((2 * u + 1 + 2 * v) / 2)
          else 0) = sumRange 128 (fun _ => 0) :=
        sumRange_congr fun v _ => if_neg (by omega)
      rw [h0, sumRange_zero]
    rw [heven_v, Int.zero_add, ← sumRange_mul_right, ← sumRange_mul_left]
    apply sumRange_congr
    intro v _
    rw [if_pos (by omega : (2 * u + 1 + (2 * v + 1)) % 2 = 0),
      show (2 * u + 1 + (2 * v + 1)) / 2 = (u + v) + 1 by omega, Int.pow_succ, Int.pow_add]
    rw [Int.mul_assoc (f (2 * u + 1)) (g (2 * v + 1)),
      ← Int.mul_assoc (g (2 * v + 1)) (gamma ^ u * gamma ^ v),
      ← Int.mul_assoc (g (2 * v + 1)) (gamma ^ u),
      Int.mul_comm (g (2 * v + 1)) (gamma ^ u),
      Int.mul_assoc (gamma ^ u), Int.mul_assoc (gamma ^ u),
      ← Int.mul_assoc (f (2 * u + 1))]
  rw [heven_u, hodd_u]

private theorem negacyclic_eval_odd (f g : Nat → Int) (gamma : Int)
    (hg : gamma ^ 128 % 3329 = (-1 : Int) % 3329) :
    sumRange 128 (fun m => polyMulNegacyclic f g (2 * m + 1) * gamma ^ m) % 3329 =
      (sumRange 128 (fun u => f (2 * u) * gamma ^ u) *
          sumRange 128 (fun v => g (2 * v + 1) * gamma ^ v) +
        sumRange 128 (fun u => f (2 * u + 1) * gamma ^ u) *
          sumRange 128 (fun v => g (2 * v) * gamma ^ v)) % 3329 := by
  have hpush :
      sumRange 128 (fun m => polyMulNegacyclic f g (2 * m + 1) * gamma ^ m) =
      sumRange 256 (fun u => sumRange 256 (fun v =>
        sumRange 128 (fun m =>
          (if u + v = 2 * m + 1 then f u * g v
           else if u + v = 2 * m + 1 + 256 then -(f u * g v)
           else 0) * gamma ^ m))) := by
    have h1 :
        sumRange 128 (fun m => polyMulNegacyclic f g (2 * m + 1) * gamma ^ m) =
        sumRange 128 (fun m => sumRange 256 (fun u => sumRange 256 (fun v =>
          (if u + v = 2 * m + 1 then f u * g v
           else if u + v = 2 * m + 1 + 256 then -(f u * g v)
           else 0) * gamma ^ m))) := by
      apply sumRange_congr
      intro m _
      unfold polyMulNegacyclic
      rw [← sumRange_mul_right]
      apply sumRange_congr
      intro u _
      rw [← sumRange_mul_right]
    rw [h1, sumRange_swap]
    apply sumRange_congr
    intro u _
    rw [sumRange_swap]
  rw [hpush]
  have hinner : ∀ u v, u < 256 → v < 256 →
      sumRange 128 (fun m =>
        (if u + v = 2 * m + 1 then f u * g v
         else if u + v = 2 * m + 1 + 256 then -(f u * g v)
         else 0) * gamma ^ m) % 3329 =
      (if (u + v) % 2 = 1 then f u * g v * gamma ^ ((u + v) / 2) else 0) % 3329 := by
    intro u v hu hv
    by_cases hodd : (u + v) % 2 = 1
    · rw [if_pos hodd]
      by_cases hlt : u + v < 256
      · have hrew :
            sumRange 128 (fun m =>
              (if u + v = 2 * m + 1 then f u * g v
               else if u + v = 2 * m + 1 + 256 then -(f u * g v)
               else 0) * gamma ^ m) =
            sumRange 128 (fun m => if m = (u + v) / 2 then f u * g v * gamma ^ m else 0) := by
          apply sumRange_congr
          intro m _
          by_cases hm : m = (u + v) / 2
          · rw [if_pos (by omega : u + v = 2 * m + 1), if_pos hm]
          · rw [if_neg (by omega : u + v ≠ 2 * m + 1), if_neg (by omega : u + v ≠ 2 * m + 1 + 256),
              Int.zero_mul, if_neg hm]
        rw [hrew, sumRange_ite_eq, if_pos (by omega : (u + v) / 2 < 128)]
      · have hrew :
            sumRange 128 (fun m =>
              (if u + v = 2 * m + 1 then f u * g v
               else if u + v = 2 * m + 1 + 256 then -(f u * g v)
               else 0) * gamma ^ m) =
            sumRange 128 (fun m =>
              if m = (u + v - 256) / 2 then -(f u * g v) * gamma ^ m else 0) := by
          apply sumRange_congr
          intro m _
          by_cases hm : m = (u + v - 256) / 2
          · rw [if_neg (by omega : u + v ≠ 2 * m + 1),
              if_pos (by omega : u + v = 2 * m + 1 + 256), if_pos hm]
          · rw [if_neg (by omega : u + v ≠ 2 * m + 1),
              if_neg (by omega : u + v ≠ 2 * m + 1 + 256), Int.zero_mul, if_neg hm]
        rw [hrew, sumRange_ite_eq, if_pos (by omega : (u + v - 256) / 2 < 128)]
        have hpow : gamma ^ ((u + v) / 2) = gamma ^ ((u + v - 256) / 2) * gamma ^ 128 := by
          rw [show (u + v) / 2 = (u + v - 256) / 2 + 128 by omega, Int.pow_add]
        rw [hpow, ← Int.mul_assoc]
        symm
        have hstep := mul_mod_congr (a := f u * g v * gamma ^ ((u + v - 256) / 2)) rfl hg
        rw [hstep, Int.mul_neg, Int.mul_one, Int.neg_mul]
    · rw [if_neg hodd]
      have hzero :
          sumRange 128 (fun m =>
            (if u + v = 2 * m + 1 then f u * g v
             else if u + v = 2 * m + 1 + 256 then -(f u * g v)
             else 0) * gamma ^ m) = sumRange 128 (fun _ => 0) := by
        apply sumRange_congr
        intro m _
        rw [if_neg (by omega : u + v ≠ 2 * m + 1),
          if_neg (by omega : u + v ≠ 2 * m + 1 + 256), Int.zero_mul]
      rw [hzero, sumRange_zero]
  have houter :
      sumRange 256 (fun u => sumRange 256 (fun v =>
        sumRange 128 (fun m =>
          (if u + v = 2 * m + 1 then f u * g v
           else if u + v = 2 * m + 1 + 256 then -(f u * g v)
           else 0) * gamma ^ m))) % 3329 =
      sumRange 256 (fun u => sumRange 256 (fun v =>
        if (u + v) % 2 = 1 then f u * g v * gamma ^ ((u + v) / 2) else 0)) % 3329 := by
    apply sumRange_congr_mod
    intro u hu
    apply sumRange_congr_mod
    intro v hv
    exact hinner u v hu hv
  rw [houter]
  have h256 : (256 : Nat) = 2 * 128 := rfl
  rw [h256, sumRange_even_odd]
  have heven_u :
      sumRange 128 (fun u => sumRange (2 * 128) (fun v =>
        if (2 * u + v) % 2 = 1 then f (2 * u) * g v * gamma ^ ((2 * u + v) / 2) else 0)) =
      sumRange 128 (fun u => f (2 * u) * gamma ^ u) *
        sumRange 128 (fun v => g (2 * v + 1) * gamma ^ v) := by
    rw [← sumRange_mul_right]
    apply sumRange_congr
    intro u _
    rw [sumRange_even_odd]
    have heven_v :
        sumRange 128 (fun v =>
          if (2 * u + 2 * v) % 2 = 1 then
            f (2 * u) * g (2 * v) * gamma ^ ((2 * u + 2 * v) / 2)
          else 0) = 0 := by
      have h0 : sumRange 128 (fun v =>
          if (2 * u + 2 * v) % 2 = 1 then
            f (2 * u) * g (2 * v) * gamma ^ ((2 * u + 2 * v) / 2)
          else 0) = sumRange 128 (fun _ => 0) :=
        sumRange_congr fun v _ => if_neg (by omega)
      rw [h0, sumRange_zero]
    rw [heven_v, Int.zero_add, ← sumRange_mul_left]
    apply sumRange_congr
    intro v _
    rw [if_pos (by omega : (2 * u + (2 * v + 1)) % 2 = 1),
      show (2 * u + (2 * v + 1)) / 2 = u + v by omega, Int.pow_add]
    rw [Int.mul_assoc (f (2 * u)) (g (2 * v + 1)), ← Int.mul_assoc (g (2 * v + 1)),
      Int.mul_comm (g (2 * v + 1)) (gamma ^ u), Int.mul_assoc (gamma ^ u),
      ← Int.mul_assoc (f (2 * u))]
  have hodd_u :
      sumRange 128 (fun u => sumRange (2 * 128) (fun v =>
        if (2 * u + 1 + v) % 2 = 1 then
          f (2 * u + 1) * g v * gamma ^ ((2 * u + 1 + v) / 2)
        else 0)) =
      sumRange 128 (fun u => f (2 * u + 1) * gamma ^ u) *
        sumRange 128 (fun v => g (2 * v) * gamma ^ v) := by
    rw [← sumRange_mul_right]
    apply sumRange_congr
    intro u _
    rw [sumRange_even_odd]
    have hodd_v :
        sumRange 128 (fun v =>
          if (2 * u + 1 + (2 * v + 1)) % 2 = 1 then
            f (2 * u + 1) * g (2 * v + 1) * gamma ^ ((2 * u + 1 + (2 * v + 1)) / 2)
          else 0) = 0 := by
      have h0 : sumRange 128 (fun v =>
          if (2 * u + 1 + (2 * v + 1)) % 2 = 1 then
            f (2 * u + 1) * g (2 * v + 1) * gamma ^ ((2 * u + 1 + (2 * v + 1)) / 2)
          else 0) = sumRange 128 (fun _ => 0) :=
        sumRange_congr fun v _ => if_neg (by omega)
      rw [h0, sumRange_zero]
    rw [hodd_v, Int.add_zero, ← sumRange_mul_left]
    apply sumRange_congr
    intro v _
    rw [if_pos (by omega : (2 * u + 1 + 2 * v) % 2 = 1),
      show (2 * u + 1 + 2 * v) / 2 = u + v by omega, Int.pow_add]
    rw [Int.mul_assoc (f (2 * u + 1)) (g (2 * v)), ← Int.mul_assoc (g (2 * v)),
      Int.mul_comm (g (2 * v)) (gamma ^ u), Int.mul_assoc (gamma ^ u),
      ← Int.mul_assoc (f (2 * u + 1))]
  rw [heven_u, hodd_u]

/-- **Theorem 14 (NTT ring homomorphism theorem).**
`NTT` maps negacyclic polynomial multiplication in `Z_q[X] / (X^256 + 1)` to
`MultiplyNTTs` in `∏_{i<128} Z_q[X] / (X^2 - γ_i)`. -/
theorem specNtt_polyMulNegacyclic (f g : Nat → Int) (idx : Nat) (hidx : idx < 256) :
    specNtt (polyMulNegacyclic f g) idx =
      specMultiplyNtts (specNtt f) (specNtt g) idx := by
  let i : Fin 128 := ⟨idx / 2, by omega⟩
  let gamma := modPow ZETA (2 * bitrev7 i.val + 1)
  have hg128 : gamma ^ 128 % 3329 = (-1 : Int) % 3329 := by
    have h1 := (rustGamma_conforms i).1
    have h2 := (rustGamma_conforms i).2.2
    rw [show gamma = ((rustGamma i.val).toNat : Int) from h1.symm, ← modPow_eq_pow_mod, h2]
    decide
  obtain ⟨hf0, hf1⟩ := specNtt_eval_formula f i
  obtain ⟨hg0, hg1⟩ := specNtt_eval_formula g i
  obtain ⟨hfg0, hfg1⟩ := specNtt_eval_formula (polyMulNegacyclic f g) i
  unfold specMultiplyNtts
  dsimp only
  by_cases hpar : idx % 2 = 0
  · rw [if_pos hpar]
    have hidx_eq : idx = 2 * i.val := by change idx = 2 * (idx / 2); omega
    rw [hidx_eq, hfg0, negacyclic_eval_even f g gamma hg128]
    rw [show 2 * i.val / 2 = i.val by omega]
    change _ = (specNtt f (2 * i.val) * specNtt g (2 * i.val) +
        specNtt f (2 * i.val + 1) * specNtt g (2 * i.val + 1) * gamma) % 3329
    rw [hf0, hf1, hg0, hg1]
    exact add_mod_congr
      (mul_mod_congr (Int.emod_emod _ _).symm (Int.emod_emod _ _).symm)
      (mul_mod_congr (mul_mod_congr (Int.emod_emod _ _).symm (Int.emod_emod _ _).symm) rfl)
  · rw [if_neg hpar]
    have hidx_eq : idx = 2 * i.val + 1 := by change idx = 2 * (idx / 2) + 1; omega
    rw [hidx_eq, hfg1, negacyclic_eval_odd f g gamma hg128]
    rw [show (2 * i.val + 1) / 2 = i.val by omega]
    change _ = (specNtt f (2 * i.val) * specNtt g (2 * i.val + 1) +
        specNtt f (2 * i.val + 1) * specNtt g (2 * i.val)) % 3329
    rw [hf0, hf1, hg0, hg1]
    exact add_mod_congr
      (mul_mod_congr (Int.emod_emod _ _).symm (Int.emod_emod _ _).symm)
      (mul_mod_congr (Int.emod_emod _ _).symm (Int.emod_emod _ _).symm)

/-- **Theorem 15 (Algebraic NTT Convolution Theorem).**
For all polynomials `f, g` and all `idx < 256`:
`InvNTT(MultiplyNTTs(NTT(f), NTT(g)))[idx] = PolyMulNegacyclic(f, g)[idx] mod 3329`. -/
theorem spec_ntt_convolution (f g : Nat → Int) (idx : Nat) (hidx : idx < 256) :
    specInvNtt (specMultiplyNtts (specNtt f) (specNtt g)) idx =
      polyMulNegacyclic f g idx % q := by
  have heq : ∀ j, j < 256 →
      specMultiplyNtts (specNtt f) (specNtt g) j % 3329 =
        specNtt (polyMulNegacyclic f g) j % 3329 := by
    intro j hj
    rw [specNtt_polyMulNegacyclic f g j hj]
  have hinv : specInvNtt (specMultiplyNtts (specNtt f) (specNtt g)) idx =
      specInvNtt (specNtt (polyMulNegacyclic f g)) idx := by
    unfold specInvNtt
    exact mul_mod_congr rfl (specInvNttLayers_congr_mod 7 (by omega) heq idx hidx)
  rw [hinv, specInvNtt_specNtt _ idx hidx]

/-! ## Section 4: Exact Rust `montgomery.rs` Loop Models & Refinement Bridge -/

/-- One block update of `ntt_layer` (`ml-kem/src/algebra/montgomery.rs:167-177`). -/
def rustNttBlock (len b k : Nat) (f : Nat → Int) : Nat → Int :=
  let zeta := rustZetas k
  let zetaQinv := rustZetasQinv k
  let start := b * (2 * len)
  fun idx =>
    if start ≤ idx ∧ idx < start + len then
      let t := Rust.fqmulConst (f (idx + len)) zeta zetaQinv
      f idx + t
    else if start + len ≤ idx ∧ idx < start + 2 * len then
      let t := Rust.fqmulConst (f idx) zeta zetaQinv
      f (idx - len) - t
    else
      f idx

/-- Imperative block loop of `ntt_layer<LEN, ITERATIONS>` (`montgomery.rs:166-178`). -/
def rustNttLayerAux (len : Nat) : Nat → Nat → (Nat → Int) → Nat → (Nat → Int) × Nat
  | 0, _, f, k => (f, k)
  | rem + 1, b, f, k =>
      rustNttLayerAux len rem (b + 1) (rustNttBlock len b k f) (k + 1)

/-- Full `ntt_layer<LEN, ITERATIONS>(f, k)`. -/
def rustNttLayer (len iter : Nat) (f : Nat → Int) (k : Nat) : (Nat → Int) × Nat :=
  rustNttLayerAux len iter 0 f k

/-- Exact translation of `montgomery::ntt` (`ml-kem/src/algebra/montgomery.rs:181-197`). -/
def rustNtt (input : Fin 256 → UInt16) : Fin 256 → UInt16 :=
  let f0 : Nat → Int := fun i => if h : i < 256 then Rust.signed (input ⟨i, h⟩) else 0
  let (f1, k1) := rustNttLayer 128 1 f0 1
  let (f2, k2) := rustNttLayer 64 2 f1 k1
  let (f3, k3) := rustNttLayer 32 4 f2 k2
  let (f4, k4) := rustNttLayer 16 8 f3 k3
  let (f5, k5) := rustNttLayer 8 16 f4 k4
  let (f6, k6) := rustNttLayer 4 32 f5 k5
  let (f7, _k7) := rustNttLayer 2 64 f6 k6
  fun i => UInt16.ofNat (Rust.canonicalize (Rust.barrettReduce16 (f7 i.val)))

/-- One block update of `ntt_inverse_layer` (`montgomery.rs:202-212`). -/
def rustInvNttBlock (len b k : Nat) (f : Nat → Int) : Nat → Int :=
  let zeta := rustZetas k
  let zetaQinv := rustZetasQinv k
  let start := b * (2 * len)
  fun idx =>
    if start ≤ idx ∧ idx < start + len then
      Rust.barrettReduce16 (f idx + f (idx + len))
    else if start + len ≤ idx ∧ idx < start + 2 * len then
      Rust.fqmulConst (f idx - f (idx - len)) zeta zetaQinv
    else
      f idx

/-- Imperative block loop of `ntt_inverse_layer<LEN, ITERATIONS>` (`montgomery.rs:201-213`). -/
def rustInvNttLayerAux (len : Nat) : Nat → Nat → (Nat → Int) → Nat → (Nat → Int) × Nat
  | 0, _, f, k => (f, k)
  | rem + 1, b, f, k =>
      rustInvNttLayerAux len rem (b + 1) (rustInvNttBlock len b k f) (k - 1)

/-- Full `ntt_inverse_layer<LEN, ITERATIONS>(f, k)`. -/
def rustInvNttLayer (len iter : Nat) (f : Nat → Int) (k : Nat) : (Nat → Int) × Nat :=
  rustInvNttLayerAux len iter 0 f k

/-- Exact translation of `montgomery::ntt_inverse` (`montgomery.rs:216-233`). -/
def rustInvNtt (input : Fin 256 → UInt16) : Fin 256 → UInt16 :=
  let f0 : Nat → Int := fun i => if h : i < 256 then Rust.signed (input ⟨i, h⟩) else 0
  let (f1, k1) := rustInvNttLayer 2 64 f0 127
  let (f2, k2) := rustInvNttLayer 4 32 f1 k1
  let (f3, k3) := rustInvNttLayer 8 16 f2 k2
  let (f4, k4) := rustInvNttLayer 16 8 f3 k3
  let (f5, k5) := rustInvNttLayer 32 4 f4 k4
  let (f6, k6) := rustInvNttLayer 64 2 f5 k5
  let (f7, _k7) := rustInvNttLayer 128 1 f6 k6
  let scQinv := Rust.qinvMultiple rustInvNttScale
  fun i => UInt16.ofNat (Rust.canonicalize (Rust.fqmulConst (f7 i.val) rustInvNttScale scQinv))

/-- Exact translation of `PreparedNtt` (`montgomery.rs:238-261`). -/
structure RustPreparedNtt where
  b0 : Nat → Int
  b1 : Nat → Int
  b1Gamma : Nat → Int

def RustPreparedNtt.new (b : Fin 256 → UInt16) : RustPreparedNtt :=
  let r2Qinv := Rust.qinvMultiple rustR2
  { b0 := fun i =>
      if h : 2 * i < 256 then
        Rust.fqmulConst (Rust.signed (b ⟨2 * i, h⟩)) rustR2 r2Qinv
      else 0
    b1 := fun i =>
      if h : 2 * i + 1 < 256 then
        Rust.fqmulConst (Rust.signed (b ⟨2 * i + 1, h⟩)) rustR2 r2Qinv
      else 0
    b1Gamma := fun i =>
      if h : 2 * i + 1 < 256 then
        Rust.fqmulConst (Rust.signed (b ⟨2 * i + 1, h⟩)) (rustGammasR2 i) (rustGammasR2Qinv i)
      else 0 }

/-- Exact translation of `MultiplyNtt::multiply_ntt` via `PreparedNtt` and `accumulate`
(`ml-kem/src/algebra.rs:218-223`, `montgomery.rs:279-300`). -/
def rustMultiplyNtt (a b : Fin 256 → UInt16) : Fin 256 → UInt16 :=
  let pb := RustPreparedNtt.new b
  fun idx =>
    let i := idx.val / 2
    let a0 : Int := (a ⟨2 * i, by omega⟩).toNat
    let a1 : Int := (a ⟨2 * i + 1, by omega⟩).toNat
    if idx.val % 2 = 0 then
      let c0 := a0 * pb.b0 i + a1 * pb.b1Gamma i
      UInt16.ofNat (Rust.canonicalize (Rust.montgomeryReduce c0))
    else
      let c1 := a0 * pb.b1 i + a1 * pb.b0 i
      UInt16.ofNat (Rust.canonicalize (Rust.montgomeryReduce c1))

/-- Canonicality predicate on a Rust `Array<Elem, U256>`: every lane is `< 3329`. -/
def isCanonicalPoly (f : Fin 256 → UInt16) : Prop :=
  ∀ i : Fin 256, (f i).toNat < Spec.q

/-- Lift a Rust `Fin 256 → UInt16` polynomial to `Nat → Int`. -/
def liftPoly (f : Fin 256 → UInt16) (i : Nat) : Int :=
  if h : i < 256 then ((f ⟨i, h⟩).toNat : Int) else 0

/-! ### Bridging Lemmas: Montgomery Primitives ↔ Exact `mod 3329` Arithmetic -/

private theorem fqmulConst_mod_q {a b c : Int}
    (ha : Proofs.isI16 a) (hb : -1664 ≤ b ∧ b ≤ 1664)
    (hbc : b % 3329 = (c * 2 ^ 16) % 3329) :
    Rust.fqmulConst a b (Rust.qinvMultiple b) % 3329 = (a * c) % 3329 := by
  obtain ⟨hfq, _, _, _, _⟩ := Proofs.fqmulConst_correct a b ha hb
  have hab : (a * b).natAbs ≤ 32768 * 1664 :=
    Proofs.abs_mul_le (by unfold Proofs.isI16 at ha; omega) (by omega)
  obtain ⟨_, _, _, _, hmont⟩ := Proofs.montgomeryReduce_correct (a * b) (by omega)
  rw [hfq]
  apply cancel_pow2_16_mod
  have h1 : (Rust.montgomeryReduce (a * b) * 2 ^ 16) % 3329 = (a * b) % 3329 := by
    have hadd := Int.add_mul_emod_self_right
      (Rust.montgomeryReduce (a * b) * 2 ^ 16)
      (Rust.wrap16 (Rust.wrap16 (a * b) * Rust.QINV)) 3329
    unfold Rust.QI at hmont
    rw [← hmont] at hadd
    exact hadd.symm
  rw [h1, mul_mod_congr rfl hbc, ← Int.mul_assoc]

private theorem montgomeryReduce_mod_q {a c : Int}
    (ha : -(3329 * 2 ^ 15) < a ∧ a < 3329 * 2 ^ 15)
    (hac : a % 3329 = (c * 2 ^ 16) % 3329) :
    Rust.montgomeryReduce a % 3329 = c % 3329 := by
  obtain ⟨_, _, _, _, hmont⟩ := Proofs.montgomeryReduce_correct a ha
  apply cancel_pow2_16_mod
  have h1 : (Rust.montgomeryReduce a * 2 ^ 16) % 3329 = a % 3329 := by
    have hadd := Int.add_mul_emod_self_right
      (Rust.montgomeryReduce a * 2 ^ 16)
      (Rust.wrap16 (Rust.wrap16 a * Rust.QINV)) 3329
    unfold Rust.QI at hmont
    rw [← hmont] at hadd
    exact hadd.symm
  rw [h1, hac]

private theorem barrettReduce16_mod_q {a : Int} (ha : Proofs.isI16 a) :
    Rust.barrettReduce16 a % 3329 = a % 3329 := by
  obtain ⟨_, _, hmod, _, _⟩ := Proofs.barrettReduce16_correct a ha
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod

private theorem canonicalize_eq_mod_q {f : Int} (hf : -3329 ≤ f ∧ f < 3329) :
    (Rust.canonicalize f : Int) = f % 3329 ∧ Rust.canonicalize f < 3329 := by
  obtain ⟨hlt, hmod⟩ := Proofs.canonicalize_correct f hf
  unfold Spec.q at hlt
  have hcm : (Rust.canonicalize f : Int) % 3329 = f % 3329 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod
  have hsmall : (Rust.canonicalize f : Int) % 3329 = (Rust.canonicalize f : Int) := by omega
  rw [hsmall] at hcm
  exact ⟨hcm, hlt⟩

private theorem rustNttLayerAux_spec (len rem b0 k0 : Nat) (hlen : 0 < len) (f : Nat → Int) :
    let res := rustNttLayerAux len rem b0 f k0
    res.2 = k0 + rem ∧
    ∀ idx,
      res.1 idx =
        if b0 * (2 * len) ≤ idx ∧ idx < (b0 + rem) * (2 * len) then
          let b := idx / (2 * len)
          let off := idx % (2 * len)
          let k := k0 + (b - b0)
          let zeta := rustZetas k
          let zetaQinv := rustZetasQinv k
          if off < len then
            f idx + Rust.fqmulConst (f (idx + len)) zeta zetaQinv
          else
            f (idx - len) - Rust.fqmulConst (f idx) zeta zetaQinv
        else
          f idx := by
  induction rem generalizing b0 k0 f with
  | zero =>
    refine ⟨by simp [rustNttLayerAux], fun idx => ?_⟩
    simp only [rustNttLayerAux, Nat.add_zero]
    rw [if_neg (by omega)]
  | succ r ih =>
    have hrec := ih (b0 + 1) (k0 + 1) (rustNttBlock len b0 k0 f)
    refine ⟨by simp only [rustNttLayerAux]; omega, fun idx => ?_⟩
    simp only [rustNttLayerAux]
    rw [hrec.2 idx]
    have hstep_b0 : (b0 + 1) * (2 * len) = b0 * (2 * len) + 2 * len := by
      rw [Nat.add_mul, Nat.one_mul]
    have hstep_end : (b0 + 1 + r) * (2 * len) = (b0 + (r + 1)) * (2 * len) := by
      congr 1; omega
    by_cases hcur : b0 * (2 * len) ≤ idx ∧ idx < (b0 + 1) * (2 * len)
    · have hnotlater : ¬ ((b0 + 1) * (2 * len) ≤ idx ∧ idx < (b0 + 1 + r) * (2 * len)) := by
        omega
      have hin : b0 * (2 * len) ≤ idx ∧ idx < (b0 + (r + 1)) * (2 * len) := by
        have : (b0 + 1) * (2 * len) ≤ (b0 + (r + 1)) * (2 * len) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [if_neg hnotlater, if_pos hin]
      have hdiv : idx / (2 * len) = b0 := by
        have h1 : idx / (2 * len) ≥ b0 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hcur.1
        have h2 : idx / (2 * len) < b0 + 1 :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hcur.2
        omega
      have hmod : idx % (2 * len) = idx - b0 * (2 * len) := by
        have hdm : idx / (2 * len) * (2 * len) + idx % (2 * len) = idx := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * len)
        rw [hdiv] at hdm; omega
      rw [hdiv, hmod, Nat.sub_self, Nat.add_zero]
      unfold rustNttBlock
      by_cases hoff : idx - b0 * (2 * len) < len
      · have h1 : b0 * (2 * len) ≤ idx ∧ idx < b0 * (2 * len) + len := by omega
        rw [if_pos h1, if_pos hoff]
      · have h1 : ¬ (b0 * (2 * len) ≤ idx ∧ idx < b0 * (2 * len) + len) := by omega
        have h2 : b0 * (2 * len) + len ≤ idx ∧ idx < b0 * (2 * len) + 2 * len := by omega
        rw [if_neg h1, if_pos h2, if_neg hoff]
    · by_cases hlater : (b0 + 1) * (2 * len) ≤ idx ∧ idx < (b0 + 1 + r) * (2 * len)
      · have hin : b0 * (2 * len) ≤ idx ∧ idx < (b0 + (r + 1)) * (2 * len) := by omega
        rw [if_pos hlater, if_pos hin]
        have hge : b0 + 1 ≤ idx / (2 * len) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hlater.1
        have hk : k0 + 1 + (idx / (2 * len) - (b0 + 1)) = k0 + (idx / (2 * len) - b0) := by omega
        dsimp only
        rw [hk]
        have hnot_blk : ∀ j, (b0 + 1) * (2 * len) ≤ j → rustNttBlock len b0 k0 f j = f j := by
          intro j hj
          unfold rustNttBlock; dsimp only
          rw [if_neg (by omega), if_neg (by omega)]
        have hdm : idx / (2 * len) * (2 * len) + idx % (2 * len) = idx := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * len)
        have hblk_start : (b0 + 1) * (2 * len) ≤ idx / (2 * len) * (2 * len) :=
          Nat.mul_le_mul_right _ hge
        by_cases hoff : idx % (2 * len) < len
        · rw [if_pos hoff, if_pos hoff, hnot_blk idx hlater.1, hnot_blk (idx + len) (by omega)]
        · rw [if_neg hoff, if_neg hoff, hnot_blk idx hlater.1, hnot_blk (idx - len) (by omega)]
      · have hnot_in : ¬ (b0 * (2 * len) ≤ idx ∧ idx < (b0 + (r + 1)) * (2 * len)) := by omega
        rw [if_neg hlater, if_neg hnot_in]
        unfold rustNttBlock; dsimp only
        rw [if_neg (by omega), if_neg (by omega)]

private theorem rustInvNttLayerAux_spec (len rem b0 k0 : Nat) (hlen : 0 < len) (hk0 : rem ≤ k0 + 1)
    (f : Nat → Int) :
    let res := rustInvNttLayerAux len rem b0 f k0
    res.2 = k0 - rem ∧
    ∀ idx,
      res.1 idx =
        if b0 * (2 * len) ≤ idx ∧ idx < (b0 + rem) * (2 * len) then
          let b := idx / (2 * len)
          let off := idx % (2 * len)
          let k := k0 - (b - b0)
          let zeta := rustZetas k
          let zetaQinv := rustZetasQinv k
          if off < len then
            Rust.barrettReduce16 (f idx + f (idx + len))
          else
            Rust.fqmulConst (f idx - f (idx - len)) zeta zetaQinv
        else
          f idx := by
  induction rem generalizing b0 k0 f with
  | zero =>
    refine ⟨by simp [rustInvNttLayerAux], fun idx => ?_⟩
    simp only [rustInvNttLayerAux, Nat.add_zero]
    rw [if_neg (by omega)]
  | succ r ih =>
    have hrec := ih (b0 + 1) (k0 - 1) (by omega) (rustInvNttBlock len b0 k0 f)
    refine ⟨by simp only [rustInvNttLayerAux]; omega, fun idx => ?_⟩
    simp only [rustInvNttLayerAux]
    rw [hrec.2 idx]
    have hstep_b0 : (b0 + 1) * (2 * len) = b0 * (2 * len) + 2 * len := by
      rw [Nat.add_mul, Nat.one_mul]
    have hstep_end : (b0 + 1 + r) * (2 * len) = (b0 + (r + 1)) * (2 * len) := by
      congr 1; omega
    by_cases hcur : b0 * (2 * len) ≤ idx ∧ idx < (b0 + 1) * (2 * len)
    · have hnotlater : ¬ ((b0 + 1) * (2 * len) ≤ idx ∧ idx < (b0 + 1 + r) * (2 * len)) := by
        omega
      have hin : b0 * (2 * len) ≤ idx ∧ idx < (b0 + (r + 1)) * (2 * len) := by
        have : (b0 + 1) * (2 * len) ≤ (b0 + (r + 1)) * (2 * len) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [if_neg hnotlater, if_pos hin]
      have hdiv : idx / (2 * len) = b0 := by
        have h1 : idx / (2 * len) ≥ b0 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hcur.1
        have h2 : idx / (2 * len) < b0 + 1 :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hcur.2
        omega
      have hmod : idx % (2 * len) = idx - b0 * (2 * len) := by
        have hdm : idx / (2 * len) * (2 * len) + idx % (2 * len) = idx := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * len)
        rw [hdiv] at hdm; omega
      rw [hdiv, hmod, Nat.sub_self, Nat.sub_zero]
      unfold rustInvNttBlock
      by_cases hoff : idx - b0 * (2 * len) < len
      · have h1 : b0 * (2 * len) ≤ idx ∧ idx < b0 * (2 * len) + len := by omega
        rw [if_pos h1, if_pos hoff]
      · have h1 : ¬ (b0 * (2 * len) ≤ idx ∧ idx < b0 * (2 * len) + len) := by omega
        have h2 : b0 * (2 * len) + len ≤ idx ∧ idx < b0 * (2 * len) + 2 * len := by omega
        rw [if_neg h1, if_pos h2, if_neg hoff]
    · by_cases hlater : (b0 + 1) * (2 * len) ≤ idx ∧ idx < (b0 + 1 + r) * (2 * len)
      · have hin : b0 * (2 * len) ≤ idx ∧ idx < (b0 + (r + 1)) * (2 * len) := by omega
        rw [if_pos hlater, if_pos hin]
        have hge : b0 + 1 ≤ idx / (2 * len) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hlater.1
        have hk : k0 - 1 - (idx / (2 * len) - (b0 + 1)) = k0 - (idx / (2 * len) - b0) := by omega
        dsimp only
        rw [hk]
        have hnot_blk : ∀ j, (b0 + 1) * (2 * len) ≤ j → rustInvNttBlock len b0 k0 f j = f j := by
          intro j hj
          unfold rustInvNttBlock
          rw [if_neg (by omega), if_neg (by omega)]
        have hdm : idx / (2 * len) * (2 * len) + idx % (2 * len) = idx := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * len)
        have hblk_start : (b0 + 1) * (2 * len) ≤ idx / (2 * len) * (2 * len) :=
          Nat.mul_le_mul_right _ hge
        by_cases hoff : idx % (2 * len) < len
        · rw [if_pos hoff, if_pos hoff, hnot_blk idx hlater.1, hnot_blk (idx + len) (by omega)]
        · rw [if_neg hoff, if_neg hoff, hnot_blk idx hlater.1, hnot_blk (idx - len) (by omega)]
      · have hnot_in : ¬ (b0 * (2 * len) ≤ idx ∧ idx < (b0 + (r + 1)) * (2 * len)) := by omega
        rw [if_neg hlater, if_neg hnot_in]
        unfold rustInvNttBlock
        rw [if_neg (by omega), if_neg (by omega)]

private theorem rustNttLayer_refine (s : Nat) (hs : s < 7)
    (f g : Nat → Int)
    (hbound : ∀ i, i < 256 → -((s + 1 : Nat) * 3329 : Int) < f i ∧ f i < ((s + 1 : Nat) * 3329 : Int))
    (hmod : ∀ i, i < 256 → f i % 3329 = g i % 3329) :
    let res := rustNttLayer (2 ^ (7 - s)) (2 ^ s) f (2 ^ s)
    res.2 = 2 ^ (s + 1) ∧
    (∀ i, i < 256 →
      -((s + 2 : Nat) * 3329 : Int) < res.1 i ∧ res.1 i < ((s + 2 : Nat) * 3329 : Int) ∧
      Proofs.isI16 (res.1 i)) ∧
    (∀ i, i < 256 → res.1 i % 3329 = specNttLayer s g i % 3329) := by
  have hlen_pos : 0 < 2 ^ (7 - s) := Nat.two_pow_pos _
  have h256 := two_mul_pow_7_sub_mul s hs
  obtain ⟨hk, hval⟩ := rustNttLayerAux_spec (2 ^ (7 - s)) (2 ^ s) 0 (2 ^ s) hlen_pos f
  have hk' : 2 ^ s + 2 ^ s = 2 ^ (s + 1) := by rw [Nat.pow_succ]; omega
  refine ⟨by simpa [rustNttLayer, hk'] using hk, ?_, ?_⟩
  · intro i hi
    have hvi := hval i
    simp only [rustNttLayer]
    rw [hvi]
    simp only [Nat.zero_mul, Nat.zero_add, h256, Nat.zero_le, hi, and_self, ite_true, Nat.sub_zero]
    let len := 2 ^ (7 - s)
    let b := i / (2 * len)
    have hb_lt : b < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by omega), h256]; exact hi
    have hk_lt : 2 ^ s + b < 128 := by
      have : 2 ^ (s + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hz := rust_montgomery_tables_conform.2.2.1 ⟨2 ^ s + b, hk_lt⟩
    simp only at hz
    split
    · rename_i hoff
      have hi2 := layer_hi_lt_256 s i hs hi hoff
      obtain ⟨_, h2, _, h4⟩ := Proofs.ntt_butterfly_bound (s + 1) (by omega)
        (f i) (f (i + len)) (rustZetas (2 ^ s + b))
        (hbound i hi) (hbound (i + len) hi2) ⟨hz.1, hz.2.1⟩
      unfold rustZetasQinv
      have hcast : (((s + 1 : Nat) : Int) + 1) * 3329 = ((s + 2 : Nat) : Int) * 3329 := by omega
      exact ⟨by rw [← hcast]; exact h2.1, by rw [← hcast]; exact h2.2, h4⟩
    · rename_i hoff
      have hi1 : i - len < 256 := by omega
      obtain ⟨h1, _, h3, _⟩ := Proofs.ntt_butterfly_bound (s + 1) (by omega)
        (f (i - len)) (f i) (rustZetas (2 ^ s + b))
        (hbound (i - len) hi1) (hbound i hi) ⟨hz.1, hz.2.1⟩
      unfold rustZetasQinv
      have hcast : (((s + 1 : Nat) : Int) + 1) * 3329 = ((s + 2 : Nat) : Int) * 3329 := by omega
      exact ⟨by rw [← hcast]; exact h1.1, by rw [← hcast]; exact h1.2, h3⟩
  · intro i hi
    have hvi := hval i
    simp only [rustNttLayer]
    rw [hvi]
    simp only [Nat.zero_mul, Nat.zero_add, h256, Nat.zero_le, hi, and_self, ite_true, Nat.sub_zero]
    unfold specNttLayer; dsimp only
    let len := 2 ^ (7 - s)
    let b := i / (2 * len)
    have hb_lt : b < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by omega), h256]; exact hi
    have hk_lt : 2 ^ s + b < 128 := by
      have : 2 ^ (s + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hz := rust_montgomery_tables_conform.2.2.1 ⟨2 ^ s + b, hk_lt⟩
    simp only at hz
    have hsi16 : ∀ j, j < 256 → Proofs.isI16 (f j) := by
      intro j hj
      have hb := hbound j hj
      have hsle : ((s + 1 : Nat) : Int) ≤ 7 := by omega
      unfold Proofs.isI16; omega
    split
    · rename_i hoff
      have hi2 := layer_hi_lt_256 s i hs hi hoff
      have hfq := fqmulConst_mod_q (hsi16 (i + len) hi2) ⟨hz.1, hz.2.1⟩ hz.2.2
      unfold rustZetasQinv
      exact add_mod_congr (hmod i hi) (by rw [hfq, Int.mul_comm]; exact mul_mod_congr rfl (hmod _ hi2))
    · rename_i hoff
      have hi1 : i - len < 256 := by omega
      have hfq := fqmulConst_mod_q (hsi16 i hi) ⟨hz.1, hz.2.1⟩ hz.2.2
      unfold rustZetasQinv
      exact sub_mod_congr (hmod _ hi1) (by rw [hfq, Int.mul_comm]; exact mul_mod_congr rfl (hmod i hi))

/-- **Theorem 16 (Exact refinement of Rust `montgomery::ntt`).**
For every canonical Rust input `input : Fin 256 → UInt16`, all 7 NTT layers stay strictly
within `i16` bounds (no overflow), the output is canonical (`< 3329`), and every lane
equals `specNtt (liftPoly input) i`. -/
theorem rustNtt_eq_specNtt (input : Fin 256 → UInt16) (hc : isCanonicalPoly input) :
    isCanonicalPoly (rustNtt input) ∧
    ∀ i : Fin 256, ((rustNtt input i).toNat : Int) = specNtt (liftPoly input) i.val := by
  let f0 : Nat → Int := fun i => if h : i < 256 then Rust.signed (input ⟨i, h⟩) else 0
  have hf0_eq : ∀ i, i < 256 → f0 i = liftPoly input i := by
    intro i hi
    simp only [f0, liftPoly, hi, dite_true]
    exact Proofs.signed_of_canonical (input ⟨i, hi⟩) (hc ⟨i, hi⟩)
  have hf0_bnd : ∀ i, i < 256 → -((0 + 1 : Nat) * 3329 : Int) < f0 i ∧ f0 i < ((0 + 1 : Nat) * 3329 : Int) := by
    intro i hi
    rw [hf0_eq i hi]
    simp only [liftPoly, hi, dite_true]
    have := hc ⟨i, hi⟩; unfold Spec.q at this; omega
  have hf0_mod : ∀ i, i < 256 → f0 i % 3329 = specNttStage 0 (liftPoly input) i % 3329 := by
    intro i hi; rw [hf0_eq i hi]; rfl
  let r1 := rustNttLayer 128 1 f0 1
  let r2 := rustNttLayer 64 2 r1.1 2
  let r3 := rustNttLayer 32 4 r2.1 4
  let r4 := rustNttLayer 16 8 r3.1 8
  let r5 := rustNttLayer 8 16 r4.1 16
  let r6 := rustNttLayer 4 32 r5.1 32
  let r7 := rustNttLayer 2 64 r6.1 64
  obtain ⟨hk1, hb1, hm1⟩ := rustNttLayer_refine 0 (by omega) f0 _ hf0_bnd hf0_mod
  obtain ⟨hk2, hb2, hm2⟩ := rustNttLayer_refine 1 (by omega) r1.1 _ (fun i hi => ⟨(hb1 i hi).1, (hb1 i hi).2.1⟩) hm1
  obtain ⟨hk3, hb3, hm3⟩ := rustNttLayer_refine 2 (by omega) r2.1 _ (fun i hi => ⟨(hb2 i hi).1, (hb2 i hi).2.1⟩) hm2
  obtain ⟨hk4, hb4, hm4⟩ := rustNttLayer_refine 3 (by omega) r3.1 _ (fun i hi => ⟨(hb3 i hi).1, (hb3 i hi).2.1⟩) hm3
  obtain ⟨hk5, hb5, hm5⟩ := rustNttLayer_refine 4 (by omega) r4.1 _ (fun i hi => ⟨(hb4 i hi).1, (hb4 i hi).2.1⟩) hm4
  obtain ⟨hk6, hb6, hm6⟩ := rustNttLayer_refine 5 (by omega) r5.1 _ (fun i hi => ⟨(hb5 i hi).1, (hb5 i hi).2.1⟩) hm5
  obtain ⟨_, hb7, hm7⟩ := rustNttLayer_refine 6 (by omega) r6.1 _ (fun i hi => ⟨(hb6 i hi).1, (hb6 i hi).2.1⟩) hm6
  have hfinal : ∀ i : Fin 256,
      (rustNtt input i).toNat < 3329 ∧
      ((rustNtt input i).toNat : Int) = specNtt (liftPoly input) i.val := by
    intro i
    have h7i := hb7 i.val i.isLt
    have h7m := hm7 i.val i.isLt
    have heq_f7 : rustNtt input i = UInt16.ofNat (Rust.canonicalize (Rust.barrettReduce16 (r7.1 i.val))) := by
      have e1 : (rustNttLayer 128 1 f0 1).2 = 2 := hk1
      have e2 : (rustNttLayer 64 2 r1.1 2).2 = 4 := hk2
      have e3 : (rustNttLayer 32 4 r2.1 4).2 = 8 := hk3
      have e4 : (rustNttLayer 16 8 r3.1 8).2 = 16 := hk4
      have e5 : (rustNttLayer 8 16 r4.1 16).2 = 32 := hk5
      have e6 : (rustNttLayer 4 32 r5.1 32).2 = 64 := hk6
      unfold rustNtt
      dsimp only
      rw [e1, e2, e3, e4, e5, e6]
    rw [heq_f7]
    obtain ⟨hbr1, hbr2, _, _, _⟩ := Proofs.barrettReduce16_correct (r7.1 i.val) h7i.2.2
    obtain ⟨hcan_eq, hcan_lt⟩ := canonicalize_eq_mod_q (by omega : -3329 ≤ Rust.barrettReduce16 (r7.1 i.val) ∧ Rust.barrettReduce16 (r7.1 i.val) < 3329)
    have hu16 : (UInt16.ofNat (Rust.canonicalize (Rust.barrettReduce16 (r7.1 i.val)))).toNat =
        Rust.canonicalize (Rust.barrettReduce16 (r7.1 i.val)) := by
      simp [UInt16.toNat_ofNat']; omega
    rw [hu16]
    refine ⟨hcan_lt, ?_⟩
    rw [hcan_eq, barrettReduce16_mod_q h7i.2.2]
    exact h7m
  exact ⟨fun i => (hfinal i).1, fun i => (hfinal i).2⟩

private theorem rustInvNttLayer_refine (s : Nat) (hs : s < 7)
    (f g : Nat → Int)
    (hbound : ∀ i, i < 256 → -3329 < f i ∧ f i < 3329)
    (hmod : ∀ i, i < 256 → f i % 3329 = g i % 3329) :
    let res := rustInvNttLayer (2 ^ (7 - s)) (2 ^ s) f (2 ^ (s + 1) - 1)
    res.2 = 2 ^ s - 1 ∧
    (∀ i, i < 256 → -3329 < res.1 i ∧ res.1 i < 3329) ∧
    (∀ i, i < 256 → res.1 i % 3329 = specInvNttLayer s g i % 3329) := by
  have hlen_pos : 0 < 2 ^ (7 - s) := Nat.two_pow_pos _
  have h256 := two_mul_pow_7_sub_mul s hs
  have hk_ok : 2 ^ s ≤ (2 ^ (s + 1) - 1) + 1 := by
    have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  obtain ⟨hk, hval⟩ := rustInvNttLayerAux_spec (2 ^ (7 - s)) (2 ^ s) 0 (2 ^ (s + 1) - 1) hlen_pos hk_ok f
  have hk' : 2 ^ (s + 1) - 1 - 2 ^ s = 2 ^ s - 1 := by
    have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  refine ⟨by simpa [rustInvNttLayer, hk'] using hk, ?_, ?_⟩
  · intro i hi
    have hvi := hval i
    simp only [rustInvNttLayer]
    rw [hvi]
    simp only [Nat.zero_mul, Nat.zero_add, h256, Nat.zero_le, hi, and_self, ite_true, Nat.sub_zero]
    let len := 2 ^ (7 - s)
    let b := i / (2 * len)
    have hb_lt : b < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by omega), h256]; exact hi
    have hk_lt : 2 ^ (s + 1) - 1 - b < 128 := by
      have h1 : 2 ^ (s + 1) ≤ 128 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : s + 1 ≤ 7)
      have h2 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
      have h3 : 2 ^ (s + 1) - 1 - b ≤ 2 ^ (s + 1) - 1 := Nat.sub_le _ _
      omega
    have hz := rust_montgomery_tables_conform.2.2.1 ⟨2 ^ (s + 1) - 1 - b, hk_lt⟩
    simp only at hz
    split
    · rename_i hoff
      have hi2 := layer_hi_lt_256 s i hs hi hoff
      obtain ⟨_, _, h1, _⟩ := Proofs.invntt_butterfly_bound (f i) (f (i + len))
        (rustZetas (2 ^ (s + 1) - 1 - b)) (hbound i hi) (hbound (i + len) hi2) ⟨hz.1, hz.2.1⟩
      exact h1
    · rename_i hoff
      have hi1 : i - len < 256 := by omega
      obtain ⟨_, _, _, h2⟩ := Proofs.invntt_butterfly_bound (f (i - len)) (f i)
        (rustZetas (2 ^ (s + 1) - 1 - b)) (hbound (i - len) hi1) (hbound i hi) ⟨hz.1, hz.2.1⟩
      unfold rustZetasQinv
      exact h2
  · intro i hi
    have hvi := hval i
    simp only [rustInvNttLayer]
    rw [hvi]
    simp only [Nat.zero_mul, Nat.zero_add, h256, Nat.zero_le, hi, and_self, ite_true, Nat.sub_zero]
    unfold specInvNttLayer; dsimp only
    let len := 2 ^ (7 - s)
    let b := i / (2 * len)
    have hb_lt : b < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by omega), h256]; exact hi
    have hk_lt : 2 ^ (s + 1) - 1 - b < 128 := by
      have h1 : 2 ^ (s + 1) ≤ 128 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : s + 1 ≤ 7)
      have h2 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
      have h3 : 2 ^ (s + 1) - 1 - b ≤ 2 ^ (s + 1) - 1 := Nat.sub_le _ _
      omega
    have hz := rust_montgomery_tables_conform.2.2.1 ⟨2 ^ (s + 1) - 1 - b, hk_lt⟩
    simp only at hz
    split
    · rename_i hoff
      have hi2 := layer_hi_lt_256 s i hs hi hoff
      have hsum : Proofs.isI16 (f i + f (i + len)) := by
        have := hbound i hi; have := hbound (i + len) hi2; unfold Proofs.isI16; omega
      rw [barrettReduce16_mod_q hsum]
      exact add_mod_congr (hmod i hi) (hmod _ hi2)
    · rename_i hoff
      have hi1 : i - len < 256 := by omega
      have hdiff : Proofs.isI16 (f i - f (i - len)) := by
        have := hbound i hi; have := hbound (i - len) hi1; unfold Proofs.isI16; omega
      unfold rustZetasQinv
      rw [fqmulConst_mod_q hdiff ⟨hz.1, hz.2.1⟩ hz.2.2, Int.mul_comm]
      exact mul_mod_congr rfl (sub_mod_congr (hmod i hi) (hmod _ hi1))

/-- **Theorem 17 (Exact refinement of Rust `montgomery::ntt_inverse`).**
For every canonical Rust input `input : Fin 256 → UInt16`, all 7 inverse NTT layers stay
strictly inside `(-q, q)` (no `i16` overflow), `k` never underflows, the output is
canonical (`< 3329`), and every lane equals `specInvNtt (liftPoly input) i`. -/
theorem rustInvNtt_eq_specInvNtt (input : Fin 256 → UInt16) (hc : isCanonicalPoly input) :
    isCanonicalPoly (rustInvNtt input) ∧
    ∀ i : Fin 256, ((rustInvNtt input i).toNat : Int) = specInvNtt (liftPoly input) i.val := by
  let f0 : Nat → Int := fun i => if h : i < 256 then Rust.signed (input ⟨i, h⟩) else 0
  have hf0_eq : ∀ i, i < 256 → f0 i = liftPoly input i := by
    intro i hi
    simp only [f0, liftPoly, hi, dite_true]
    exact Proofs.signed_of_canonical (input ⟨i, hi⟩) (hc ⟨i, hi⟩)
  have hf0_bnd : ∀ i, i < 256 → -3329 < f0 i ∧ f0 i < 3329 := by
    intro i hi
    rw [hf0_eq i hi]; simp only [liftPoly, hi, dite_true]
    have := hc ⟨i, hi⟩; unfold Spec.q at this; omega
  have hf0_mod : ∀ i, i < 256 → f0 i % 3329 = liftPoly input i % 3329 := by
    intro i hi; rw [hf0_eq i hi]
  let r1 := rustInvNttLayer 2 64 f0 127
  let r2 := rustInvNttLayer 4 32 r1.1 63
  let r3 := rustInvNttLayer 8 16 r2.1 31
  let r4 := rustInvNttLayer 16 8 r3.1 15
  let r5 := rustInvNttLayer 32 4 r4.1 7
  let r6 := rustInvNttLayer 64 2 r5.1 3
  let r7 := rustInvNttLayer 128 1 r6.1 1
  obtain ⟨hk1, hb1, hm1⟩ := rustInvNttLayer_refine 6 (by omega) f0 _ hf0_bnd hf0_mod
  obtain ⟨hk2, hb2, hm2⟩ := rustInvNttLayer_refine 5 (by omega) r1.1 _ hb1 hm1
  obtain ⟨hk3, hb3, hm3⟩ := rustInvNttLayer_refine 4 (by omega) r2.1 _ hb2 hm2
  obtain ⟨hk4, hb4, hm4⟩ := rustInvNttLayer_refine 3 (by omega) r3.1 _ hb3 hm3
  obtain ⟨hk5, hb5, hm5⟩ := rustInvNttLayer_refine 2 (by omega) r4.1 _ hb4 hm4
  obtain ⟨hk6, hb6, hm6⟩ := rustInvNttLayer_refine 1 (by omega) r5.1 _ hb5 hm5
  obtain ⟨_, hb7, hm7⟩ := rustInvNttLayer_refine 0 (by omega) r6.1 _ hb6 hm6
  have hsc := rust_montgomery_tables_conform.2.1
  have hfinal : ∀ i : Fin 256,
      (rustInvNtt input i).toNat < 3329 ∧
      ((rustInvNtt input i).toNat : Int) = specInvNtt (liftPoly input) i.val := by
    intro i
    have h7i := hb7 i.val i.isLt
    have h7m := hm7 i.val i.isLt
    have heq_f7 :
        rustInvNtt input i =
          UInt16.ofNat (Rust.canonicalize (Rust.fqmulConst (r7.1 i.val) rustInvNttScale
            (Rust.qinvMultiple rustInvNttScale))) := by
      have e1 : (rustInvNttLayer 2 64 f0 127).2 = 63 := hk1
      have e2 : (rustInvNttLayer 4 32 r1.1 63).2 = 31 := hk2
      have e3 : (rustInvNttLayer 8 16 r2.1 31).2 = 15 := hk3
      have e4 : (rustInvNttLayer 16 8 r3.1 15).2 = 7 := hk4
      have e5 : (rustInvNttLayer 32 4 r4.1 7).2 = 3 := hk5
      have e6 : (rustInvNttLayer 64 2 r5.1 3).2 = 1 := hk6
      unfold rustInvNtt
      dsimp only
      rw [e1, e2, e3, e4, e5, e6]
    rw [heq_f7]
    have h7i' : -3329 < r7.1 i.val ∧ r7.1 i.val < 3329 := h7i
    have hi16 : Proofs.isI16 (r7.1 i.val) := by unfold Proofs.isI16; omega
    obtain ⟨_, hfq1, hfq2, _, _⟩ :=
      Proofs.fqmulConst_correct (r7.1 i.val) rustInvNttScale hi16 ⟨hsc.1, hsc.2.1⟩
    obtain ⟨hcan_eq, hcan_lt⟩ := canonicalize_eq_mod_q
      (f := Rust.fqmulConst (r7.1 i.val) rustInvNttScale (Rust.qinvMultiple rustInvNttScale))
      ⟨by omega, hfq2⟩
    have hu16 : (UInt16.ofNat (Rust.canonicalize (Rust.fqmulConst (r7.1 i.val) rustInvNttScale
        (Rust.qinvMultiple rustInvNttScale)))).toNat =
        Rust.canonicalize (Rust.fqmulConst (r7.1 i.val) rustInvNttScale
          (Rust.qinvMultiple rustInvNttScale)) := by
      rw [UInt16.toNat_ofNat']; omega
    rw [hu16]
    refine ⟨hcan_lt, ?_⟩
    rw [hcan_eq, fqmulConst_mod_q hi16 ⟨hsc.1, hsc.2.1⟩ hsc.2.2, Int.mul_comm]
    unfold specInvNtt
    exact mul_mod_congr rfl h7m
  exact ⟨fun i => (hfinal i).1, fun i => (hfinal i).2⟩

/-- **Theorem 18 (Exact refinement of Rust `PreparedNtt::new` + `MultiplyNtt::multiply_ntt`).**
For canonical `a, b : Fin 256 → UInt16`, all Montgomery intermediates stay in range
(no `i16`/`i32` overflow), the output is canonical (`< 3329`), and every lane equals
`specMultiplyNtts (liftPoly a) (liftPoly b) i`. -/
theorem rustMultiplyNtt_eq_specMultiplyNtts (a b : Fin 256 → UInt16)
    (ha : isCanonicalPoly a) (hb : isCanonicalPoly b) :
    isCanonicalPoly (rustMultiplyNtt a b) ∧
    ∀ i : Fin 256,
      ((rustMultiplyNtt a b i).toNat : Int) =
        specMultiplyNtts (liftPoly a) (liftPoly b) i.val := by
  have hr2 := rust_montgomery_tables_conform.1
  have hfinal : ∀ idx : Fin 256,
      (rustMultiplyNtt a b idx).toNat < 3329 ∧
      ((rustMultiplyNtt a b idx).toNat : Int) =
        specMultiplyNtts (liftPoly a) (liftPoly b) idx.val := by
    intro idx
    have hi128 : idx.val / 2 < 128 := by omega
    have h2i : 2 * (idx.val / 2) < 256 := by omega
    have h2i1 : 2 * (idx.val / 2) + 1 < 256 := by omega
    have ha0_lt := ha ⟨2 * (idx.val / 2), h2i⟩
    have ha1_lt := ha ⟨2 * (idx.val / 2) + 1, h2i1⟩
    have hb0_lt := hb ⟨2 * (idx.val / 2), h2i⟩
    have hb1_lt := hb ⟨2 * (idx.val / 2) + 1, h2i1⟩
    unfold Spec.q at ha0_lt ha1_lt hb0_lt hb1_lt
    have hs_b0 := Proofs.signed_of_canonical (b ⟨2 * (idx.val / 2), h2i⟩) hb0_lt
    have hs_b1 := Proofs.signed_of_canonical (b ⟨2 * (idx.val / 2) + 1, h2i1⟩) hb1_lt
    have hb0_i16 : Proofs.isI16 (Rust.signed (b ⟨2 * (idx.val / 2), h2i⟩)) := by
      rw [hs_b0]; unfold Proofs.isI16; omega
    have hb1_i16 : Proofs.isI16 (Rust.signed (b ⟨2 * (idx.val / 2) + 1, h2i1⟩)) := by
      rw [hs_b1]; unfold Proofs.isI16; omega
    have hgam := rust_montgomery_tables_conform.2.2.2 ⟨idx.val / 2, hi128⟩
    simp only at hgam
    obtain ⟨_, hpb0_lo, hpb0_hi, _, _⟩ :=
      Proofs.fqmulConst_correct _ rustR2 hb0_i16 ⟨hr2.1, hr2.2.1⟩
    obtain ⟨_, hpb1_lo, hpb1_hi, _, _⟩ :=
      Proofs.fqmulConst_correct _ rustR2 hb1_i16 ⟨hr2.1, hr2.2.1⟩
    obtain ⟨_, hpbg_lo, hpbg_hi, _, _⟩ :=
      Proofs.fqmulConst_correct _ (rustGammasR2 (idx.val / 2)) hb1_i16 ⟨hgam.1, hgam.2.1⟩
    have hpb0_mod :
        Rust.fqmulConst (Rust.signed (b ⟨2 * (idx.val / 2), h2i⟩)) rustR2 (Rust.qinvMultiple rustR2) % 3329 =
          (((b ⟨2 * (idx.val / 2), h2i⟩).toNat : Int) * 2 ^ 16) % 3329 := by
      rw [fqmulConst_mod_q hb0_i16 ⟨hr2.1, hr2.2.1⟩ hr2.2.2, hs_b0]
    have hpb1_mod :
        Rust.fqmulConst (Rust.signed (b ⟨2 * (idx.val / 2) + 1, h2i1⟩)) rustR2 (Rust.qinvMultiple rustR2) % 3329 =
          (((b ⟨2 * (idx.val / 2) + 1, h2i1⟩).toNat : Int) * 2 ^ 16) % 3329 := by
      rw [fqmulConst_mod_q hb1_i16 ⟨hr2.1, hr2.2.1⟩ hr2.2.2, hs_b1]
    have hpbg_mod :
        Rust.fqmulConst (Rust.signed (b ⟨2 * (idx.val / 2) + 1, h2i1⟩))
            (rustGammasR2 (idx.val / 2)) (rustGammasR2Qinv (idx.val / 2)) % 3329 =
          (((b ⟨2 * (idx.val / 2) + 1, h2i1⟩).toNat : Int) *
            (modPow ZETA (2 * bitrev7 (idx.val / 2) + 1) * 2 ^ 16)) % 3329 := by
      unfold rustGammasR2Qinv
      have hgam' : rustGammasR2 (idx.val / 2) % 3329 =
          ((modPow ZETA (2 * bitrev7 (idx.val / 2) + 1) * 2 ^ 16) * 2 ^ 16) % 3329 := by
        rw [hgam.2.2, Int.mul_assoc]
      rw [fqmulConst_mod_q hb1_i16 ⟨hgam.1, hgam.2.1⟩ hgam', hs_b1]
    unfold rustMultiplyNtt RustPreparedNtt.new specMultiplyNtts
    dsimp only
    by_cases hpar : idx.val % 2 = 0
    · rw [if_pos hpar, if_pos hpar]
      simp only [liftPoly, h2i, h2i1, dite_true]
      let a0 : Int := (a ⟨2 * (idx.val / 2), h2i⟩).toNat
      let a1 : Int := (a ⟨2 * (idx.val / 2) + 1, h2i1⟩).toNat
      let pb0 := Rust.fqmulConst (Rust.signed (b ⟨2 * (idx.val / 2), h2i⟩)) rustR2 (Rust.qinvMultiple rustR2)
      let pbg := Rust.fqmulConst (Rust.signed (b ⟨2 * (idx.val / 2) + 1, h2i1⟩))
        (rustGammasR2 (idx.val / 2)) (rustGammasR2Qinv (idx.val / 2))
      have hpbg_bnd : -3329 < pbg ∧ pbg < 3329 := ⟨hpbg_lo, hpbg_hi⟩
      have hc0_bnd : -(3329 * 2 ^ 15) < a0 * pb0 + a1 * pbg ∧ a0 * pb0 + a1 * pbg < 3329 * 2 ^ 15 := by
        have p0 : (a0 * pb0).natAbs ≤ 3328 * 3328 := Proofs.abs_mul_le (by omega) (by omega)
        have p1 : (a1 * pbg).natAbs ≤ 3328 * 3328 := Proofs.abs_mul_le (by omega) (by omega)
        omega
      obtain ⟨_, _, hm_lo, hm_hi, _⟩ := Proofs.montgomeryReduce_correct _ hc0_bnd
      obtain ⟨hcan_eq, hcan_lt⟩ := canonicalize_eq_mod_q
        (f := Rust.montgomeryReduce (a0 * pb0 + a1 * pbg)) ⟨by omega, hm_hi⟩
      have hu16 : (UInt16.ofNat (Rust.canonicalize (Rust.montgomeryReduce (a0 * pb0 + a1 * pbg)))).toNat =
          Rust.canonicalize (Rust.montgomeryReduce (a0 * pb0 + a1 * pbg)) := by
        rw [UInt16.toNat_ofNat']; omega
      rw [hu16]
      refine ⟨hcan_lt, ?_⟩
      rw [hcan_eq]
      apply montgomeryReduce_mod_q hc0_bnd
      have hsum : (a0 * pb0 + a1 * pbg) % 3329 =
          ((a0 * ((b ⟨2 * (idx.val / 2), h2i⟩).toNat : Int) +
            a1 * ((b ⟨2 * (idx.val / 2) + 1, h2i1⟩).toNat : Int) *
              modPow ZETA (2 * bitrev7 (idx.val / 2) + 1)) * 2 ^ 16) % 3329 := by
        rw [Int.add_mul, Int.mul_assoc a0, Int.mul_assoc a1, Int.mul_assoc a1,
          Int.mul_assoc ((b ⟨2 * (idx.val / 2) + 1, h2i1⟩).toNat : Int)]
        exact add_mod_congr (mul_mod_congr rfl hpb0_mod) (mul_mod_congr rfl hpbg_mod)
      exact hsum
    · rw [if_neg hpar, if_neg hpar]
      simp only [liftPoly, h2i, h2i1, dite_true]
      let a0 : Int := (a ⟨2 * (idx.val / 2), h2i⟩).toNat
      let a1 : Int := (a ⟨2 * (idx.val / 2) + 1, h2i1⟩).toNat
      let pb0 := Rust.fqmulConst (Rust.signed (b ⟨2 * (idx.val / 2), h2i⟩)) rustR2 (Rust.qinvMultiple rustR2)
      let pb1 := Rust.fqmulConst (Rust.signed (b ⟨2 * (idx.val / 2) + 1, h2i1⟩)) rustR2 (Rust.qinvMultiple rustR2)
      have hc1_bnd : -(3329 * 2 ^ 15) < a0 * pb1 + a1 * pb0 ∧ a0 * pb1 + a1 * pb0 < 3329 * 2 ^ 15 := by
        have p0 : (a0 * pb1).natAbs ≤ 3328 * 3328 := Proofs.abs_mul_le (by omega) (by omega)
        have p1 : (a1 * pb0).natAbs ≤ 3328 * 3328 := Proofs.abs_mul_le (by omega) (by omega)
        omega
      obtain ⟨_, _, hm_lo, hm_hi, _⟩ := Proofs.montgomeryReduce_correct _ hc1_bnd
      obtain ⟨hcan_eq, hcan_lt⟩ := canonicalize_eq_mod_q
        (f := Rust.montgomeryReduce (a0 * pb1 + a1 * pb0)) ⟨by omega, hm_hi⟩
      have hu16 : (UInt16.ofNat (Rust.canonicalize (Rust.montgomeryReduce (a0 * pb1 + a1 * pb0)))).toNat =
          Rust.canonicalize (Rust.montgomeryReduce (a0 * pb1 + a1 * pb0)) := by
        rw [UInt16.toNat_ofNat']; omega
      rw [hu16]
      refine ⟨hcan_lt, ?_⟩
      rw [hcan_eq]
      apply montgomeryReduce_mod_q hc1_bnd
      have hsum : (a0 * pb1 + a1 * pb0) % 3329 =
          ((a0 * ((b ⟨2 * (idx.val / 2) + 1, h2i1⟩).toNat : Int) +
            a1 * ((b ⟨2 * (idx.val / 2), h2i⟩).toNat : Int)) * 2 ^ 16) % 3329 := by
        rw [Int.add_mul, Int.mul_assoc a0, Int.mul_assoc a1]
        exact add_mod_congr (mul_mod_congr rfl hpb1_mod) (mul_mod_congr rfl hpb0_mod)
      exact hsum
  exact ⟨fun i => (hfinal i).1, fun i => (hfinal i).2⟩

/-! ## Section 5: End-to-End Rust `ml-kem` Functional Correctness Theorems -/

/-- **Theorem 19 (Rust `ntt_inverse(ntt(f)) = f`).**
For every canonical Rust polynomial `f : Fin 256 → UInt16`, `rustInvNtt (rustNtt f) = f`. -/
theorem rust_invNtt_ntt_eq (f : Fin 256 → UInt16) (hf : isCanonicalPoly f) :
    ∀ i : Fin 256, rustInvNtt (rustNtt f) i = f i := by
  obtain ⟨hcan_ntt, heq_ntt⟩ := rustNtt_eq_specNtt f hf
  obtain ⟨_, heq_inv⟩ := rustInvNtt_eq_specInvNtt (rustNtt f) hcan_ntt
  intro i
  apply UInt16.toNat_inj.mp
  have h1 := heq_inv i
  have hlift : ∀ j, j < 256 → liftPoly (rustNtt f) j % 3329 = specNtt (liftPoly f) j % 3329 := by
    intro j hj
    simp only [liftPoly, hj, dite_true]
    rw [heq_ntt ⟨j, hj⟩]
  have h2 : specInvNtt (liftPoly (rustNtt f)) i.val = specInvNtt (specNtt (liftPoly f)) i.val := by
    unfold specInvNtt
    exact mul_mod_congr rfl (specInvNttLayers_congr_mod 7 (by omega) hlift i.val i.isLt)
  rw [h2, specInvNtt_specNtt (liftPoly f) i.val i.isLt] at h1
  simp only [liftPoly, i.isLt, dite_true, Fin.eta, q] at h1
  have hlt := hf i; unfold Spec.q at hlt
  omega

/-- **Theorem 20 (Rust `ntt(ntt_inverse(f)) = f`).**
For every canonical Rust NTT polynomial `f : Fin 256 → UInt16`, `rustNtt (rustInvNtt f) = f`. -/
theorem rust_ntt_invNtt_eq (f : Fin 256 → UInt16) (hf : isCanonicalPoly f) :
    ∀ i : Fin 256, rustNtt (rustInvNtt f) i = f i := by
  obtain ⟨hcan_inv, heq_inv⟩ := rustInvNtt_eq_specInvNtt f hf
  obtain ⟨_, heq_ntt⟩ := rustNtt_eq_specNtt (rustInvNtt f) hcan_inv
  intro i
  apply UInt16.toNat_inj.mp
  have h1 := heq_ntt i
  have hstage_congr : ∀ s, s ≤ 7 → ∀ a b : Nat → Int,
      (∀ j, j < 256 → a j % 3329 = b j % 3329) →
      ∀ j, j < 256 → specNttStage s a j % 3329 = specNttStage s b j % 3329 := by
    intro s hs
    induction s with
    | zero => intro a b h j hj; exact h j hj
    | succ k ih =>
      intro a b h j hj
      exact specNttLayer_congr_mod k (ih (by omega) a b h) (by omega) j hj
  have hlift : ∀ j, j < 256 → liftPoly (rustInvNtt f) j % 3329 = specInvNtt (liftPoly f) j % 3329 := by
    intro j hj
    simp only [liftPoly, hj, dite_true]
    rw [heq_inv ⟨j, hj⟩]
  have h2 : specNtt (liftPoly (rustInvNtt f)) i.val = specNtt (specInvNtt (liftPoly f)) i.val := by
    unfold specNtt
    exact hstage_congr 7 (by omega) _ _ hlift i.val i.isLt
  rw [h2, specNtt_specInvNtt (liftPoly f) i.val i.isLt] at h1
  simp only [liftPoly, i.isLt, dite_true, Fin.eta, q] at h1
  have hlt := hf i; unfold Spec.q at hlt
  omega

/-- **Theorem 21 (Rust `ntt` exact algebraic evaluation).**
For every canonical Rust polynomial `f : Fin 256 → UInt16` and every `i : Fin 128`,
`rustNtt f` computes `f mod (X^2 - ζ^(2·BitRev_7(i) + 1))` in `Z_3329[X]`. -/
theorem rust_ntt_eval_eq (f : Fin 256 → UInt16) (hf : isCanonicalPoly f) (i : Fin 128) :
    let gamma := modPow ZETA (2 * bitrev7 i.val + 1)
    let Q := quadDivQuot (liftPoly f) gamma
    ((rustNtt f ⟨2 * i.val, by omega⟩).toNat : Int) =
      sumRange 128 (fun m => liftPoly f (2 * m) * gamma ^ m) % q ∧
    ((rustNtt f ⟨2 * i.val + 1, by omega⟩).toNat : Int) =
      sumRange 128 (fun m => liftPoly f (2 * m + 1) * gamma ^ m) % q ∧
    ∀ k, k < 256 →
      quadDivReconstruct Q gamma
        ((rustNtt f ⟨2 * i.val, by omega⟩).toNat : Int)
        ((rustNtt f ⟨2 * i.val + 1, by omega⟩).toNat : Int) k % q =
        liftPoly f k % q := by
  obtain ⟨_, heq⟩ := rustNtt_eq_specNtt f hf
  obtain ⟨hf0, hf1⟩ := specNtt_eval_formula (liftPoly f) i
  have hdiv := specNtt_eq_poly_mod_quad (liftPoly f) i
  have h0 := heq ⟨2 * i.val, by omega⟩
  have h1 := heq ⟨2 * i.val + 1, by omega⟩
  refine ⟨by rw [h0, hf0], by rw [h1, hf1], fun k hk => ?_⟩
  rw [h0, h1]
  exact hdiv k hk

/-- **Theorem 22 (End-to-End Rust ML-KEM NTT Convolution Theorem).**
For ALL canonical Rust polynomials `f, g : Fin 256 → UInt16` and every coefficient index
`i : Fin 256`, the full Montgomery pipeline
`montgomery::ntt_inverse(MultiplyNtt::multiply_ntt(montgomery::ntt(f), montgomery::ntt(g)))`
is canonical (`< 3329`) and equals exact polynomial multiplication in `Z_3329[X] / (X^256 + 1)`. -/
theorem rust_ntt_convolution (f g : Fin 256 → UInt16)
    (hf : isCanonicalPoly f) (hg : isCanonicalPoly g) :
    isCanonicalPoly (rustInvNtt (rustMultiplyNtt (rustNtt f) (rustNtt g))) ∧
    ∀ i : Fin 256,
      ((rustInvNtt (rustMultiplyNtt (rustNtt f) (rustNtt g)) i).toNat : Int) =
        polyMulNegacyclic (liftPoly f) (liftPoly g) i.val % q := by
  obtain ⟨hcan_f, heq_f⟩ := rustNtt_eq_specNtt f hf
  obtain ⟨hcan_g, heq_g⟩ := rustNtt_eq_specNtt g hg
  obtain ⟨hcan_m, heq_m⟩ := rustMultiplyNtt_eq_specMultiplyNtts (rustNtt f) (rustNtt g) hcan_f hcan_g
  obtain ⟨hcan_inv, heq_inv⟩ :=
    rustInvNtt_eq_specInvNtt (rustMultiplyNtt (rustNtt f) (rustNtt g)) hcan_m
  refine ⟨hcan_inv, fun i => ?_⟩
  rw [heq_inv i]
  have hlift_m : ∀ j, j < 256 →
      liftPoly (rustMultiplyNtt (rustNtt f) (rustNtt g)) j % 3329 =
        specMultiplyNtts (specNtt (liftPoly f)) (specNtt (liftPoly g)) j % 3329 := by
    intro j hj
    simp only [liftPoly, hj, dite_true]
    rw [heq_m ⟨j, hj⟩]
    unfold specMultiplyNtts
    dsimp only
    have h2j : 2 * (j / 2) < 256 := by omega
    have h2j1 : 2 * (j / 2) + 1 < 256 := by omega
    simp only [liftPoly, h2j, h2j1, dite_true]
    rw [heq_f ⟨2 * (j / 2), h2j⟩, heq_f ⟨2 * (j / 2) + 1, h2j1⟩,
      heq_g ⟨2 * (j / 2), h2j⟩, heq_g ⟨2 * (j / 2) + 1, h2j1⟩]
  have hinv_eq :
      specInvNtt (liftPoly (rustMultiplyNtt (rustNtt f) (rustNtt g))) i.val =
        specInvNtt (specMultiplyNtts (specNtt (liftPoly f)) (specNtt (liftPoly g))) i.val := by
    unfold specInvNtt
    exact mul_mod_congr rfl (specInvNttLayers_congr_mod 7 (by omega) hlift_m i.val i.isLt)
  rw [hinv_eq, spec_ntt_convolution (liftPoly f) (liftPoly g) i.val i.isLt]

end NttFunctional
