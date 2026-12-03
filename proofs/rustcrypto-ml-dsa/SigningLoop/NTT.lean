import Spec
import RustModel

/-!
# Formal Verification of ML-DSA Number Theoretic Transform (`ntt.rs`)

Pure-kernel Lean 4.33.1 formalization and proof of NIST FIPS 204 Algorithms 41, 42, 45
as implemented in RustCrypto `ml-dsa` (`c361a24d2360fc07ba6b5107fbf5aa94c5251442`, `src/ntt.rs`):

* Primitive 512th root of unity `ζ = 1753 ∈ ℤ_q` (`q = 8380417`): `ζ^256 ≡ -1`, `ζ^512 ≡ 1`,
  exact multiplicative order `512`, and `256⁻¹ mod q = 8347681`.
* `ZETA_POW_BITREV` table (`ntt.rs:17-43`) and Gentleman-Sande root cancellation across all 8 layers.
* Exact round-trip identities: `InvNTT(NTT(f)) = f` and `NTT(InvNTT(f̂)) = f̂`.
* Exact evaluation theorem (FIPS 204 §7.5):
  `NTT(f)[k] = ∑_{j=0}^{255} f[j] · ζ^{(2 · BitRev_8(k) + 1) · j} (mod q)`.
* Ring isomorphism / negacyclic convolution in `ℤ_q[X]/(X^256 + 1)`:
  `InvNTT(MultiplyNTT(NTT(f), NTT(g))) = f *_{X^256+1} g`, plus linearity (`+`, `-`).
* Checked-arithmetic Rust model (`rustNtt`, `rustNttInv`, `rustMultiplyNtt`) proving panic-freedom
  and exact equivalence to the mathematical `ℤ_q` NTT.
-/

namespace SigningLoop.NTT

/-! ## Field constants and arithmetic in `ℤ_q` (`q = 8380417`) -/

/-- ML-DSA primitive 512th root of unity `ζ = 1753` (`ntt.rs:18`). -/
def ZETA : Nat := 1753

/-- Multiplicative inverse of `256` modulo `q = 8380417` (`ntt.rs:137`). -/
def INVERSE_256 : Nat := 8347681

/-- Addition in `ℤ_q`. -/
def fqAdd (a b : Nat) : Nat := (a + b) % Rust.Q

/-- Subtraction in `ℤ_q`. -/
def fqSub (a b : Nat) : Nat := (a + Rust.Q - b % Rust.Q) % Rust.Q

/-- Multiplication in `ℤ_q`. -/
def fqMul (a b : Nat) : Nat := (a * b) % Rust.Q

/-- Negation in `ℤ_q`. -/
def fqNeg (a : Nat) : Nat := (Rust.Q - a % Rust.Q) % Rust.Q

/-- Modular exponentiation `a^n mod q`. -/
def powMod (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (powMod a n * a) % Rust.Q

/-- Checked Rust `Elem * Elem` (`module-lattice` `Mul for Elem`: `((a as u64 * b as u64) % Q) as u32`). -/
def rustElemMul (a b : Nat) : Option Nat := do
  let p ← Rust.mul64 a b
  some (p % Rust.Q)

/-- Checked Rust `-Elem` (`module-lattice` `Neg for Elem`: `small_reduce(Q - a)`). -/
def rustElemNeg (a : Nat) : Option Nat := do
  let d ← Rust.sub32 Rust.Q a
  Rust.smallReduce d

/-- Modular sum `∑_{i=0}^{n-1} g i (mod q)`. -/
def fqSum (n : Nat) (g : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => (fqSum k g + g k) % Rust.Q

/-- Polynomial over `ℤ_q` (coefficients `f 0, ..., f 255`). -/
abbrev Poly := Nat → Nat

/-- A polynomial is canonical in `ℤ_q` when its 256 coefficients lie in `[0, Q)`. -/
def PolyWF (f : Poly) : Prop := ∀ i, i < 256 → f i < Rust.Q

/-- Pointwise addition of polynomials in `ℤ_q`. -/
def polyAdd (f g : Poly) : Poly := fun i => fqAdd (f i) (g i)

/-- Pointwise subtraction of polynomials in `ℤ_q`. -/
def polySub (f g : Poly) : Poly := fun i => fqSub (f i) (g i)

/-- Pointwise negation of a polynomial in `ℤ_q`. -/
def polyNeg (f : Poly) : Poly := fun i => fqNeg (f i)

/-- Scalar multiplication of a polynomial in `ℤ_q`. -/
def polyScale (c : Nat) (f : Poly) : Poly := fun i => fqMul c (f i)

/-- Pointwise (Hadamard) product in NTT domain (`MultiplyNTT`, FIPS 204 Alg 45, `ntt.rs:165-173`). -/
def multiplyNtt (f g : Poly) : Poly := fun i => fqMul (f i) (g i)

/-- Negacyclic polynomial multiplication in `ℤ_q[X] / (X^256 + 1)`. -/
def polyMulNegacyclic (f g : Poly) : Poly := fun t =>
  fqSum 256 (fun i =>
    if i ≤ t then fqMul (f i) (g (t - i))
    else fqNeg (fqMul (f i) (g (t + 256 - i))))

/-- Polynomial evaluation `∑_{j=0}^{255} f[j] · r^j (mod q)`. -/
def polyEval (f : Poly) (r : Nat) : Nat :=
  fqSum 256 (fun j => fqMul (f j) (powMod r j))

/-! ### Basic modular arithmetic lemmas -/

private theorem q_pos : 0 < Rust.Q := by unfold Rust.Q; decide

private theorem opt_bind_some {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

private theorem smallReduce_lt_2q {x : Nat} (hx : x < 2 * Rust.Q) :
    Rust.smallReduce x = some (x % Rust.Q) := by
  unfold Rust.smallReduce Rust.sub32 Rust.ctSelect Rust.Q at *
  split <;> simp_all <;> omega

theorem rustElemAdd_eq {a b : Nat} (ha : a < Rust.Q) (hb : b < Rust.Q) :
    Rust.elemAdd a b = some (fqAdd a b) := by
  unfold Rust.elemAdd Rust.add32 fqAdd Rust.Q at *
  rw [if_pos (by omega), opt_bind_some]
  exact smallReduce_lt_2q (by unfold Rust.Q; omega)

private theorem rustElemSub_eq {a b : Nat} (ha : a < Rust.Q) (hb : b < Rust.Q) :
    Rust.elemSub a b = some (fqSub a b) := by
  unfold Rust.elemSub Rust.add32 Rust.sub32 fqSub Rust.Q at *
  rw [if_pos (by omega), opt_bind_some, if_pos (by omega), opt_bind_some]
  rw [Nat.mod_eq_of_lt hb]
  exact smallReduce_lt_2q (by unfold Rust.Q; omega)

private theorem rustElemMul_eq {a b : Nat} (ha : a < Rust.Q) (hb : b < Rust.Q) :
    rustElemMul a b = some (fqMul a b) := by
  unfold rustElemMul Rust.mul64 fqMul Rust.Q at *
  have hmul : a * b < 2 ^ 64 := by
    calc a * b < 8380417 * 8380417 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      _ < 2 ^ 64 := by decide
  rw [if_pos hmul]; rfl

private theorem rustElemNeg_eq {a : Nat} (ha : a < Rust.Q) :
    rustElemNeg a = some (fqNeg a) := by
  unfold rustElemNeg Rust.sub32 fqNeg Rust.Q at *
  rw [if_pos (by omega), opt_bind_some, Nat.mod_eq_of_lt ha]
  exact smallReduce_lt_2q (by unfold Rust.Q; omega)

theorem fqAdd_lt (a b : Nat) : fqAdd a b < Rust.Q := Nat.mod_lt _ q_pos
theorem fqSub_lt (a b : Nat) : fqSub a b < Rust.Q := Nat.mod_lt _ q_pos
theorem fqMul_lt (a b : Nat) : fqMul a b < Rust.Q := Nat.mod_lt _ q_pos
theorem fqNeg_lt (a : Nat) : fqNeg a < Rust.Q := Nat.mod_lt _ q_pos
theorem fqSum_lt (n : Nat) (g : Nat → Nat) : fqSum n g < Rust.Q := by
  cases n with
  | zero => exact q_pos
  | succ k => exact Nat.mod_lt _ q_pos

private theorem powMod_lt (a n : Nat) : powMod a n < Rust.Q := by
  cases n with
  | zero => unfold powMod Rust.Q; decide
  | succ k => exact Nat.mod_lt _ q_pos

theorem fqMul_comm (a b : Nat) : fqMul a b = fqMul b a := by
  unfold fqMul; rw [Nat.mul_comm]

theorem fqMul_assoc (a b c : Nat) : fqMul (fqMul a b) c = fqMul a (fqMul b c) := by
  unfold fqMul
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private theorem fqMul_one_right {a : Nat} (ha : a < Rust.Q) : fqMul a 1 = a := by
  unfold fqMul; rw [Nat.mul_one, Nat.mod_eq_of_lt ha]

private theorem fqMul_one_left {a : Nat} (ha : a < Rust.Q) : fqMul 1 a = a := by
  unfold fqMul; rw [Nat.one_mul, Nat.mod_eq_of_lt ha]

private theorem fqMul_zero_right (a : Nat) : fqMul a 0 = 0 := by
  unfold fqMul; simp

private theorem fqAdd_comm (a b : Nat) : fqAdd a b = fqAdd b a := by
  unfold fqAdd; rw [Nat.add_comm]

theorem fqAdd_assoc (a b c : Nat) : fqAdd (fqAdd a b) c = fqAdd a (fqAdd b c) := by
  unfold fqAdd
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem fqAdd_zero_left {a : Nat} (ha : a < Rust.Q) : fqAdd 0 a = a := by
  unfold fqAdd; rw [Nat.zero_add, Nat.mod_eq_of_lt ha]

private theorem fqAdd_zero_right {a : Nat} (ha : a < Rust.Q) : fqAdd a 0 = a := by
  unfold fqAdd; rw [Nat.add_zero, Nat.mod_eq_of_lt ha]

private theorem fqAdd_mod_left (a b : Nat) : fqAdd (a % Rust.Q) b = fqAdd a b := by
  unfold fqAdd; rw [Nat.mod_add_mod]

private theorem fqAdd_mod_right (a b : Nat) : fqAdd a (b % Rust.Q) = fqAdd a b := by
  unfold fqAdd; rw [Nat.add_mod_mod]

theorem fqMul_add_distrib (c a b : Nat) :
    fqMul c (fqAdd a b) = fqAdd (fqMul c a) (fqMul c b) := by
  unfold fqMul fqAdd
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

theorem fqSub_eq_add_neg (a b : Nat) : fqSub a b = fqAdd a (fqNeg b) := by
  unfold fqSub fqAdd fqNeg
  have hb : b % Rust.Q < Rust.Q := Nat.mod_lt _ q_pos
  by_cases h0 : b % Rust.Q = 0
  · simp [h0]
  · have hlt : Rust.Q - b % Rust.Q < Rust.Q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    congr 1; omega

private theorem fqNeg_zero : fqNeg 0 = 0 := by unfold fqNeg Rust.Q; decide

theorem fqAdd_neg_self (a : Nat) : fqAdd a (fqNeg a) = 0 := by
  unfold fqAdd fqNeg
  have ha : a % Rust.Q < Rust.Q := Nat.mod_lt _ q_pos
  rw [← Nat.mod_add_mod]
  by_cases h0 : a % Rust.Q = 0
  · simp [h0]
  · have hlt : Rust.Q - a % Rust.Q < Rust.Q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : a % Rust.Q + (Rust.Q - a % Rust.Q) = Rust.Q := by omega
    rw [hsum, Nat.mod_self]

private theorem mul_right_add_div {a m b : Nat} (hm : 0 < m) (hb : b < m) :
    (a * m + b) / m = a := by
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb]; omega

private theorem mul_right_add_mod {a m b : Nat} (hb : b < m) :
    (a * m + b) % m = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private theorem eq_fqNeg_of_add_eq_zero {x y : Nat} (hx : x < Rust.Q)
    (h : fqAdd x y = 0) : x = fqNeg y := by
  unfold fqAdd fqNeg at *
  have hy : y % Rust.Q < Rust.Q := Nat.mod_lt _ q_pos
  have h1 : (x + y % Rust.Q) % Rust.Q = 0 := by rwa [Nat.add_mod_mod]
  by_cases hy0 : y % Rust.Q = 0
  · rw [hy0, Nat.add_zero, Nat.mod_eq_of_lt hx] at h1
    simp [hy0, h1]
  · have hlt : Rust.Q - y % Rust.Q < Rust.Q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    by_cases hsum : x + y % Rust.Q < Rust.Q
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · have hmod : (x + y % Rust.Q) % Rust.Q = x + y % Rust.Q - Rust.Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at h1; omega

private theorem fqAdd_sub_interchange (a b c d : Nat) :
    fqAdd (fqAdd a b) (fqAdd c d) = fqAdd (fqAdd a c) (fqAdd b d) := by
  rw [fqAdd_assoc, ← fqAdd_assoc b c d, fqAdd_comm b c, fqAdd_assoc c b d, ← fqAdd_assoc]

private theorem fqNeg_add (a b : Nat) : fqNeg (fqAdd a b) = fqAdd (fqNeg a) (fqNeg b) := by
  symm
  apply eq_fqNeg_of_add_eq_zero (fqAdd_lt _ _)
  rw [fqAdd_sub_interchange, fqAdd_comm (fqNeg a), fqAdd_neg_self,
      fqAdd_comm (fqNeg b), fqAdd_neg_self]
  unfold fqAdd; simp

private theorem fqNeg_mul_right (a b : Nat) : fqMul a (fqNeg b) = fqNeg (fqMul a b) := by
  apply eq_fqNeg_of_add_eq_zero (fqMul_lt _ _)
  rw [← fqMul_add_distrib, fqAdd_comm (fqNeg b), fqAdd_neg_self, fqMul_zero_right]

private theorem fqNeg_mul_left (a b : Nat) : fqMul (fqNeg a) b = fqNeg (fqMul a b) := by
  rw [fqMul_comm, fqNeg_mul_right, fqMul_comm]

theorem fqMul_sub_distrib (c a b : Nat) :
    fqMul c (fqSub a b) = fqSub (fqMul c a) (fqMul c b) := by
  rw [fqSub_eq_add_neg, fqSub_eq_add_neg, fqMul_add_distrib, fqNeg_mul_right]

private theorem fqNeg_neg (a : Nat) : fqNeg (fqNeg a) = a % Rust.Q := by
  unfold fqNeg
  have ha : a % Rust.Q < Rust.Q := Nat.mod_lt _ q_pos
  by_cases h0 : a % Rust.Q = 0
  · simp [h0]
  · have hlt : Rust.Q - a % Rust.Q < Rust.Q := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    have hsub : Rust.Q - (Rust.Q - a % Rust.Q) = a % Rust.Q := by omega
    rw [hsub, Nat.mod_eq_of_lt ha]

private theorem fqNeg_one : fqNeg 1 = Rust.Q - 1 := by
  unfold fqNeg Rust.Q; decide

private theorem fqMul_neg_one (a : Nat) : fqMul a (Rust.Q - 1) = fqNeg a := by
  rw [← fqNeg_one, fqNeg_mul_right]
  unfold fqMul fqNeg
  rw [Nat.mul_one, Nat.mod_mod]

private theorem fqAdd_sub_cancel (a b : Nat) :
    fqAdd (fqAdd a b) (fqSub a b) = fqMul 2 a := by
  rw [fqSub_eq_add_neg, fqAdd_assoc, fqAdd_comm b (fqAdd a (fqNeg b)),
      fqAdd_assoc, fqAdd_comm (fqNeg b) b, fqAdd_neg_self]
  unfold fqAdd fqMul
  rw [Nat.add_zero, Nat.add_mod_mod, Nat.two_mul]

private theorem fqSub_add_sub_cancel (a b : Nat) :
    fqSub (fqAdd a b) (fqSub a b) = fqMul 2 b := by
  rw [fqSub_eq_add_neg (fqAdd a b), fqSub_eq_add_neg a b, fqNeg_add, fqNeg_neg, fqAdd_mod_right]
  rw [fqAdd_sub_interchange, fqAdd_neg_self, fqAdd_zero_left (fqAdd_lt b b)]
  unfold fqAdd fqMul
  rw [Nat.two_mul]

private theorem fqSub_add_interchange (a b c d : Nat) :
    fqSub (fqAdd a b) (fqAdd c d) = fqAdd (fqSub a c) (fqSub b d) := by
  rw [fqSub_eq_add_neg, fqSub_eq_add_neg, fqSub_eq_add_neg, fqNeg_add, fqAdd_sub_interchange]

private theorem fqAdd_sub_sub_interchange (a b c d : Nat) :
    fqAdd (fqSub a b) (fqSub c d) = fqSub (fqAdd a c) (fqAdd b d) :=
  (fqSub_add_interchange a c b d).symm

private theorem fqSub_sub_interchange (a b c d : Nat) :
    fqSub (fqSub a b) (fqSub c d) = fqSub (fqSub a c) (fqSub b d) := by
  rw [fqSub_eq_add_neg (fqSub a b), fqSub_eq_add_neg a b, fqSub_eq_add_neg c d,
      fqNeg_add, fqNeg_neg, fqSub_eq_add_neg (fqSub a c), fqSub_eq_add_neg a c,
      fqSub_eq_add_neg b d, fqNeg_add, fqNeg_neg, fqAdd_mod_right, fqAdd_mod_right]
  rw [fqAdd_sub_interchange]

/-! ### `fqSum` lemmas -/

private theorem fqSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    fqSum n f = fqSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold fqSum
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem fqSum_zero (n : Nat) : fqSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold fqSum; rw [ih]; simp

private theorem fqSum_add (n : Nat) (f g : Nat → Nat) :
    fqSum n (fun i => fqAdd (f i) (g i)) = fqAdd (fqSum n f) (fqSum n g) := by
  induction n with
  | zero => unfold fqSum fqAdd; simp
  | succ k ih =>
    change fqAdd (fqSum k (fun i => fqAdd (f i) (g i))) (fqAdd (f k) (g k)) =
           fqAdd (fqAdd (fqSum k f) (f k)) (fqAdd (fqSum k g) (g k))
    rw [ih, fqAdd_sub_interchange]

private theorem fqSum_neg (n : Nat) (f : Nat → Nat) :
    fqSum n (fun i => fqNeg (f i)) = fqNeg (fqSum n f) := by
  induction n with
  | zero => unfold fqSum; exact fqNeg_zero.symm
  | succ k ih =>
    change fqAdd (fqSum k (fun i => fqNeg (f i))) (fqNeg (f k)) =
           fqNeg (fqAdd (fqSum k f) (f k))
    rw [ih, fqNeg_add]

private theorem fqSum_mul_left (c n : Nat) (f : Nat → Nat) :
    fqMul c (fqSum n f) = fqSum n (fun i => fqMul c (f i)) := by
  induction n with
  | zero => unfold fqSum; exact fqMul_zero_right c
  | succ k ih =>
    change fqMul c (fqAdd (fqSum k f) (f k)) =
           fqAdd (fqSum k (fun i => fqMul c (f i))) (fqMul c (f k))
    rw [fqMul_add_distrib, ih]

private theorem fqSum_mul_right (c n : Nat) (f : Nat → Nat) :
    fqMul (fqSum n f) c = fqSum n (fun i => fqMul (f i) c) := by
  rw [fqMul_comm, fqSum_mul_left]
  exact fqSum_congr (fun i _ => fqMul_comm c (f i))

private theorem fqSum_even_odd (n : Nat) (f : Nat → Nat) :
    fqSum (2 * n) f = fqAdd (fqSum n (fun k => f (2 * k))) (fqSum n (fun k => f (2 * k + 1))) := by
  induction n with
  | zero => unfold fqSum fqAdd; simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    change fqAdd (fqAdd (fqSum (2 * k) f) (f (2 * k))) (f (2 * k + 1)) =
           fqAdd (fqAdd (fqSum k (fun j => f (2 * j))) (f (2 * k)))
                 (fqAdd (fqSum k (fun j => f (2 * j + 1))) (f (2 * k + 1)))
    rw [ih, fqAdd_assoc (fqSum k (fun j => f (2 * j))) (fqSum k (fun j => f (2 * j + 1))),
        fqAdd_assoc, fqAdd_comm (fqSum k (fun j => f (2 * j + 1))) (f (2 * k)),
        fqAdd_assoc (f (2 * k)), ← fqAdd_assoc (fqSum k (fun j => f (2 * j)))]

private theorem fqSum_comm (m n : Nat) (f : Nat → Nat → Nat) :
    fqSum m (fun i => fqSum n (fun j => f i j)) = fqSum n (fun j => fqSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = fqSum n (fun _ => 0)
    exact (fqSum_zero n).symm
  | succ k ih =>
    change fqAdd (fqSum k (fun i => fqSum n (fun j => f i j))) (fqSum n (fun j => f k j)) =
           fqSum n (fun j => fqAdd (fqSum k (fun i => f i j)) (f k j))
    rw [ih, fqSum_add]

private theorem fqSum_split (a b : Nat) (f : Nat → Nat) :
    fqSum (a + b) f = fqAdd (fqSum a f) (fqSum b (fun j => f (a + j))) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, fqSum]
    exact (fqAdd_zero_right (fqSum_lt a f)).symm
  | succ k ih =>
    rw [Nat.add_succ]
    change fqAdd (fqSum (a + k) f) (f (a + k)) =
           fqAdd (fqSum a f) (fqAdd (fqSum k (fun j => f (a + j))) (f (a + k)))
    rw [ih, fqAdd_assoc]

/-! ### `powMod` algebraic identities and primitive 512th root of unity -/

private theorem powMod_succ (a n : Nat) : powMod a (n + 1) = fqMul (powMod a n) a := rfl

private theorem powMod_add (a m n : Nat) :
    powMod a (m + n) = fqMul (powMod a m) (powMod a n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, powMod]
    exact (fqMul_one_right (powMod_lt a m)).symm
  | succ k ih =>
    rw [Nat.add_succ, powMod_succ, ih, powMod_succ, fqMul_assoc]

private theorem powMod_mul (a m n : Nat) :
    powMod a (m * n) = powMod (powMod a m) n := by
  induction n with
  | zero => simp [powMod]
  | succ k ih =>
    rw [Nat.mul_succ, powMod_add, ih, powMod_succ]

private theorem powMod_one (n : Nat) : powMod 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [powMod_succ, ih]; unfold fqMul Rust.Q; decide

private theorem powMod_neg_one_even (k : Nat) : powMod (Rust.Q - 1) (2 * k) = 1 := by
  rw [powMod_mul]
  have h2 : powMod (Rust.Q - 1) 2 = 1 := by unfold powMod Rust.Q; decide
  rw [h2, powMod_one]

private theorem powMod_neg_one_odd (k : Nat) : powMod (Rust.Q - 1) (2 * k + 1) = Rust.Q - 1 := by
  rw [powMod_add, powMod_neg_one_even]
  have h1 : powMod (Rust.Q - 1) 1 = Rust.Q - 1 := by unfold powMod Rust.Q; decide
  rw [h1, fqMul_one_left (by unfold Rust.Q; decide)]

/-- `ζ^256 ≡ -1 (mod q)` (`1753^256 % 8380417 = 8380416`). -/
theorem zeta_pow_256 : powMod ZETA 256 = Rust.Q - 1 := by
  have h16 : powMod ZETA 16 = 7778734 := by unfold powMod ZETA Rust.Q; decide
  have h256 : 256 = 16 * 16 := by decide
  rw [h256, powMod_mul, h16]
  unfold powMod Rust.Q; decide

/-- `ζ^512 ≡ 1 (mod q)` (`1753^512 % 8380417 = 1`). -/
theorem zeta_pow_512 : powMod ZETA 512 = 1 := by
  have h : 512 = 256 + 256 := by decide
  rw [h, powMod_add, zeta_pow_256]
  unfold fqMul Rust.Q; decide

/-- `256 * 8347681 ≡ 1 (mod 8380417)` (`ntt.rs:137`). -/
theorem inv256_mul_256 : fqMul 256 INVERSE_256 = 1 := by
  unfold fqMul INVERSE_256 Rust.Q; decide

private theorem powMod_eq_one_mod {a m n : Nat} (hm : powMod a m = 1) (hn : powMod a n = 1) :
    powMod a (m % n) = 1 := by
  have hdiv : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  have h1 : powMod a (n * (m / n)) = 1 := by rw [powMod_mul, hn, powMod_one]
  have h2 := hm
  rw [hdiv, powMod_add, h1, fqMul_one_left (powMod_lt a (m % n))] at h2
  exact h2

private theorem powMod_gcd_eq_one (a : Nat) :
    ∀ m n, powMod a m = 1 → powMod a n = 1 → powMod a (Nat.gcd m n) = 1 := by
  intro m n hm hn
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simpa using hm
    · rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (m % n) (Nat.mod_lt m (Nat.pos_of_ne_zero hn0)) n hn
        (powMod_eq_one_mod hm hn)

private theorem dvd_pow2_lt {d k : Nat} (hd : d ∣ 2 ^ (k + 1)) (hlt : d < 2 ^ (k + 1)) :
    d ∣ 2 ^ k := by
  rcases hd with ⟨c, hc⟩
  have hpos2 : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
  have hc_ge2 : 2 ≤ c := by
    cases c with
    | zero => simp at hc
    | succ c' =>
      cases c' with
      | zero => simp at hc; omega
      | succ _ => omega
  have h2c : 2 ∣ c := by
    by_cases hodd : 2 ∣ c
    · exact hodd
    · exfalso
      have hcop : Nat.Coprime 2 c := by
        rw [Nat.Coprime]
        have hle := Nat.gcd_le_left c (by decide : 0 < 2)
        have hdvc := Nat.gcd_dvd_right 2 c
        have hpos : 0 < Nat.gcd 2 c := Nat.gcd_pos_of_pos_left c (by decide)
        by_cases h2 : Nat.gcd 2 c = 2
        · rw [h2] at hdvc; exact absurd hdvc hodd
        · omega
      have hcop_pow : Nat.Coprime c (2 ^ (k + 1)) := (Nat.Coprime.pow_left (k + 1) hcop).symm
      have hc_dvd : c ∣ 2 ^ (k + 1) := ⟨d, by rw [Nat.mul_comm]; exact hc⟩
      have hc1 : c ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop_pow (by simpa using hc_dvd)
      have : c ≤ 1 := Nat.le_of_dvd (by decide) hc1
      omega
  rcases h2c with ⟨c', rfl⟩
  refine ⟨c', ?_⟩
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  rw [hpow] at hc
  have hmul : d * (2 * c') = (d * c') * 2 := by ac_rfl
  rw [hmul] at hc
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hc

/-- `ζ = 1753` is a primitive 512th root of unity in `ℤ_q`: `ζ^512 = 1` and `ζ^k ≠ 1` for `0 < k < 512`. -/
theorem zeta_primitive_512 (k : Nat) (hk0 : 0 < k) (hk512 : k < 512) :
    powMod ZETA k ≠ 1 := by
  intro hk1
  have hgcd1 : powMod ZETA (Nat.gcd k 512) = 1 :=
    powMod_gcd_eq_one ZETA k 512 hk1 zeta_pow_512
  have hdvd512 : Nat.gcd k 512 ∣ 2 ^ 9 := Nat.gcd_dvd_right k 512
  have hlt512 : Nat.gcd k 512 < 2 ^ 9 :=
    Nat.lt_of_le_of_lt (Nat.gcd_le_left 512 hk0) hk512
  have hdvd256 : Nat.gcd k 512 ∣ 256 := dvd_pow2_lt hdvd512 hlt512
  rcases hdvd256 with ⟨c, hc⟩
  have h256 : powMod ZETA 256 = 1 := by
    rw [hc, powMod_mul, hgcd1, powMod_one]
  rw [zeta_pow_256] at h256
  unfold Rust.Q at h256
  omega

/-- Every odd power of `ζ` satisfies `(ζ^(2*r + 1))^256 ≡ -1 (mod q)`. -/
theorem zeta_odd_pow_256 (r : Nat) :
    powMod (powMod ZETA (2 * r + 1)) 256 = Rust.Q - 1 := by
  rw [← powMod_mul, Nat.mul_comm, powMod_mul, zeta_pow_256, powMod_neg_one_odd]

/-! ## Bit-reversal and `ZETA_POW_BITREV` table (`ntt.rs:17-43`) -/

/-- `n`-bit reversal of `x`. -/
def bitrev : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % 2) * 2 ^ n + bitrev n (x / 2)

/-- 8-bit reversal matching Rust `(x as u8).reverse_bits() as usize` (`ntt.rs:19-21`). -/
def bitrev8 (x : Nat) : Nat := bitrev 8 x

/-- Exact model of `ZETA_POW_BITREV` (`ntt.rs:17-43`):
`ZETA_POW_BITREV[0] = 0`, `ZETA_POW_BITREV[i] = ζ^{BitRev_8(i)} mod q` for `1 ≤ i < 256`. -/
def zetaPowBitrev (i : Nat) : Nat :=
  if i = 0 then 0 else powMod ZETA (bitrev8 i)

private theorem zetaPowBitrev_lt (i : Nat) : zetaPowBitrev i < Rust.Q := by
  unfold zetaPowBitrev
  split
  · exact q_pos
  · exact powMod_lt ZETA (bitrev8 i)

private theorem bitrev_zero (n : Nat) : bitrev n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (0 % 2) * 2 ^ k + bitrev k (0 / 2) = 0
    simp [ih]

private theorem bitrev_two_mul (n x : Nat) : bitrev (n + 1) (2 * x) = bitrev n x := by
  change (2 * x % 2) * 2 ^ n + bitrev n (2 * x / 2) = bitrev n x
  have h1 : (2 * x) % 2 = 0 := by omega
  have h2 : (2 * x) / 2 = x := by omega
  rw [h1, h2]; simp

private theorem bitrev_two_mul_add_one (n x : Nat) :
    bitrev (n + 1) (2 * x + 1) = 2 ^ n + bitrev n x := by
  change ((2 * x + 1) % 2) * 2 ^ n + bitrev n ((2 * x + 1) / 2) = 2 ^ n + bitrev n x
  have h1 : (2 * x + 1) % 2 = 1 := by omega
  have h2 : (2 * x + 1) / 2 = x := by omega
  rw [h1, h2]; simp

private theorem bitrev_pow2_add :
    ∀ s m i, s < m → i < 2 ^ s →
      bitrev m (2 ^ s + i) = 2 ^ (m - 1 - s) * (2 * bitrev s i + 1) := by
  intro s
  induction s with
  | zero =>
    intro m i hs hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases m with
    | zero => omega
    | succ m' =>
      change (1 % 2) * 2 ^ m' + bitrev m' (1 / 2) = 2 ^ (m' + 1 - 1 - 0) * (2 * 0 + 1)
      simp [bitrev_zero]
  | succ s ih =>
    intro m i hs hi
    cases m with
    | zero => omega
    | succ m' =>
      have hs' : s < m' := by omega
      have hdiv : (2 ^ (s + 1) + i) / 2 = 2 ^ s + i / 2 := by
        rw [Nat.pow_succ]; omega
      have hmod : (2 ^ (s + 1) + i) % 2 = i % 2 := by
        rw [Nat.pow_succ]; omega
      have hi' : i / 2 < 2 ^ s := by rw [Nat.pow_succ] at hi; omega
      change ((2 ^ (s + 1) + i) % 2) * 2 ^ m' + bitrev m' ((2 ^ (s + 1) + i) / 2) =
             2 ^ (m' + 1 - 1 - (s + 1)) * (2 * ((i % 2) * 2 ^ s + bitrev s (i / 2)) + 1)
      rw [hmod, hdiv, ih m' (i / 2) hs' hi']
      have hexp : m' = (m' - 1 - s) + (s + 1) := by omega
      have hpow : 2 ^ m' = 2 ^ (m' - 1 - s) * (2 * 2 ^ s) := by
        calc 2 ^ m' = 2 ^ ((m' - 1 - s) + (s + 1)) := by rw [← hexp]
          _ = 2 ^ (m' - 1 - s) * 2 ^ (s + 1) := Nat.pow_add _ _ _
          _ = 2 ^ (m' - 1 - s) * (2 * 2 ^ s) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2]
      have hsub : m' + 1 - 1 - (s + 1) = m' - 1 - s := by omega
      rw [hsub, hpow]
      have h1 : i % 2 * (2 ^ (m' - 1 - s) * (2 * 2 ^ s)) =
                2 ^ (m' - 1 - s) * (2 * (i % 2 * 2 ^ s)) := by ac_rfl
      rw [h1, ← Nat.mul_add]
      congr 1
      omega

private theorem bitrev_complement :
    ∀ n x, x < 2 ^ n → bitrev n x + bitrev n (2 ^ n - 1 - x) = 2 ^ n - 1 := by
  intro n
  induction n with
  | zero =>
    intro x _; simp [bitrev]
  | succ n ih =>
    intro x hx
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (2 ^ (n + 1) - 1 - x) % 2 = 1 - x % 2 := by omega
    have hdiv : (2 ^ (n + 1) - 1 - x) / 2 = 2 ^ n - 1 - x / 2 := by omega
    have hx' : x / 2 < 2 ^ n := by omega
    change (x % 2 * 2 ^ n + bitrev n (x / 2)) +
           ((2 ^ (n + 1) - 1 - x) % 2 * 2 ^ n + bitrev n ((2 ^ (n + 1) - 1 - x) / 2)) =
           2 ^ (n + 1) - 1
    rw [hmod, hdiv]
    have hih := ih (x / 2) hx'
    have hbit : x % 2 + (1 - x % 2) = 1 := by omega
    have hmul : x % 2 * 2 ^ n + (1 - x % 2) * 2 ^ n = 2 ^ n := by
      rw [← Nat.add_mul, hbit, Nat.one_mul]
    have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
    omega

/-- Key FIPS 204 Alg 41/42 index pairing: for every layer `s < 8` and butterfly block `i < 2^s`,
`BitRev_8(2^s + i) + BitRev_8(2^(s+1) - 1 - i) = 256`. -/
theorem bitrev8_inv_pair (s i : Nat) (hs : s < 8) (hi : i < 2 ^ s) :
    bitrev8 (2 ^ s + i) + bitrev8 (2 ^ (s + 1) - 1 - i) = 256 := by
  unfold bitrev8
  have h1 : 2 ^ (s + 1) - 1 - i = 2 ^ s + (2 ^ s - 1 - i) := by
    rw [Nat.pow_succ]; omega
  rw [h1, bitrev_pow2_add s 8 i hs hi,
      bitrev_pow2_add s 8 (2 ^ s - 1 - i) hs (by omega)]
  rw [← Nat.mul_add]
  have hc := bitrev_complement s i hi
  have hinner : 2 * bitrev s i + 1 + (2 * bitrev s (2 ^ s - 1 - i) + 1) = 2 ^ (s + 1) := by
    have hpos : 1 ≤ 2 ^ s := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega
  rw [hinner, ← Nat.pow_add]
  have hexp : 8 - 1 - s + (s + 1) = 8 := by omega
  rw [hexp]

/-- Gentleman-Sande twiddle cancellation: for every layer `s < 8` and block `i < 2^s`,
`ZETA_POW_BITREV[2^s + i] * (-ZETA_POW_BITREV[2^(s+1) - 1 - i]) ≡ 1 (mod q)`. -/
theorem zetaPowBitrev_inv_pair (s i : Nat) (hs : s < 8) (hi : i < 2 ^ s) :
    fqMul (zetaPowBitrev (2 ^ s + i)) (fqNeg (zetaPowBitrev (2 ^ (s + 1) - 1 - i))) = 1 := by
  have h1 : 2 ^ s + i ≠ 0 := by
    have : 1 ≤ 2 ^ s := Nat.pow_pos (by decide); omega
  have h2 : 2 ^ (s + 1) - 1 - i ≠ 0 := by
    rw [Nat.pow_succ]; omega
  unfold zetaPowBitrev
  rw [if_neg h1, if_neg h2, fqNeg_mul_right, ← powMod_add,
      bitrev8_inv_pair s i hs hi, zeta_pow_256]
  unfold fqNeg Rust.Q; decide

/-! ## Forward NTT and Inverse NTT (`ntt.rs:56-161`, FIPS 204 Algs 41–42) -/

/-- Layer `s ∈ {0..7}` of forward NTT (`LEN = 2^(7 - s)`, `ITERATIONS = 2^s`, `ntt.rs:56-67`). -/
def nttLayer (s : Nat) (w : Poly) : Poly := fun k =>
  if k % (2 * 2 ^ (7 - s)) < 2 ^ (7 - s) then
    fqAdd (w k) (fqMul (zetaPowBitrev (2 ^ s + k / (2 * 2 ^ (7 - s)))) (w (k + 2 ^ (7 - s))))
  else
    fqSub (w (k - 2 ^ (7 - s))) (fqMul (zetaPowBitrev (2 ^ s + k / (2 * 2 ^ (7 - s)))) (w k))

/-- Layer `s ∈ {0..7}` of inverse NTT (`LEN = 2^(7 - s)`, `ITERATIONS = 2^s`, `ntt.rs:113-127`). -/
def nttInvLayer (s : Nat) (w : Poly) : Poly := fun k =>
  if k % (2 * 2 ^ (7 - s)) < 2 ^ (7 - s) then
    fqAdd (w k) (w (k + 2 ^ (7 - s)))
  else
    fqMul (fqNeg (zetaPowBitrev (2 ^ (s + 1) - 1 - k / (2 * 2 ^ (7 - s)))))
          (fqSub (w (k - 2 ^ (7 - s))) (w k))

/-- First `s` layers of forward NTT (`s = 0..8`). -/
def nttStages : Nat → Poly → Poly
  | 0, w => w
  | s + 1, w => nttLayer s (nttStages s w)

/-- Full 8-layer forward NTT (`ntt.rs:76-90`, FIPS 204 Algorithm 41). -/
def ntt (w : Poly) : Poly := nttStages 8 w

/-- First `s` layers of inverse NTT starting from layer `7` down to `8 - s` (`ntt.rs:142-149`). -/
def nttInvLayers : Nat → Poly → Poly
  | 0, w => w
  | s + 1, w => nttInvLayer (7 - s) (nttInvLayers s w)

/-- Full 8-layer inverse NTT with final `INVERSE_256` scaling (`ntt.rs:136-152`, FIPS 204 Algorithm 42). -/
def nttInv (w : Poly) : Poly := polyScale INVERSE_256 (nttInvLayers 8 w)

private theorem pow2_layer_256 {s : Nat} (hs : s < 8) :
    2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by
  have h1 : 2 * 2 ^ (7 - s) = 2 ^ (8 - s) := by
    have : 8 - s = (7 - s) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [h1, ← Nat.pow_add]
  have h8 : s + (8 - s) = 8 := by omega
  rw [h8]

private theorem nttLayer_wf (s : Nat) (w : Poly) : PolyWF (nttLayer s w) := by
  intro k _
  unfold nttLayer
  split
  · exact fqAdd_lt _ _
  · exact fqSub_lt _ _

private theorem nttInvLayer_wf (s : Nat) (w : Poly) : PolyWF (nttInvLayer s w) := by
  intro k _
  unfold nttInvLayer
  split
  · exact fqAdd_lt _ _
  · exact fqMul_lt _ _

theorem ntt_wf (w : Poly) : PolyWF (ntt w) := nttLayer_wf 7 _

theorem nttInv_wf (w : Poly) : PolyWF (nttInv w) := by
  intro k _; unfold nttInv polyScale; exact fqMul_lt _ _

/-! ## Layer-by-layer round-trip cancellation: `InvNTT(NTT(f)) = f` & `NTT(InvNTT(f̂)) = f̂` -/

private theorem nttInvLayer_nttLayer (s : Nat) (hs : s < 8) (w : Poly) (k : Nat) (hk : k < 256) :
    nttInvLayer s (nttLayer s w) k = fqMul 2 (w k) := by
  unfold nttInvLayer
  have hlen_pos : 0 < 2 ^ (7 - s) := Nat.pow_pos (by decide)
  have h256 : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := pow2_layer_256 hs
  have hblk_lt : k / (2 * 2 ^ (7 - s)) < 2 ^ s := by
    have : (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) < 2 ^ s * (2 * 2 ^ (7 - s)) := by
      have := Nat.div_mul_le_self k (2 * 2 ^ (7 - s)); omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hoff_lt : k % (2 * 2 ^ (7 - s)) < 2 * 2 ^ (7 - s) := Nat.mod_lt k (by omega)
  have hpair := zetaPowBitrev_inv_pair s (k / (2 * 2 ^ (7 - s))) hs hblk_lt
  by_cases hlt : k % (2 * 2 ^ (7 - s)) < 2 ^ (7 - s)
  · simp only [hlt, ↓reduceIte]
    have hk_eq : k = (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) + k % (2 * 2 ^ (7 - s)) :=
      (Nat.div_add_mod' k (2 * 2 ^ (7 - s))).symm
    have hk_add : k + 2 ^ (7 - s) =
        (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) + (k % (2 * 2 ^ (7 - s)) + 2 ^ (7 - s)) := by
      omega
    have hk_blk : (k + 2 ^ (7 - s)) / (2 * 2 ^ (7 - s)) = k / (2 * 2 ^ (7 - s)) := by
      rw [hk_add]; exact mul_right_add_div (by omega) (by omega)
    have hk_off : (k + 2 ^ (7 - s)) % (2 * 2 ^ (7 - s)) = k % (2 * 2 ^ (7 - s)) + 2 ^ (7 - s) := by
      rw [hk_add]; exact mul_right_add_mod (by omega)
    have hnot : ¬ (k % (2 * 2 ^ (7 - s)) + 2 ^ (7 - s) < 2 ^ (7 - s)) := by omega
    unfold nttLayer
    simp only [hlt, ↓reduceIte, hk_blk, hk_off, hnot, Nat.add_sub_cancel]
    exact fqAdd_sub_cancel (w k) (fqMul (zetaPowBitrev (2 ^ s + k / (2 * 2 ^ (7 - s)))) (w (k + 2 ^ (7 - s))))
  · simp only [hlt, ↓reduceIte]
    have hk_eq : k = (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) + k % (2 * 2 ^ (7 - s)) :=
      (Nat.div_add_mod' k (2 * 2 ^ (7 - s))).symm
    have hge : 2 ^ (7 - s) ≤ k := by omega
    have hk_sub : k - 2 ^ (7 - s) =
        (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) + (k % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s)) := by
      omega
    have hk_blk : (k - 2 ^ (7 - s)) / (2 * 2 ^ (7 - s)) = k / (2 * 2 ^ (7 - s)) := by
      rw [hk_sub]; exact mul_right_add_div (by omega) (by omega)
    have hk_off : (k - 2 ^ (7 - s)) % (2 * 2 ^ (7 - s)) = k % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s) := by
      rw [hk_sub]; exact mul_right_add_mod (by omega)
    have hlt' : k % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s) < 2 ^ (7 - s) := by omega
    unfold nttLayer
    simp only [hlt, ↓reduceIte, hk_blk, hk_off, hlt', Nat.sub_add_cancel hge]
    rw [fqSub_add_sub_cancel]
    have hrearr : fqMul (fqNeg (zetaPowBitrev (2 ^ (s + 1) - 1 - k / (2 * 2 ^ (7 - s)))))
                        (fqMul 2 (fqMul (zetaPowBitrev (2 ^ s + k / (2 * 2 ^ (7 - s)))) (w k))) =
                  fqMul 2 (fqMul (fqMul (zetaPowBitrev (2 ^ s + k / (2 * 2 ^ (7 - s))))
                                        (fqNeg (zetaPowBitrev (2 ^ (s + 1) - 1 - k / (2 * 2 ^ (7 - s)))))) (w k)) := by
      rw [← fqMul_assoc, fqMul_comm (fqNeg _) 2, fqMul_assoc 2, ← fqMul_assoc (fqNeg _),
          fqMul_comm (fqNeg _) (zetaPowBitrev _)]
    rw [hrearr, hpair, fqMul_comm 1 (w k)]
    unfold fqMul
    rw [Nat.mul_one, Nat.mul_mod_mod]

private theorem nttLayer_nttInvLayer (s : Nat) (hs : s < 8) (w : Poly) (k : Nat) (hk : k < 256) :
    nttLayer s (nttInvLayer s w) k = fqMul 2 (w k) := by
  unfold nttLayer
  have hlen_pos : 0 < 2 ^ (7 - s) := Nat.pow_pos (by decide)
  have h256 : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := pow2_layer_256 hs
  have hblk_lt : k / (2 * 2 ^ (7 - s)) < 2 ^ s := by
    have : (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) < 2 ^ s * (2 * 2 ^ (7 - s)) := by
      have := Nat.div_mul_le_self k (2 * 2 ^ (7 - s)); omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hoff_lt : k % (2 * 2 ^ (7 - s)) < 2 * 2 ^ (7 - s) := Nat.mod_lt k (by omega)
  have hpair := zetaPowBitrev_inv_pair s (k / (2 * 2 ^ (7 - s))) hs hblk_lt
  by_cases hlt : k % (2 * 2 ^ (7 - s)) < 2 ^ (7 - s)
  · simp only [hlt, ↓reduceIte]
    have hk_eq : k = (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) + k % (2 * 2 ^ (7 - s)) :=
      (Nat.div_add_mod' k (2 * 2 ^ (7 - s))).symm
    have hk_add : k + 2 ^ (7 - s) =
        (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) + (k % (2 * 2 ^ (7 - s)) + 2 ^ (7 - s)) := by
      omega
    have hk_blk : (k + 2 ^ (7 - s)) / (2 * 2 ^ (7 - s)) = k / (2 * 2 ^ (7 - s)) := by
      rw [hk_add]; exact mul_right_add_div (by omega) (by omega)
    have hk_off : (k + 2 ^ (7 - s)) % (2 * 2 ^ (7 - s)) = k % (2 * 2 ^ (7 - s)) + 2 ^ (7 - s) := by
      rw [hk_add]; exact mul_right_add_mod (by omega)
    have hnot : ¬ (k % (2 * 2 ^ (7 - s)) + 2 ^ (7 - s) < 2 ^ (7 - s)) := by omega
    unfold nttInvLayer
    simp only [hlt, ↓reduceIte, hk_blk, hk_off, hnot, Nat.add_sub_cancel]
    rw [← fqMul_assoc, hpair, fqMul_one_left (fqSub_lt _ _)]
    exact fqAdd_sub_cancel (w k) (w (k + 2 ^ (7 - s)))
  · simp only [hlt, ↓reduceIte]
    have hk_eq : k = (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) + k % (2 * 2 ^ (7 - s)) :=
      (Nat.div_add_mod' k (2 * 2 ^ (7 - s))).symm
    have hge : 2 ^ (7 - s) ≤ k := by omega
    have hk_sub : k - 2 ^ (7 - s) =
        (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) + (k % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s)) := by
      omega
    have hk_blk : (k - 2 ^ (7 - s)) / (2 * 2 ^ (7 - s)) = k / (2 * 2 ^ (7 - s)) := by
      rw [hk_sub]; exact mul_right_add_div (by omega) (by omega)
    have hk_off : (k - 2 ^ (7 - s)) % (2 * 2 ^ (7 - s)) = k % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s) := by
      rw [hk_sub]; exact mul_right_add_mod (by omega)
    have hlt' : k % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s) < 2 ^ (7 - s) := by omega
    unfold nttInvLayer
    simp only [hlt, ↓reduceIte, hk_off, hlt']
    rw [Nat.sub_add_cancel hge, ← fqMul_assoc, hpair, fqMul_one_left (fqSub_lt _ _)]
    exact fqSub_add_sub_cancel (w (k - 2 ^ (7 - s))) (w k)

private theorem nttLayer_scale (s c : Nat) (w : Poly) (k : Nat) :
    nttLayer s (polyScale c w) k = fqMul c (nttLayer s w k) := by
  unfold nttLayer polyScale
  split
  · rw [fqMul_add_distrib, ← fqMul_assoc, fqMul_comm (zetaPowBitrev _) c, fqMul_assoc]
  · rw [fqMul_sub_distrib, ← fqMul_assoc, fqMul_comm (zetaPowBitrev _) c, fqMul_assoc]

private theorem nttInvLayer_scale (s c : Nat) (w : Poly) (k : Nat) :
    nttInvLayer s (polyScale c w) k = fqMul c (nttInvLayer s w k) := by
  unfold nttInvLayer polyScale
  split
  · rw [fqMul_add_distrib]
  · rw [← fqMul_sub_distrib, ← fqMul_assoc, fqMul_comm (fqNeg _) c, fqMul_assoc]

private theorem nttLayer_congr {s : Nat} (hs : s < 8) {f g : Poly} (h : ∀ k, k < 256 → f k = g k) :
    ∀ k, k < 256 → nttLayer s f k = nttLayer s g k := by
  intro k hk
  unfold nttLayer
  have h256 : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := pow2_layer_256 hs
  split
  · rename_i hlt
    have hk_eq : k = (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) + k % (2 * 2 ^ (7 - s)) :=
      (Nat.div_add_mod' k (2 * 2 ^ (7 - s))).symm
    have hblk : k / (2 * 2 ^ (7 - s)) < 2 ^ s := by
      have : (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) < 2 ^ s * (2 * 2 ^ (7 - s)) := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hklen : k + 2 ^ (7 - s) < 256 := by
      have h1 : k / (2 * 2 ^ (7 - s)) + 1 ≤ 2 ^ s := hblk
      have h2 : (k / (2 * 2 ^ (7 - s)) + 1) * (2 * 2 ^ (7 - s)) ≤ 2 ^ s * (2 * 2 ^ (7 - s)) :=
        Nat.mul_le_mul_right (2 * 2 ^ (7 - s)) h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    rw [h k hk, h (k + 2 ^ (7 - s)) hklen]
  · rw [h (k - 2 ^ (7 - s)) (Nat.lt_of_le_of_lt (Nat.sub_le k _) hk), h k hk]

private theorem nttInvLayer_congr {s : Nat} (hs : s < 8) {f g : Poly} (h : ∀ k, k < 256 → f k = g k) :
    ∀ k, k < 256 → nttInvLayer s f k = nttInvLayer s g k := by
  intro k hk
  unfold nttInvLayer
  have h256 : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := pow2_layer_256 hs
  split
  · rename_i hlt
    have hk_eq : k = (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) + k % (2 * 2 ^ (7 - s)) :=
      (Nat.div_add_mod' k (2 * 2 ^ (7 - s))).symm
    have hblk : k / (2 * 2 ^ (7 - s)) < 2 ^ s := by
      have : (k / (2 * 2 ^ (7 - s))) * (2 * 2 ^ (7 - s)) < 2 ^ s * (2 * 2 ^ (7 - s)) := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hklen : k + 2 ^ (7 - s) < 256 := by
      have h1 : k / (2 * 2 ^ (7 - s)) + 1 ≤ 2 ^ s := hblk
      have h2 : (k / (2 * 2 ^ (7 - s)) + 1) * (2 * 2 ^ (7 - s)) ≤ 2 ^ s * (2 * 2 ^ (7 - s)) :=
        Nat.mul_le_mul_right (2 * 2 ^ (7 - s)) h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    rw [h k hk, h (k + 2 ^ (7 - s)) hklen]
  · rw [h (k - 2 ^ (7 - s)) (Nat.lt_of_le_of_lt (Nat.sub_le k _) hk), h k hk]

/-- The forward transform depends only on coefficients in the polynomial domain. -/
theorem ntt_congr {f g : Poly} (h : ∀ k, k < 256 → f k = g k) :
    ∀ k, k < 256 → ntt f k = ntt g k := by
  have stages : ∀ s, s ≤ 8 → ∀ k, k < 256 → nttStages s f k = nttStages s g k := by
    intro s hs
    induction s with
    | zero => exact h
    | succ s ih => exact nttLayer_congr (by omega) (ih (by omega))
  exact stages 8 (Nat.le_refl 8)

/-- The inverse transform depends only on coefficients in the polynomial domain. -/
theorem nttInv_congr {f g : Poly} (h : ∀ k, k < 256 → f k = g k) :
    ∀ k, k < 256 → nttInv f k = nttInv g k := by
  have layers : ∀ t, t ≤ 8 → ∀ k, k < 256 → nttInvLayers t f k = nttInvLayers t g k := by
    intro t ht
    induction t with
    | zero => exact h
    | succ t ih => exact nttInvLayer_congr (by omega) (ih (by omega))
  intro k hk
  unfold nttInv polyScale
  rw [layers 8 (Nat.le_refl 8) k hk]

private theorem nttInvLayers_nttStages (t : Nat) (ht : t ≤ 8) (w : Poly) :
    ∀ k, k < 256 → nttInvLayers t (nttStages 8 w) k = fqMul (2 ^ t) (nttStages (8 - t) w k) := by
  induction t with
  | zero =>
    intro k hk
    change nttStages 8 w k = fqMul 1 (nttStages 8 w k)
    exact (fqMul_one_left (ntt_wf w k hk)).symm
  | succ t ih =>
    intro k hk
    unfold nttInvLayers
    have hstep1 : nttInvLayer (7 - t) (nttInvLayers t (nttStages 8 w)) k =
                  nttInvLayer (7 - t) (polyScale (2 ^ t) (nttStages (8 - t) w)) k :=
      nttInvLayer_congr (by omega) (ih (by omega)) k hk
    rw [hstep1, nttInvLayer_scale]
    have hsub : 8 - t = (7 - t) + 1 := by omega
    rw [hsub, nttStages, nttInvLayer_nttLayer (7 - t) (by omega) _ k hk]
    have hsub2 : 7 - t = 8 - (t + 1) := by omega
    rw [hsub2, ← fqMul_assoc]
    unfold fqMul
    rw [Nat.mod_mul_mod, ← Nat.pow_succ]

private theorem nttStages_nttInvLayers (t : Nat) (ht : t ≤ 8) (w : Poly) :
    ∀ k, k < 256 → nttStages t (nttInvLayers 8 w) k = fqMul (2 ^ t) (nttInvLayers (8 - t) w k) := by
  induction t with
  | zero =>
    intro k hk
    change nttInvLayers 8 w k = fqMul 1 (nttInvLayers 8 w k)
    exact (fqMul_one_left (nttInvLayer_wf 0 _ k hk)).symm
  | succ t ih =>
    intro k hk
    unfold nttStages
    have hstep1 : nttLayer t (nttStages t (nttInvLayers 8 w)) k =
                  nttLayer t (polyScale (2 ^ t) (nttInvLayers (8 - t) w)) k :=
      nttLayer_congr (by omega) (ih (by omega)) k hk
    rw [hstep1, nttLayer_scale]
    have hsub : 8 - t = (7 - t) + 1 := by omega
    rw [hsub, nttInvLayers]
    have h7 : 7 - (7 - t) = t := by omega
    rw [h7, nttLayer_nttInvLayer t (by omega) _ k hk]
    have hsub2 : 7 - t = 8 - (t + 1) := by omega
    rw [hsub2, ← fqMul_assoc]
    unfold fqMul
    rw [Nat.mod_mul_mod, ← Nat.pow_succ]

/-- Exact round-trip correctness: `InvNTT(NTT(f))[k] = f[k]` for all canonical `f` and `k < 256`. -/
theorem nttInv_ntt (f : Poly) (hf : PolyWF f) (k : Nat) (hk : k < 256) :
    nttInv (ntt f) k = f k := by
  unfold nttInv polyScale ntt
  rw [nttInvLayers_nttStages 8 (Nat.le_refl 8) f k hk]
  simp only [Nat.sub_self, nttStages]
  rw [← fqMul_assoc, fqMul_comm INVERSE_256 (2 ^ 8)]
  have h256 : 2 ^ 8 = 256 := by decide
  rw [h256, inv256_mul_256, fqMul_one_left (hf k hk)]

private theorem nttStages_scale (s c : Nat) (w : Poly) (k : Nat) :
    nttStages s (polyScale c w) k = fqMul c (nttStages s w k) := by
  induction s generalizing k with
  | zero => rfl
  | succ s ih =>
    unfold nttStages
    have h1 : nttStages s (polyScale c w) = polyScale c (nttStages s w) := by
      funext j; exact ih j
    rw [h1, nttLayer_scale]

/-- Exact converse round-trip: `NTT(InvNTT(f̂))[k] = f̂[k]` for all canonical `f̂` and `k < 256`. -/
theorem ntt_nttInv (f : Poly) (hf : PolyWF f) (k : Nat) (hk : k < 256) :
    ntt (nttInv f) k = f k := by
  unfold ntt nttInv
  rw [nttStages_scale, nttStages_nttInvLayers 8 (Nat.le_refl 8) f k hk]
  simp only [Nat.sub_self, nttInvLayers]
  rw [← fqMul_assoc, fqMul_comm INVERSE_256 (2 ^ 8)]
  have h256 : 2 ^ 8 = 256 := by decide
  rw [h256, inv256_mul_256, fqMul_one_left (hf k hk)]

/-! ## Linearity of `NTT` and `InvNTT` -/

private theorem nttLayer_add (s : Nat) (f g : Poly) (k : Nat) :
    nttLayer s (polyAdd f g) k = fqAdd (nttLayer s f k) (nttLayer s g k) := by
  unfold nttLayer polyAdd
  split
  · rw [fqMul_add_distrib, fqAdd_sub_interchange]
  · rw [fqMul_add_distrib, fqSub_add_interchange]

private theorem nttLayer_sub (s : Nat) (f g : Poly) (k : Nat) :
    nttLayer s (polySub f g) k = fqSub (nttLayer s f k) (nttLayer s g k) := by
  unfold nttLayer polySub
  split
  · rw [fqMul_sub_distrib, fqAdd_sub_sub_interchange]
  · rw [fqMul_sub_distrib, fqSub_sub_interchange]

private theorem nttInvLayer_add (s : Nat) (f g : Poly) (k : Nat) :
    nttInvLayer s (polyAdd f g) k = fqAdd (nttInvLayer s f k) (nttInvLayer s g k) := by
  unfold nttInvLayer polyAdd
  split
  · exact fqAdd_sub_interchange _ _ _ _
  · rw [fqSub_add_interchange, fqMul_add_distrib]

private theorem nttInvLayer_sub (s : Nat) (f g : Poly) (k : Nat) :
    nttInvLayer s (polySub f g) k = fqSub (nttInvLayer s f k) (nttInvLayer s g k) := by
  unfold nttInvLayer polySub
  split
  · exact fqAdd_sub_sub_interchange _ _ _ _
  · rw [fqSub_sub_interchange, fqMul_sub_distrib]

/-- Forward NTT is additive: `NTT(f + g)[k] = NTT(f)[k] + NTT(g)[k] (mod q)`. -/
theorem ntt_add (f g : Poly) (k : Nat) :
    ntt (polyAdd f g) k = polyAdd (ntt f) (ntt g) k := by
  unfold ntt
  have h : ∀ s k, nttStages s (polyAdd f g) k = polyAdd (nttStages s f) (nttStages s g) k := by
    intro s
    induction s with
    | zero => intro k; rfl
    | succ s ih =>
      intro k
      unfold nttStages
      have heq : nttStages s (polyAdd f g) = polyAdd (nttStages s f) (nttStages s g) := by
        funext j; exact ih j
      rw [heq, nttLayer_add]; rfl
  exact h 8 k

/-- Forward NTT is subtractive: `NTT(f - g)[k] = NTT(f)[k] - NTT(g)[k] (mod q)`. -/
theorem ntt_sub (f g : Poly) (k : Nat) :
    ntt (polySub f g) k = polySub (ntt f) (ntt g) k := by
  unfold ntt
  have h : ∀ s k, nttStages s (polySub f g) k = polySub (nttStages s f) (nttStages s g) k := by
    intro s
    induction s with
    | zero => intro k; rfl
    | succ s ih =>
      intro k
      unfold nttStages
      have heq : nttStages s (polySub f g) = polySub (nttStages s f) (nttStages s g) := by
        funext j; exact ih j
      rw [heq, nttLayer_sub]; rfl
  exact h 8 k

/-- Inverse NTT is additive: `InvNTT(f̂ + ĝ)[k] = InvNTT(f̂)[k] + InvNTT(ĝ)[k] (mod q)`. -/
theorem nttInv_add (f g : Poly) (k : Nat) :
    nttInv (polyAdd f g) k = polyAdd (nttInv f) (nttInv g) k := by
  have h : ∀ s k, nttInvLayers s (polyAdd f g) k = polyAdd (nttInvLayers s f) (nttInvLayers s g) k := by
    intro s
    induction s with
    | zero => intro k; rfl
    | succ s ih =>
      intro k
      unfold nttInvLayers
      have heq : nttInvLayers s (polyAdd f g) = polyAdd (nttInvLayers s f) (nttInvLayers s g) := by
        funext j; exact ih j
      rw [heq, nttInvLayer_add]; rfl
  change fqMul INVERSE_256 (nttInvLayers 8 (polyAdd f g) k) =
         fqAdd (fqMul INVERSE_256 (nttInvLayers 8 f k)) (fqMul INVERSE_256 (nttInvLayers 8 g k))
  rw [h 8 k]
  exact fqMul_add_distrib _ _ _

/-- Inverse NTT is subtractive: `InvNTT(f̂ - ĝ)[k] = InvNTT(f̂)[k] - InvNTT(ĝ)[k] (mod q)`. -/
theorem nttInv_sub (f g : Poly) (k : Nat) :
    nttInv (polySub f g) k = polySub (nttInv f) (nttInv g) k := by
  have h : ∀ s k, nttInvLayers s (polySub f g) k = polySub (nttInvLayers s f) (nttInvLayers s g) k := by
    intro s
    induction s with
    | zero => intro k; rfl
    | succ s ih =>
      intro k
      unfold nttInvLayers
      have heq : nttInvLayers s (polySub f g) = polySub (nttInvLayers s f) (nttInvLayers s g) := by
        funext j; exact ih j
      rw [heq, nttInvLayer_sub]; rfl
  change fqMul INVERSE_256 (nttInvLayers 8 (polySub f g) k) =
         fqSub (fqMul INVERSE_256 (nttInvLayers 8 f k)) (fqMul INVERSE_256 (nttInvLayers 8 g k))
  rw [h 8 k]
  exact fqMul_sub_distrib _ _ _

/-! ## Exact Evaluation Theorem (FIPS 204 §7.5) & Negacyclic Convolution -/

/-- Stage-`s` root exponent for block `i`: `2^(8 - s) * (2 * BitRev_s(i) + 1)`. -/
private def stageExp (s i : Nat) : Nat := 2 ^ (8 - s) * (2 * bitrev s i + 1)

private theorem stageExp_even (s i : Nat) (hs : s < 8) :
    2 * stageExp (s + 1) (2 * i) = stageExp s i := by
  unfold stageExp
  rw [bitrev_two_mul]
  have hpow : 2 ^ (8 - s) = 2 * 2 ^ (8 - (s + 1)) := by
    have : 8 - s = (8 - (s + 1)) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.mul_assoc]

private theorem stageExp_odd (s i : Nat) (hs : s < 8) :
    stageExp (s + 1) (2 * i + 1) = 256 + stageExp (s + 1) (2 * i) := by
  unfold stageExp
  rw [bitrev_two_mul_add_one, bitrev_two_mul]
  have hpow : 2 ^ (8 - (s + 1)) * (2 * 2 ^ s) = 256 := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (8 - (s + 1))) 2, Nat.mul_assoc, ← Nat.pow_add]
    have h7 : 8 - (s + 1) + s = 7 := by omega
    rw [h7]
  have hlin : 2 * (2 ^ s + bitrev s i) + 1 = 2 * 2 ^ s + (2 * bitrev s i + 1) := by omega
  rw [hlin, Nat.mul_add, hpow]

private theorem zetaPowBitrev_eq_stageExp (s i : Nat) (hs : s < 8) (hi : i < 2 ^ s) :
    zetaPowBitrev (2 ^ s + i) = powMod ZETA (stageExp (s + 1) (2 * i)) := by
  have hne : 2 ^ s + i ≠ 0 := by have := Nat.pow_pos (a := 2) (n := s) (by decide); omega
  unfold zetaPowBitrev bitrev8 stageExp
  rw [if_neg hne, bitrev_pow2_add s 8 i hs hi, bitrev_two_mul]
  have : 8 - 1 - s = 8 - (s + 1) := by omega
  rw [this]

private theorem nttStages_invariant (s : Nat) (hs : s ≤ 8) (f : Poly) (hf : PolyWF f) :
    ∀ i j, i < 2 ^ s → j < 2 ^ (8 - s) →
      nttStages s f (i * 2 ^ (8 - s) + j) =
        fqSum (2 ^ s) (fun q => fqMul (f (q * 2 ^ (8 - s) + j))
                                       (powMod (powMod ZETA (stageExp s i)) q)) := by
  induction s with
  | zero =>
    intro i j hi hj
    have hi0 : i = 0 := by omega
    subst hi0
    have hj256 : j < 256 := hj
    simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, nttStages, fqSum, powMod]
    rw [fqMul_one_right (hf j hj256), Nat.mod_eq_of_lt (hf j hj256)]
  | succ s ih =>
    intro i j hi hj
    unfold nttStages nttLayer
    have hlen_eq : 2 ^ (8 - (s + 1)) = 2 ^ (7 - s) := by
      have : 8 - (s + 1) = 7 - s := by omega
      rw [this]
    have h2len : 2 ^ (8 - s) = 2 * 2 ^ (7 - s) := by
      have : 8 - s = (7 - s) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hlen_pos : 0 < 2 ^ (7 - s) := Nat.pow_pos (by decide)
    rw [hlen_eq] at hj ⊢
    have hb_lt : i / 2 < 2 ^ s := by rw [Nat.pow_succ] at hi; omega
    have hz_sq : powMod (powMod ZETA (stageExp (s + 1) (2 * (i / 2)))) 2 =
                 powMod ZETA (stageExp s (i / 2)) := by
      rw [← powMod_mul, Nat.mul_comm, stageExp_even s (i / 2) (by omega)]
    have hz_even : ∀ q, powMod (powMod ZETA (stageExp (s + 1) (2 * (i / 2)))) (2 * q) =
                        powMod (powMod ZETA (stageExp s (i / 2))) q := by
      intro q; rw [powMod_mul, hz_sq]
    have hz_odd : ∀ q, powMod (powMod ZETA (stageExp (s + 1) (2 * (i / 2)))) (2 * q + 1) =
                       fqMul (powMod ZETA (stageExp (s + 1) (2 * (i / 2))))
                             (powMod (powMod ZETA (stageExp s (i / 2))) q) := by
      intro q
      rw [powMod_add, hz_even, fqMul_comm]
      have h1 : powMod (powMod ZETA (stageExp (s + 1) (2 * (i / 2)))) 1 =
                powMod ZETA (stageExp (s + 1) (2 * (i / 2))) := by
        rw [powMod_succ]; change fqMul 1 _ = _; exact fqMul_one_left (powMod_lt _ _)
      rw [h1]
    by_cases heven : i % 2 = 0
    · have hi_eq : i = 2 * (i / 2) := by omega
      have hidx : i * 2 ^ (7 - s) + j = (i / 2) * (2 * 2 ^ (7 - s)) + j := by
        calc i * 2 ^ (7 - s) + j = (2 * (i / 2)) * 2 ^ (7 - s) + j := by rw [← hi_eq]
          _ = (i / 2) * (2 * 2 ^ (7 - s)) + j := by ac_rfl
      have hblk : (i * 2 ^ (7 - s) + j) / (2 * 2 ^ (7 - s)) = i / 2 := by
        rw [hidx]; exact mul_right_add_div (by omega) (by omega)
      have hoff : (i * 2 ^ (7 - s) + j) % (2 * 2 ^ (7 - s)) = j := by
        rw [hidx]; exact mul_right_add_mod (by omega)
      simp only [hblk, hoff, hj, ↓reduceIte]
      rw [zetaPowBitrev_eq_stageExp s (i / 2) (by omega) hb_lt]
      rw [hidx, Nat.add_assoc, ← h2len]
      rw [ih (by omega) (i / 2) j hb_lt (by omega),
          ih (by omega) (i / 2) (j + 2 ^ (7 - s)) hb_lt (by omega)]
      have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      have hst : stageExp (s + 1) i = stageExp (s + 1) (2 * (i / 2)) := by rw [← hi_eq]
      rw [hpow2, fqSum_even_odd, fqSum_mul_left, hst]
      congr 1
      · apply fqSum_congr; intro q _
        rw [h2len, hz_even]
        have : q * (2 * 2 ^ (7 - s)) + j = 2 * q * 2 ^ (7 - s) + j := by ac_rfl
        rw [this]
      · apply fqSum_congr; intro q _
        rw [h2len, hz_odd, ← fqMul_assoc,
            fqMul_comm (powMod ZETA (stageExp (s + 1) (2 * (i / 2)))) (f _), fqMul_assoc]
        have : q * (2 * 2 ^ (7 - s)) + (j + 2 ^ (7 - s)) = (2 * q + 1) * 2 ^ (7 - s) + j := by
          have hmul : q * (2 * 2 ^ (7 - s)) = 2 * q * 2 ^ (7 - s) := by ac_rfl
          rw [Nat.add_mul, Nat.one_mul, hmul]; omega
        rw [this]
    · have hi_eq : i = 2 * (i / 2) + 1 := by omega
      have hidx : i * 2 ^ (7 - s) + j = (i / 2) * (2 * 2 ^ (7 - s)) + (j + 2 ^ (7 - s)) := by
        calc i * 2 ^ (7 - s) + j = (2 * (i / 2) + 1) * 2 ^ (7 - s) + j := by rw [← hi_eq]
          _ = 2 * (i / 2) * 2 ^ (7 - s) + 2 ^ (7 - s) + j := by rw [Nat.add_mul, Nat.one_mul]
          _ = (i / 2) * (2 * 2 ^ (7 - s)) + (j + 2 ^ (7 - s)) := by
            have : 2 * (i / 2) * 2 ^ (7 - s) = (i / 2) * (2 * 2 ^ (7 - s)) := by ac_rfl
            omega
      have hblk : (i * 2 ^ (7 - s) + j) / (2 * 2 ^ (7 - s)) = i / 2 := by
        rw [hidx]; exact mul_right_add_div (by omega) (by omega)
      have hoff : (i * 2 ^ (7 - s) + j) % (2 * 2 ^ (7 - s)) = j + 2 ^ (7 - s) := by
        rw [hidx]; exact mul_right_add_mod (by omega)
      have hnot : ¬ (j + 2 ^ (7 - s) < 2 ^ (7 - s)) := by omega
      simp only [hblk, hoff, hnot, ↓reduceIte]
      rw [zetaPowBitrev_eq_stageExp s (i / 2) (by omega) hb_lt]
      have hidx_sub : i * 2 ^ (7 - s) + j - 2 ^ (7 - s) = (i / 2) * (2 * 2 ^ (7 - s)) + j := by omega
      rw [hidx_sub, hidx, ← h2len]
      rw [ih (by omega) (i / 2) j hb_lt (by omega),
          ih (by omega) (i / 2) (j + 2 ^ (7 - s)) hb_lt (by omega)]
      have hz_neg : powMod ZETA (stageExp (s + 1) i) =
                    fqNeg (powMod ZETA (stageExp (s + 1) (2 * (i / 2)))) := by
        have hst : stageExp (s + 1) i = stageExp (s + 1) (2 * (i / 2) + 1) := by rw [← hi_eq]
        rw [hst, stageExp_odd s (i / 2) (by omega), powMod_add, zeta_pow_256,
            fqMul_comm, fqMul_neg_one]
      have hnz_sq : powMod (fqNeg (powMod ZETA (stageExp (s + 1) (2 * (i / 2))))) 2 =
                    powMod ZETA (stageExp s (i / 2)) := by
        have h2 : ∀ x, x < Rust.Q → powMod x 2 = fqMul x x := fun x hx => by
          rw [powMod_succ, powMod_succ]; change fqMul (fqMul 1 x) x = fqMul x x
          rw [fqMul_one_left hx]
        rw [h2 _ (fqNeg_lt _), fqNeg_mul_left, fqNeg_mul_right, fqNeg_neg,
            ← h2 _ (powMod_lt _ _), hz_sq, Nat.mod_eq_of_lt (powMod_lt _ _)]
      have hnz_even : ∀ q, powMod (fqNeg (powMod ZETA (stageExp (s + 1) (2 * (i / 2))))) (2 * q) =
                           powMod (powMod ZETA (stageExp s (i / 2))) q := by
        intro q; rw [powMod_mul, hnz_sq]
      have hnz_odd : ∀ q, powMod (fqNeg (powMod ZETA (stageExp (s + 1) (2 * (i / 2))))) (2 * q + 1) =
                          fqNeg (fqMul (powMod ZETA (stageExp (s + 1) (2 * (i / 2))))
                                       (powMod (powMod ZETA (stageExp s (i / 2))) q)) := by
        intro q
        rw [powMod_add, hnz_even, fqMul_comm]
        have h1 : powMod (fqNeg (powMod ZETA (stageExp (s + 1) (2 * (i / 2))))) 1 =
                  fqNeg (powMod ZETA (stageExp (s + 1) (2 * (i / 2)))) := by
          rw [powMod_succ]; change fqMul 1 _ = _; exact fqMul_one_left (fqNeg_lt _)
        rw [h1, fqNeg_mul_left]
      have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow2, fqSum_even_odd, fqSub_eq_add_neg, fqSum_mul_left, ← fqSum_neg, hz_neg]
      congr 1
      · apply fqSum_congr; intro q _
        rw [h2len, hnz_even]
        have : q * (2 * 2 ^ (7 - s)) + j = 2 * q * 2 ^ (7 - s) + j := by ac_rfl
        rw [this]
      · apply fqSum_congr; intro q _
        rw [h2len, hnz_odd, fqNeg_mul_right, ← fqMul_assoc,
            fqMul_comm (powMod ZETA (stageExp (s + 1) (2 * (i / 2)))) (f _), fqMul_assoc]
        have : q * (2 * 2 ^ (7 - s)) + (j + 2 ^ (7 - s)) = (2 * q + 1) * 2 ^ (7 - s) + j := by
          have hmul : q * (2 * 2 ^ (7 - s)) = 2 * q * 2 ^ (7 - s) := by ac_rfl
          rw [Nat.add_mul, Nat.one_mul, hmul]; omega
        rw [this]

/-- Exact FIPS 204 §7.5 evaluation formula:
`NTT(f)[k] = ∑_{j=0}^{255} f[j] · ζ^{(2 · BitRev_8(k) + 1) · j} (mod q)` for all `k < 256`. -/
theorem ntt_eq_polyEval (f : Poly) (hf : PolyWF f) (k : Nat) (hk : k < 256) :
    ntt f k = polyEval f (powMod ZETA (2 * bitrev8 k + 1)) := by
  have h := nttStages_invariant 8 (Nat.le_refl 8) f hf k 0 (by simpa using hk) (by decide)
  unfold ntt polyEval
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at h
  rw [h]
  apply fqSum_congr; intro q _
  unfold stageExp bitrev8
  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul]

/-- Evaluation at any root `r` with `r^256 ≡ -1 (mod q)` turns negacyclic multiplication
into pointwise multiplication modulo `q`. -/
theorem polyEval_mulNegacyclic (f g : Poly) (r : Nat) (hr : powMod r 256 = Rust.Q - 1) :
    polyEval (polyMulNegacyclic f g) r = fqMul (polyEval f r) (polyEval g r) := by
  unfold polyEval polyMulNegacyclic
  have h1 : fqSum 256 (fun t => fqMul (fqSum 256 (fun i =>
              if i ≤ t then fqMul (f i) (g (t - i))
              else fqNeg (fqMul (f i) (g (t + 256 - i))))) (powMod r t)) =
            fqSum 256 (fun i => fqSum 256 (fun t =>
              fqMul (if i ≤ t then fqMul (f i) (g (t - i))
                     else fqNeg (fqMul (f i) (g (t + 256 - i)))) (powMod r t))) := by
    rw [← fqSum_comm]
    apply fqSum_congr; intro t _
    exact fqSum_mul_right (powMod r t) 256 _
  rw [h1, fqSum_mul_right]
  apply fqSum_congr; intro i hi
  rw [fqMul_comm (fqMul (f i) (powMod r i)), fqSum_mul_right]
  have hsplit_lhs : 256 = i + (256 - i) := by omega
  have hsplit_rhs : 256 = (256 - i) + i := by omega
  have hlhs := fqSum_split i (256 - i) (fun t =>
    fqMul (if i ≤ t then fqMul (f i) (g (t - i))
           else fqNeg (fqMul (f i) (g (t + 256 - i)))) (powMod r t))
  rw [← hsplit_lhs] at hlhs
  have hrhs := fqSum_split (256 - i) i (fun j =>
    fqMul (fqMul (g j) (powMod r j)) (fqMul (f i) (powMod r i)))
  rw [← hsplit_rhs] at hrhs
  rw [hlhs, hrhs]
  rw [fqAdd_comm (fqSum (256 - i) _)]
  congr 1
  · apply fqSum_congr; intro t ht
    have hnot : ¬ (i ≤ t) := by omega
    rw [if_neg hnot]
    have hidx : t + 256 - i = 256 - i + t := by omega
    rw [hidx, fqNeg_mul_left]
    have hexp : (256 - i + t) + i = t + 256 := by omega
    have hr_shift : fqMul (powMod r (256 - i + t)) (powMod r i) = fqNeg (powMod r t) := by
      rw [← powMod_add, hexp, powMod_add, hr, fqMul_neg_one]
    have hrearr : fqMul (fqMul (g (256 - i + t)) (powMod r (256 - i + t)))
                        (fqMul (f i) (powMod r i)) =
                  fqMul (fqMul (f i) (g (256 - i + t)))
                        (fqMul (powMod r (256 - i + t)) (powMod r i)) := by
      rw [fqMul_assoc (g _), ← fqMul_assoc (powMod r _), fqMul_comm (powMod r _) (f i),
          fqMul_assoc (f i), ← fqMul_assoc (g _), fqMul_comm (g _) (f i)]
    rw [hrearr, hr_shift, fqNeg_mul_right]
  · apply fqSum_congr; intro j _
    have hle : i ≤ i + j := by omega
    rw [if_pos hle, Nat.add_sub_cancel_left, powMod_add]
    have hrearr : fqMul (fqMul (g j) (powMod r j)) (fqMul (f i) (powMod r i)) =
                  fqMul (fqMul (f i) (g j)) (fqMul (powMod r i) (powMod r j)) := by
      rw [fqMul_assoc (g j), ← fqMul_assoc (powMod r j), fqMul_comm (powMod r j) (f i),
          fqMul_assoc (f i), ← fqMul_assoc (g j), fqMul_comm (g j) (f i),
          fqMul_comm (powMod r j) (powMod r i)]
    exact hrearr.symm

/-- Forward NTT is a ring homomorphism from `ℤ_q[X]/(X^256+1)` to pointwise `ℤ_q^256`:
`NTT(f *_{X^256+1} g)[k] = NTT(f)[k] * NTT(g)[k] (mod q)`. -/
theorem ntt_polyMulNegacyclic (f g : Poly) (hf : PolyWF f) (hg : PolyWF g) (k : Nat) (hk : k < 256) :
    ntt (polyMulNegacyclic f g) k = multiplyNtt (ntt f) (ntt g) k := by
  have hfg_wf : PolyWF (polyMulNegacyclic f g) := fun t _ => fqSum_lt 256 _
  unfold multiplyNtt
  rw [ntt_eq_polyEval _ hfg_wf k hk, ntt_eq_polyEval f hf k hk, ntt_eq_polyEval g hg k hk]
  exact polyEval_mulNegacyclic f g _ (zeta_odd_pow_256 (bitrev8 k))

/-- Main NTT Convolution Theorem (FIPS 204 §7.5, `ntt.rs`):
`InvNTT(MultiplyNTT(NTT(f), NTT(g))) = f *_{X^256+1} g` in `ℤ_q[X]/(X^256 + 1)`. -/
theorem nttInv_multiplyNtt (f g : Poly) (hf : PolyWF f) (hg : PolyWF g) (k : Nat) (hk : k < 256) :
    nttInv (multiplyNtt (ntt f) (ntt g)) k = polyMulNegacyclic f g k := by
  have hfg_wf : PolyWF (polyMulNegacyclic f g) := fun t _ => fqSum_lt 256 _
  have hcongr : ∀ j, j < 256 → multiplyNtt (ntt f) (ntt g) j = ntt (polyMulNegacyclic f g) j :=
    fun j hj => (ntt_polyMulNegacyclic f g hf hg j hj).symm
  exact (nttInv_congr hcongr k hk).trans (nttInv_ntt _ hfg_wf k hk)

/-! ## Checked-Arithmetic Rust Model (`ntt.rs:56-174`) & Panic-Freedom -/

/-- Bounds-checked lookup into `ZETA_POW_BITREV[m]` (`m < 256`). -/
def rustZetaLookup (m : Nat) : Option Nat :=
  if m < 256 then some (zetaPowBitrev m) else none

/-- Single checked Cooley-Tukey butterfly step on `(w[j], w[j + len])` (`ntt.rs:62-64`). -/
def rustNttButterfly (len z : Nat) (w : Poly) (j : Nat) : Option Poly := do
  let t ← rustElemMul z (w (j + len))
  let hi ← Rust.elemSub (w j) t
  let lo ← Rust.elemAdd (w j) t
  some (Rust.upd (Rust.upd w (j + len) hi) j lo)

/-- Checked inner butterfly loop `for j in start..(start + len)` (`ntt.rs:61-65`). -/
def rustNttBlock (len start z : Nat) (w : Poly) : Option Poly :=
  (List.range' start len).foldlM (rustNttButterfly len z) w

/-- Checked `ntt_layer::<LEN, ITERATIONS>` (`ntt.rs:56-67`) for stage `s ∈ {0..7}`. -/
def rustNttLayer (s : Nat) (st : Poly × Nat) : Option (Poly × Nat) :=
  (List.range (2 ^ s)).foldlM (fun (w, m) i => do
    let z ← rustZetaLookup (m + 1)
    let w' ← rustNttBlock (2 ^ (7 - s)) (i * 2 * 2 ^ (7 - s)) z w
    some (w', m + 1)) st

/-- Checked full forward NTT (`ntt.rs:76-90`, FIPS 204 Algorithm 41). -/
def rustNtt (w : Poly) : Option Poly := do
  let st ← (List.range 8).foldlM (fun st s => rustNttLayer s st) (w, 0)
  some st.1

/-- Single checked Gentleman-Sande inverse butterfly step (`ntt.rs:122-124`). -/
def rustNttInvButterfly (len z : Nat) (w : Poly) (j : Nat) : Option Poly := do
  let lo ← Rust.elemAdd (w j) (w (j + len))
  let diff ← Rust.elemSub (w j) (w (j + len))
  let hi ← rustElemMul z diff
  some (Rust.upd (Rust.upd w j lo) (j + len) hi)

/-- Checked inner inverse butterfly loop `for j in start..(start + len)` (`ntt.rs:121-125`). -/
def rustNttInvBlock (len start z : Nat) (w : Poly) : Option Poly :=
  (List.range' start len).foldlM (rustNttInvButterfly len z) w

/-- Checked `ntt_inverse_layer::<LEN, ITERATIONS>` (`ntt.rs:113-127`) for stage `s ∈ {0..7}`. -/
def rustNttInvLayer (s : Nat) (st : Poly × Nat) : Option (Poly × Nat) :=
  (List.range (2 ^ s)).foldlM (fun (w, m) i => do
    let m' ← Rust.sub32 m 1
    let raw ← rustZetaLookup m'
    let z ← rustElemNeg raw
    let w' ← rustNttInvBlock (2 ^ (7 - s)) (i * 2 * 2 ^ (7 - s)) z w
    some (w', m')) st

/-- Checked full inverse NTT (`ntt.rs:136-152`, FIPS 204 Algorithm 42). -/
def rustNttInv (w : Poly) : Option Poly := do
  let st ← (List.range 8).foldlM (fun st idx => rustNttInvLayer (7 - idx) st) (w, 256)
  (List.range 256).foldlM (fun acc i => do
    let v ← rustElemMul INVERSE_256 (st.1 i)
    some (Rust.upd acc i v)) st.1

/-- Checked `MultiplyNTT` (`ntt.rs:165-173`, FIPS 204 Algorithm 45). -/
def rustMultiplyNtt (lhs rhs : Poly) : Option Poly :=
  (List.range 256).foldlM (fun acc i => do
    let v ← rustElemMul (lhs i) (rhs i)
    some (Rust.upd acc i v)) (fun _ => 0)

/-! ### Equivalence of checked Rust NTT loops to closed-form `ntt` / `nttInv` / `multiplyNtt` -/

private theorem range'_succ_end (s n : Nat) :
    List.range' s (n + 1) = List.range' s n ++ [s + n] := by
  simpa using List.range'_concat (s := s) (n := n) (step := 1)

private theorem rustNttBlock_eq (len start z : Nat) (hz : z < Rust.Q)
    (n : Nat) (hn : n ≤ len) (hbound : start + len + n ≤ 256)
    (w : Poly) (hw : PolyWF w) :
    ∃ w', (List.range' start n).foldlM (rustNttButterfly len z) w = some w' ∧
      PolyWF w' ∧
      ∀ k, w' k =
        if start ≤ k ∧ k < start + n then fqAdd (w k) (fqMul z (w (k + len)))
        else if start + len ≤ k ∧ k < start + len + n then fqSub (w (k - len)) (fqMul z (w k))
        else w k := by
  induction n with
  | zero =>
    refine ⟨w, rfl, hw, fun k => ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]
  | succ n ih =>
    rcases ih (by omega) (by omega) with ⟨w1, hfold, hw1, hspec⟩
    rw [range'_succ_end, List.foldlM_append, hfold, opt_bind_some]
    simp only [List.foldlM_cons, List.foldlM_nil]
    have h1 : w1 (start + n) = w (start + n) := by
      rw [hspec]; rw [if_neg (by omega), if_neg (by omega)]
    have h2 : w1 (start + n + len) = w (start + n + len) := by
      rw [hspec]; rw [if_neg (by omega), if_neg (by omega)]
    have hlt1 : w1 (start + n) < Rust.Q := hw1 (start + n) (by omega)
    have hlt2 : w1 (start + n + len) < Rust.Q := hw1 (start + n + len) (by omega)
    unfold rustNttButterfly
    rw [rustElemMul_eq hz hlt2, opt_bind_some,
        rustElemSub_eq hlt1 (fqMul_lt _ _), opt_bind_some,
        rustElemAdd_eq hlt1 (fqMul_lt _ _), opt_bind_some]
    refine ⟨_, rfl, ?_, ?_⟩
    · intro k hk
      unfold Rust.upd
      split
      · exact fqAdd_lt _ _
      · split
        · exact fqSub_lt _ _
        · exact hw1 k hk
    · intro k
      unfold Rust.upd
      by_cases hk1 : k = start + n
      · subst hk1
        rw [if_pos rfl, if_pos (by omega), h1, h2]
      · rw [if_neg hk1]
        by_cases hk2 : k = start + n + len
        · subst hk2
          rw [if_pos rfl, if_neg (by omega), if_pos (by omega), h1, h2, Nat.add_sub_cancel]
        · rw [if_neg hk2, hspec k]
          by_cases c1 : start ≤ k ∧ k < start + n
          · have c1' : start ≤ k ∧ k < start + (n + 1) := by omega
            rw [if_pos c1, if_pos c1']
          · have c1' : ¬ (start ≤ k ∧ k < start + (n + 1)) := by omega
            rw [if_neg c1, if_neg c1']
            by_cases c2 : start + len ≤ k ∧ k < start + len + n
            · have c2' : start + len ≤ k ∧ k < start + len + (n + 1) := by omega
              rw [if_pos c2, if_pos c2']
            · have c2' : ¬ (start + len ≤ k ∧ k < start + len + (n + 1)) := by omega
              rw [if_neg c2, if_neg c2']

private theorem rustNttLayer_prefix (s : Nat) (hs : s < 8) (cnt : Nat) (hcnt : cnt ≤ 2 ^ s)
    (w : Poly) (hw : PolyWF w) :
    ∃ w', (List.range cnt).foldlM (fun (w, m) i => do
            let z ← rustZetaLookup (m + 1)
            let w' ← rustNttBlock (2 ^ (7 - s)) (i * 2 * 2 ^ (7 - s)) z w
            some (w', m + 1)) (w, 2 ^ s - 1) = some (w', 2 ^ s - 1 + cnt) ∧
      PolyWF w' ∧
      ∀ k, k < 256 → w' k = if k < cnt * (2 * 2 ^ (7 - s)) then nttLayer s w k else w k := by
  have hlen_pos : 0 < 2 ^ (7 - s) := Nat.pow_pos (by decide)
  have h2s_pos : 1 ≤ 2 ^ s := Nat.pow_pos (by decide)
  have h256 : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := pow2_layer_256 hs
  induction cnt with
  | zero =>
    refine ⟨w, by simp, hw, fun k _ => by simp⟩
  | succ c ih =>
    rcases ih (by omega) with ⟨w1, hfold, hw1, hspec⟩
    rw [List.range_succ, List.foldlM_append, hfold, opt_bind_some]
    simp only [List.foldlM_cons, List.foldlM_nil]
    have hm_eq : 2 ^ s - 1 + c + 1 = 2 ^ s + c := by omega
    have hm_lt : 2 ^ s + c < 256 := by
      have : 2 ^ (s + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at this; omega
    unfold rustZetaLookup
    rw [hm_eq, if_pos hm_lt, opt_bind_some]
    have hstart_eq : c * 2 * 2 ^ (7 - s) = c * (2 * 2 ^ (7 - s)) := Nat.mul_assoc c 2 (2 ^ (7 - s))
    have hbound : c * 2 * 2 ^ (7 - s) + 2 ^ (7 - s) + 2 ^ (7 - s) ≤ 256 := by
      have : (c + 1) * (2 * 2 ^ (7 - s)) ≤ 2 ^ s * (2 * 2 ^ (7 - s)) :=
        Nat.mul_le_mul_right (2 * 2 ^ (7 - s)) hcnt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rcases rustNttBlock_eq (2 ^ (7 - s)) (c * 2 * 2 ^ (7 - s)) (zetaPowBitrev (2 ^ s + c))
            (zetaPowBitrev_lt _) (2 ^ (7 - s)) (Nat.le_refl _) hbound w1 hw1 with
      ⟨w2, hblk, hw2, hblk_spec⟩
    unfold rustNttBlock
    rw [hblk, opt_bind_some]
    have hm_next : 2 ^ s + c = 2 ^ s - 1 + (c + 1) := by omega
    rw [hm_next]
    refine ⟨w2, rfl, hw2, fun k hk => ?_⟩
    rw [hblk_spec k]
    by_cases hlt_c : k < c * (2 * 2 ^ (7 - s))
    · rw [if_neg (by omega), if_neg (by omega), hspec k hk, if_pos hlt_c]
      have hlt_c1 : k < (c + 1) * (2 * 2 ^ (7 - s)) := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [if_pos hlt_c1]
    · by_cases hlt_c1 : k < (c + 1) * (2 * 2 ^ (7 - s))
      · rw [if_pos hlt_c1]
        have hblk_k : k / (2 * 2 ^ (7 - s)) = c := by
          rw [Nat.add_mul, Nat.one_mul] at hlt_c1
          have : k = c * (2 * 2 ^ (7 - s)) + (k - c * (2 * 2 ^ (7 - s))) := by omega
          rw [this]; exact mul_right_add_div (by omega) (by omega)
        have hoff_k : k % (2 * 2 ^ (7 - s)) = k - c * (2 * 2 ^ (7 - s)) := by
          rw [Nat.add_mul, Nat.one_mul] at hlt_c1
          have hk_split : k = c * (2 * 2 ^ (7 - s)) + (k - c * (2 * 2 ^ (7 - s))) := by omega
          calc k % (2 * 2 ^ (7 - s))
              = (c * (2 * 2 ^ (7 - s)) + (k - c * (2 * 2 ^ (7 - s)))) % (2 * 2 ^ (7 - s)) := by rw [← hk_split]
            _ = k - c * (2 * 2 ^ (7 - s)) := mul_right_add_mod (by omega)
        unfold nttLayer
        simp only [hblk_k, hoff_k]
        by_cases hhalf : k < c * 2 * 2 ^ (7 - s) + 2 ^ (7 - s)
        · rw [if_pos (by omega), if_pos (by omega)]
          rw [hspec k hk, if_neg hlt_c,
              hspec (k + 2 ^ (7 - s)) (by rw [Nat.add_mul, Nat.one_mul] at hlt_c1; omega),
              if_neg (by omega)]
        · rw [if_neg (by omega), if_pos (by rw [Nat.add_mul, Nat.one_mul] at hlt_c1; omega),
              if_neg (by omega)]
          rw [hspec (k - 2 ^ (7 - s)) (by omega), if_neg (by omega),
              hspec k hk, if_neg hlt_c]
      · rw [if_neg hlt_c1, if_neg (by rw [Nat.add_mul, Nat.one_mul] at hlt_c1; omega),
            if_neg (by rw [Nat.add_mul, Nat.one_mul] at hlt_c1; omega),
            hspec k hk, if_neg hlt_c]

/-- Checked Rust forward NTT (`ntt.rs:76-90`) is panic-free and equals mathematical `ntt`. -/
theorem rust_ntt_correct (f : Poly) (hf : PolyWF f) :
    ∃ out, rustNtt f = some out ∧ ∀ k, k < 256 → out k = ntt f k := by
  have hstages : ∀ s, s ≤ 8 →
      ∃ out, (List.range s).foldlM (fun st i => rustNttLayer i st) (f, 0) = some (out, 2 ^ s - 1) ∧
        PolyWF out ∧ ∀ k, k < 256 → out k = nttStages s f k := by
    intro s hs
    induction s with
    | zero => exact ⟨f, rfl, hf, fun _ _ => rfl⟩
    | succ s ih =>
      rcases ih (by omega) with ⟨w1, hfold, hw1, hspec⟩
      rw [List.range_succ, List.foldlM_append, hfold, opt_bind_some]
      simp only [List.foldlM_cons, List.foldlM_nil]
      unfold rustNttLayer
      rcases rustNttLayer_prefix s (by omega) (2 ^ s) (Nat.le_refl _) w1 hw1 with
        ⟨w2, hlay, hw2, hspec2⟩
      rw [hlay]
      have hm : 2 ^ s - 1 + 2 ^ s = 2 ^ (s + 1) - 1 := by
        have : 1 ≤ 2 ^ s := Nat.pow_pos (by decide)
        rw [Nat.pow_succ]; omega
      rw [hm]
      have h256 : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := pow2_layer_256 (by omega)
      refine ⟨w2, rfl, hw2, fun k hk => ?_⟩
      rw [hspec2 k hk, h256, if_pos hk]
      unfold nttStages
      exact nttLayer_congr (by omega) hspec k hk
  rcases hstages 8 (Nat.le_refl 8) with ⟨out, hfold, _, hspec⟩
  unfold rustNtt
  rw [hfold]
  exact ⟨out, rfl, hspec⟩

private theorem rustNttInvBlock_eq (len start z : Nat) (hz : z < Rust.Q)
    (n : Nat) (hn : n ≤ len) (hbound : start + len + n ≤ 256)
    (w : Poly) (hw : PolyWF w) :
    ∃ w', (List.range' start n).foldlM (rustNttInvButterfly len z) w = some w' ∧
      PolyWF w' ∧
      ∀ k, w' k =
        if start ≤ k ∧ k < start + n then fqAdd (w k) (w (k + len))
        else if start + len ≤ k ∧ k < start + len + n then fqMul z (fqSub (w (k - len)) (w k))
        else w k := by
  induction n with
  | zero =>
    refine ⟨w, rfl, hw, fun k => ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]
  | succ n ih =>
    rcases ih (by omega) (by omega) with ⟨w1, hfold, hw1, hspec⟩
    rw [range'_succ_end, List.foldlM_append, hfold, opt_bind_some]
    simp only [List.foldlM_cons, List.foldlM_nil]
    have h1 : w1 (start + n) = w (start + n) := by
      rw [hspec]; rw [if_neg (by omega), if_neg (by omega)]
    have h2 : w1 (start + n + len) = w (start + n + len) := by
      rw [hspec]; rw [if_neg (by omega), if_neg (by omega)]
    have hlt1 : w1 (start + n) < Rust.Q := hw1 (start + n) (by omega)
    have hlt2 : w1 (start + n + len) < Rust.Q := hw1 (start + n + len) (by omega)
    unfold rustNttInvButterfly
    rw [rustElemAdd_eq hlt1 hlt2, opt_bind_some,
        rustElemSub_eq hlt1 hlt2, opt_bind_some,
        rustElemMul_eq hz (fqSub_lt _ _), opt_bind_some]
    refine ⟨_, rfl, ?_, ?_⟩
    · intro k hk
      unfold Rust.upd
      split
      · exact fqMul_lt _ _
      · split
        · exact fqAdd_lt _ _
        · exact hw1 k hk
    · intro k
      unfold Rust.upd
      by_cases hk2 : k = start + n + len
      · subst hk2
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega), h1, h2, Nat.add_sub_cancel]
      · rw [if_neg hk2]
        by_cases hk1 : k = start + n
        · subst hk1
          rw [if_pos rfl, if_pos (by omega), h1, h2]
        · rw [if_neg hk1, hspec k]
          by_cases c1 : start ≤ k ∧ k < start + n
          · have c1' : start ≤ k ∧ k < start + (n + 1) := by omega
            rw [if_pos c1, if_pos c1']
          · have c1' : ¬ (start ≤ k ∧ k < start + (n + 1)) := by omega
            rw [if_neg c1, if_neg c1']
            by_cases c2 : start + len ≤ k ∧ k < start + len + n
            · have c2' : start + len ≤ k ∧ k < start + len + (n + 1) := by omega
              rw [if_pos c2, if_pos c2']
            · have c2' : ¬ (start + len ≤ k ∧ k < start + len + (n + 1)) := by omega
              rw [if_neg c2, if_neg c2']

private theorem rustNttInvLayer_prefix (s : Nat) (hs : s < 8) (cnt : Nat) (hcnt : cnt ≤ 2 ^ s)
    (w : Poly) (hw : PolyWF w) :
    ∃ w', (List.range cnt).foldlM (fun (w, m) i => do
            let m' ← Rust.sub32 m 1
            let raw ← rustZetaLookup m'
            let z ← rustElemNeg raw
            let w' ← rustNttInvBlock (2 ^ (7 - s)) (i * 2 * 2 ^ (7 - s)) z w
            some (w', m')) (w, 2 ^ (s + 1)) = some (w', 2 ^ (s + 1) - cnt) ∧
      PolyWF w' ∧
      ∀ k, k < 256 → w' k = if k < cnt * (2 * 2 ^ (7 - s)) then nttInvLayer s w k else w k := by
  have hlen_pos : 0 < 2 ^ (7 - s) := Nat.pow_pos (by decide)
  have h256 : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := pow2_layer_256 hs
  induction cnt with
  | zero =>
    refine ⟨w, by simp, hw, fun k _ => by simp⟩
  | succ c ih =>
    rcases ih (by omega) with ⟨w1, hfold, hw1, hspec⟩
    rw [List.range_succ, List.foldlM_append, hfold, opt_bind_some]
    simp only [List.foldlM_cons, List.foldlM_nil]
    have hpos_m : 1 ≤ 2 ^ (s + 1) - c := by
      rw [Nat.pow_succ]; omega
    have hm_lt : 2 ^ (s + 1) - c - 1 < 256 := by
      have : 2 ^ (s + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    unfold Rust.sub32 rustZetaLookup
    rw [if_pos hpos_m, opt_bind_some, if_pos hm_lt, opt_bind_some,
        rustElemNeg_eq (zetaPowBitrev_lt _), opt_bind_some]
    have hm_eq : 2 ^ (s + 1) - c - 1 = 2 ^ (s + 1) - 1 - c := by omega
    rw [hm_eq]
    have hstart_eq : c * 2 * 2 ^ (7 - s) = c * (2 * 2 ^ (7 - s)) := Nat.mul_assoc c 2 (2 ^ (7 - s))
    have hbound : c * 2 * 2 ^ (7 - s) + 2 ^ (7 - s) + 2 ^ (7 - s) ≤ 256 := by
      have : (c + 1) * (2 * 2 ^ (7 - s)) ≤ 2 ^ s * (2 * 2 ^ (7 - s)) :=
        Nat.mul_le_mul_right (2 * 2 ^ (7 - s)) hcnt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rcases rustNttInvBlock_eq (2 ^ (7 - s)) (c * 2 * 2 ^ (7 - s))
            (fqNeg (zetaPowBitrev (2 ^ (s + 1) - 1 - c)))
            (fqNeg_lt _) (2 ^ (7 - s)) (Nat.le_refl _) hbound w1 hw1 with
      ⟨w2, hblk, hw2, hblk_spec⟩
    unfold rustNttInvBlock
    rw [hblk, opt_bind_some]
    have hm_next : 2 ^ (s + 1) - 1 - c = 2 ^ (s + 1) - (c + 1) := by omega
    rw [hm_next]
    refine ⟨w2, rfl, hw2, fun k hk => ?_⟩
    rw [hblk_spec k]
    by_cases hlt_c : k < c * (2 * 2 ^ (7 - s))
    · rw [if_neg (by omega), if_neg (by omega), hspec k hk, if_pos hlt_c]
      have hlt_c1 : k < (c + 1) * (2 * 2 ^ (7 - s)) := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [if_pos hlt_c1]
    · by_cases hlt_c1 : k < (c + 1) * (2 * 2 ^ (7 - s))
      · rw [if_pos hlt_c1]
        have hblk_k : k / (2 * 2 ^ (7 - s)) = c := by
          rw [Nat.add_mul, Nat.one_mul] at hlt_c1
          have : k = c * (2 * 2 ^ (7 - s)) + (k - c * (2 * 2 ^ (7 - s))) := by omega
          rw [this]; exact mul_right_add_div (by omega) (by omega)
        have hoff_k : k % (2 * 2 ^ (7 - s)) = k - c * (2 * 2 ^ (7 - s)) := by
          rw [Nat.add_mul, Nat.one_mul] at hlt_c1
          have hk_split : k = c * (2 * 2 ^ (7 - s)) + (k - c * (2 * 2 ^ (7 - s))) := by omega
          calc k % (2 * 2 ^ (7 - s))
              = (c * (2 * 2 ^ (7 - s)) + (k - c * (2 * 2 ^ (7 - s)))) % (2 * 2 ^ (7 - s)) := by rw [← hk_split]
            _ = k - c * (2 * 2 ^ (7 - s)) := mul_right_add_mod (by omega)
        unfold nttInvLayer
        simp only [hblk_k, hoff_k]
        by_cases hhalf : k < c * 2 * 2 ^ (7 - s) + 2 ^ (7 - s)
        · rw [if_pos (by omega), if_pos (by omega)]
          rw [hspec k hk, if_neg hlt_c,
              hspec (k + 2 ^ (7 - s)) (by rw [Nat.add_mul, Nat.one_mul] at hlt_c1; omega),
              if_neg (by omega)]
        · rw [if_neg (by omega), if_pos (by rw [Nat.add_mul, Nat.one_mul] at hlt_c1; omega),
              if_neg (by omega)]
          rw [hspec (k - 2 ^ (7 - s)) (by omega), if_neg (by omega),
              hspec k hk, if_neg hlt_c]
      · rw [if_neg hlt_c1, if_neg (by rw [Nat.add_mul, Nat.one_mul] at hlt_c1; omega),
            if_neg (by rw [Nat.add_mul, Nat.one_mul] at hlt_c1; omega),
            hspec k hk, if_neg hlt_c]

private theorem rustScale_prefix (c : Nat) (hc : c < Rust.Q) (w : Poly) (hw : PolyWF w)
    (n : Nat) (hn : n ≤ 256) :
    ∃ out, (List.range n).foldlM (fun acc i => do
              let v ← rustElemMul c (w i)
              some (Rust.upd acc i v)) w = some out ∧
      ∀ k, k < n → out k = fqMul c (w k) := by
  induction n with
  | zero => exact ⟨w, rfl, fun k hk => by omega⟩
  | succ n ih =>
    rcases ih (by omega) with ⟨out1, hfold, hspec⟩
    rw [List.range_succ, List.foldlM_append, hfold, opt_bind_some]
    simp only [List.foldlM_cons, List.foldlM_nil]
    rw [rustElemMul_eq hc (hw n (by omega)), opt_bind_some]
    refine ⟨_, rfl, fun k hk => ?_⟩
    unfold Rust.upd
    by_cases hkn : k = n
    · subst hkn; rw [if_pos rfl]
    · rw [if_neg hkn]; exact hspec k (by omega)

/-- Checked Rust inverse NTT (`ntt.rs:136-152`) is panic-free and equals mathematical `nttInv`. -/
theorem rust_nttInv_correct (f : Poly) (hf : PolyWF f) :
    ∃ out, rustNttInv f = some out ∧ ∀ k, k < 256 → out k = nttInv f k := by
  have hstages : ∀ t, t ≤ 8 →
      ∃ out, (List.range t).foldlM (fun st idx => rustNttInvLayer (7 - idx) st) (f, 256) =
               some (out, 2 ^ (8 - t)) ∧
        PolyWF out ∧ ∀ k, k < 256 → out k = nttInvLayers t f k := by
    intro t ht
    induction t with
    | zero => exact ⟨f, rfl, hf, fun _ _ => rfl⟩
    | succ t ih =>
      rcases ih (by omega) with ⟨w1, hfold, hw1, hspec⟩
      rw [List.range_succ, List.foldlM_append, hfold, opt_bind_some]
      simp only [List.foldlM_cons, List.foldlM_nil]
      unfold rustNttInvLayer
      have hexp : 8 - t = (7 - t) + 1 := by omega
      rw [hexp]
      rcases rustNttInvLayer_prefix (7 - t) (by omega) (2 ^ (7 - t)) (Nat.le_refl _) w1 hw1 with
        ⟨w2, hlay, hw2, hspec2⟩
      rw [hlay]
      have hm : 2 ^ (7 - t + 1) - 2 ^ (7 - t) = 2 ^ (8 - (t + 1)) := by
        have h1 : 8 - (t + 1) = 7 - t := by omega
        rw [h1, Nat.pow_succ]; omega
      rw [hm]
      have h256 : 2 ^ (7 - t) * (2 * 2 ^ (7 - (7 - t))) = 256 := pow2_layer_256 (by omega)
      refine ⟨w2, rfl, hw2, fun k hk => ?_⟩
      rw [hspec2 k hk, h256, if_pos hk]
      unfold nttInvLayers
      exact nttInvLayer_congr (by omega) hspec k hk
  rcases hstages 8 (Nat.le_refl 8) with ⟨mid, hfold, hmid_wf, hmid_spec⟩
  have hinv_lt : INVERSE_256 < Rust.Q := by unfold INVERSE_256 Rust.Q; decide
  rcases rustScale_prefix INVERSE_256 hinv_lt mid hmid_wf 256 (Nat.le_refl 256) with
    ⟨out, hscale, hout_spec⟩
  unfold rustNttInv
  rw [hfold, opt_bind_some, hscale]
  refine ⟨out, rfl, fun k hk => ?_⟩
  rw [hout_spec k hk, hmid_spec k hk]; rfl

/-- Checked Rust `MultiplyNTT` (`ntt.rs:165-173`) is panic-free and equals `multiplyNtt`. -/
theorem rust_multiplyNtt_correct (lhs rhs : Poly) (hl : PolyWF lhs) (hr : PolyWF rhs) :
    ∃ out, rustMultiplyNtt lhs rhs = some out ∧ ∀ k, k < 256 → out k = multiplyNtt lhs rhs k := by
  have hpref : ∀ n, n ≤ 256 →
      ∃ out, (List.range n).foldlM (m := Option) (fun (acc : Poly) i => do
                let v ← rustElemMul (lhs i) (rhs i)
                some (Rust.upd acc i v)) (fun _ => 0) = some out ∧
        ∀ k, k < n → out k = multiplyNtt lhs rhs k := by
    intro n hn
    induction n with
    | zero => exact ⟨fun _ => 0, rfl, fun k hk => by omega⟩
    | succ n ih =>
      rcases ih (by omega) with ⟨out1, hfold, hspec⟩
      rw [List.range_succ, List.foldlM_append, hfold, opt_bind_some]
      simp only [List.foldlM_cons, List.foldlM_nil]
      rw [rustElemMul_eq (hl n (by omega)) (hr n (by omega)), opt_bind_some]
      refine ⟨_, rfl, fun k hk => ?_⟩
      unfold Rust.upd
      by_cases hkn : k = n
      · subst hkn; rw [if_pos rfl]; rfl
      · rw [if_neg hkn]; exact hspec k (by omega)
  exact hpref 256 (Nat.le_refl 256)

end SigningLoop.NTT
