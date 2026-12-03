import Spec
import RustModel
import Proofs
import SigningLoop.NTT

/-!
# Formal Verification of ML-DSA Signing Rejection Loop & Norm Invariants

Pure-kernel Lean 4.33.1 proofs (zero `sorry`, zero external dependencies, standard axioms only)
for RustCrypto `ml-dsa` (`c361a24d2360fc07ba6b5107fbf5aa94c5251442`):

1. **Centered-mod `infinity_norm`** (`algebra.rs:166-169, 204-209, 246-251`) and `z.mod_plus_minus::<SpecQ>()`
   (`signing.rs:370`): exact equivalence to FIPS 204 §2.3 `|x mod± q|`, range `0 ≤ ‖x‖∞ ≤ (q - 1) / 2`,
   negation invariance, and panic-freedom across elements, polynomials, and vectors.
2. **ML-DSA-44 / 65 / 87 parameter sets** (`lib.rs:209-258`, `param.rs:115, 405-406`) and
   **`SampleInBall` × `ExpandS` bound**: `‖c * s‖∞ ≤ τ · η = β` in `ℤ_q[X]/(X^256 + 1)`.
3. **HighBits perturbation & strict-bound tightness**:
   `‖LowBits(u)‖∞ < γ₂ - β` and `‖e‖∞ ≤ β` implies `HighBits(u + e) = HighBits(u)` for both
   `γ₂ = 95232` (ML-DSA-44) and `γ₂ = 261888` (ML-DSA-65/87), with explicit counterexamples showing
   strictness `< γ₂ - β` is necessary.
4. **End-to-end signing rejection loop & verifier reconstruction** (`signing.rs:353-372`,
   `signing/steps.rs`, `verifying.rs:111-133`, `lib.rs:115-127`):
   * Algebraic identity via NTT: `InvNTT(Â · NTT(z) - ĉ · NTT(2^13 · t₁)) = w - c·s₂ + c·t₀`.
   * Whenever `(z, r₀, c·t₀, h)` passes the signing rejection loop (`‖z‖∞ < γ₁ - β`, `‖r₀‖∞ < γ₂ - β`,
     `‖c·t₀‖∞ < γ₂`, `weight(h) ≤ ω`), the verifier's `‖z‖∞ < γ₁ - β` check, `BitPack` domain,
     `Hint::bit_unpack(Hint::bit_pack(h)) = some h`, and `UseHint(h, w'_approx) = HighBits(w)`
     reconstruction hold unconditionally across ML-DSA-44, ML-DSA-65, and ML-DSA-87.
-/

namespace SigningLoop

open SigningLoop.NTT

/-! ## Section 1: Centered-mod `infinity_norm` (`algebra.rs:166-169, 204-209, 246-251`) -/

/-- FIPS 204 §2.3 infinity norm of a single coefficient: `‖x‖∞ = |x mod± q|`. -/
def specInfNorm (x : Int) : Nat := (Spec.modPM x Spec.q).natAbs

/-- Checked Rust `Elem::infinity_norm` (`algebra.rs:166-169`):
```rust
let in_lower_half = !self.0.ct_gt(&(BaseField::Q >> 1));
u32::ct_select(&(BaseField::Q - self.0), &self.0, in_lower_half)
```
Both `Q >> 1` and `Q - x` are evaluated unconditionally before `ct_select`. -/
def rustElemInfNorm (x : Nat) : Option Nat := do
  let half ← Rust.shr32 Rust.Q 1
  let neg ← Rust.sub32 Rust.Q x
  let inLowerHalf := !(decide (x > half))
  some (Rust.ctSelect neg x inLowerHalf)

/-- Constant-time max `u32::ct_select(&x, &acc, acc.ct_gt(&x))` (`algebra.rs:208, 250`). -/
def ctMax (acc x : Nat) : Nat := Rust.ctSelect x acc (decide (acc > x))

/-- Checked Rust `Polynomial::infinity_norm` (`algebra.rs:204-209`). -/
def rustPolyInfNorm (p : Poly) : Option Nat :=
  (List.range 256).foldlM (m := Option) (fun acc j => do
    let v ← rustElemInfNorm (p j)
    some (ctMax acc v)) 0

/-- Polynomial vector `v : Nat → Poly` with `k` polynomials. -/
abbrev PolyVec := Nat → Poly

/-- Well-formedness of a `k`-polynomial vector: all `k × 256` coefficients are `< Q`. -/
def VecWF (k : Nat) (v : PolyVec) : Prop := ∀ i, i < k → PolyWF (v i)

/-- Checked Rust `Vector::infinity_norm` (`algebra.rs:246-251`). -/
def rustVecInfNorm (k : Nat) (v : PolyVec) : Option Nat :=
  (List.range k).foldlM (m := Option) (fun acc i => do
    let pn ← rustPolyInfNorm (v i)
    some (ctMax acc pn)) 0

private theorem opt_bind_some {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

private theorem ctMax_eq_max (a b : Nat) : ctMax a b = max a b := by
  unfold ctMax Rust.ctSelect
  by_cases h : a > b
  · rw [decide_eq_true h, if_pos rfl]; omega
  · rw [decide_eq_false h, if_neg Bool.false_ne_true]; omega

/-- Exact centered-mod `infinity_norm` equivalence: Rust `Elem::infinity_norm` is panic-free
and matches FIPS 204 `|x mod± q|` for all `x < Q = 8380417`. -/
theorem elemInfNorm_eq_spec (x : Nat) (hx : x < Rust.Q) :
    rustElemInfNorm x = some (specInfNorm x) := by
  unfold rustElemInfNorm specInfNorm Spec.modPM Rust.shr32 Rust.sub32 Rust.ctSelect Rust.Q Spec.q at *
  have h1 : (1 : Nat) < 32 := by decide
  have hle : x ≤ 8380417 := by omega
  rw [if_pos h1, opt_bind_some, if_pos hle, opt_bind_some]
  have hmod : (x : Int) % 8380417 = (x : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [hmod]
  by_cases h : x ≤ 4190208
  · have hn : ¬ (x > 8380417 / 2 ^ 1) := by omega
    have hc : (x : Int) ≤ 4190208 := by omega
    simp [hn, hc]
  · have hn : x > 8380417 / 2 ^ 1 := by omega
    have hc : ¬ ((x : Int) ≤ 8380417 / 2) := by omega
    simp only [hn, decide_true, Bool.not_true, Bool.false_eq_true, hc, if_false,
      Option.some.injEq]
    omega

/-- Range bounds for `specInfNorm`: `0 ≤ ‖x‖∞ ≤ (q - 1) / 2` for all `x < Q`, and `‖x‖∞ = 0 ↔ x = 0`. -/
theorem elemInfNorm_bounds (x : Nat) (hx : x < Rust.Q) :
    0 ≤ specInfNorm x ∧ specInfNorm x ≤ (Rust.Q - 1) / 2 ∧ (specInfNorm x = 0 ↔ x = 0) := by
  unfold specInfNorm Spec.modPM Rust.Q Spec.q at *
  have hmod : (x : Int) % 8380417 = (x : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [hmod]
  split <;> omega

/-- Negation invariance: `‖-x mod q‖∞ = ‖x‖∞` for all `x < Q`. -/
theorem elemInfNorm_neg (x : Nat) (hx : x < Rust.Q) :
    specInfNorm (fqNeg x) = specInfNorm x := by
  unfold specInfNorm Spec.modPM fqNeg Rust.Q Spec.q at *
  rw [Nat.mod_eq_of_lt hx]
  by_cases hx0 : x = 0
  · subst hx0; decide
  · have hlt : 8380417 - x < 8380417 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hm1 : ((8380417 - x : Nat) : Int) % 8380417 = ((8380417 - x : Nat) : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hm2 : (x : Int) % 8380417 = (x : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [hm1, hm2]
    split <;> split <;> omega

/-- Equivalence between `specInfNorm x ≤ b` and `Spec.normLe x b` (used in `Proofs.lean`). -/
theorem elemInfNorm_le_iff_normLe (x b : Nat) (hx : x < Rust.Q) (_hb : b ≤ (Rust.Q - 1) / 2) :
    specInfNorm x ≤ b ↔ Spec.normLe x b := by
  unfold specInfNorm Spec.modPM Spec.normLe Rust.Q Spec.q at *
  have hmod : (x : Int) % 8380417 = (x : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [hmod]
  split <;> omega

/-- Equivalence between `specInfNorm x < b` and symmetric centered interval `-b < x mod± q < b`. -/
theorem elemInfNorm_lt_iff_modPM (x : Int) (b : Nat) :
    specInfNorm x < b ↔ -(b : Int) < Spec.modPM x Spec.q ∧ Spec.modPM x Spec.q < (b : Int) := by
  unfold specInfNorm
  omega

/-- Congruence of `specInfNorm` modulo `q`. -/
theorem specInfNorm_emod (x : Int) : specInfNorm (x % Spec.q) = specInfNorm x := by
  unfold specInfNorm Spec.modPM
  rw [Int.emod_emod]

private theorem rustPolyInfNorm_prefix (p : Poly) (hp : PolyWF p) (n : Nat) (hn : n ≤ 256) :
    ∃ m, (List.range n).foldlM (m := Option) (fun acc j => do
            let v ← rustElemInfNorm (p j)
            some (ctMax acc v)) 0 = some m ∧
      m ≤ (Rust.Q - 1) / 2 ∧
      (∀ j, j < n → specInfNorm (p j) ≤ m) ∧
      (∀ B, m < B ↔ 0 < B ∧ ∀ j, j < n → specInfNorm (p j) < B) := by
  induction n with
  | zero =>
    refine ⟨0, rfl, by unfold Rust.Q; decide, fun j hj => by omega, fun B => ?_⟩
    constructor
    · intro hB; exact ⟨hB, fun j hj => by omega⟩
    · intro ⟨hB, _⟩; exact hB
  | succ n ih =>
    rcases ih (by omega) with ⟨m1, hfold, hm1_le, hm1_ge, hm1_lt⟩
    rw [List.range_succ, List.foldlM_append, hfold, opt_bind_some]
    simp only [List.foldlM_cons, List.foldlM_nil]
    rw [elemInfNorm_eq_spec (p n) (hp n (by omega)), opt_bind_some, ctMax_eq_max]
    have hbn := (elemInfNorm_bounds (p n) (hp n (by omega))).2.1
    refine ⟨max m1 (specInfNorm (p n)), rfl, ?_, ?_, ?_⟩
    · omega
    · intro j hj
      by_cases hjn : j = n
      · subst hjn; omega
      · have := hm1_ge j (by omega); omega
    · intro B
      constructor
      · intro hmax
        have hm1B : m1 < B := by omega
        have hpnB : specInfNorm (p n) < B := by omega
        have h1 := (hm1_lt B).mp hm1B
        refine ⟨h1.1, fun j hj => ?_⟩
        by_cases hjn : j = n
        · subst hjn; exact hpnB
        · exact h1.2 j (by omega)
      · intro ⟨hB0, hall⟩
        have hm1B : m1 < B := (hm1_lt B).mpr ⟨hB0, fun j hj => hall j (by omega)⟩
        have hpnB : specInfNorm (p n) < B := hall n (by omega)
        omega

/-- Checked Rust `Polynomial::infinity_norm` (`algebra.rs:204-209`) is panic-free, bounded by
`(Q - 1) / 2`, and satisfies `m < B ↔ ∀ j < 256, ‖p[j]‖∞ < B` for any positive bound `B`. -/
theorem rust_polyInfNorm_correct (p : Poly) (hp : PolyWF p) :
    ∃ m, rustPolyInfNorm p = some m ∧
      m ≤ (Rust.Q - 1) / 2 ∧
      (∀ B, 0 < B → (m < B ↔ ∀ j, j < 256 → specInfNorm (p j) < B)) := by
  rcases rustPolyInfNorm_prefix p hp 256 (Nat.le_refl 256) with ⟨m, hfold, hle, _, hlt⟩
  refine ⟨m, hfold, hle, fun B hB => ?_⟩
  rw [hlt B]
  constructor
  · intro ⟨_, hall⟩; exact hall
  · intro hall; exact ⟨hB, hall⟩

private theorem rustVecInfNorm_prefix (k : Nat) (v : PolyVec) (hv : VecWF k v) (n : Nat) (hn : n ≤ k) :
    ∃ m, (List.range n).foldlM (m := Option) (fun acc i => do
            let pn ← rustPolyInfNorm (v i)
            some (ctMax acc pn)) 0 = some m ∧
      m ≤ (Rust.Q - 1) / 2 ∧
      (∀ B, 0 < B → (m < B ↔ ∀ i, i < n → ∀ j, j < 256 → specInfNorm (v i j) < B)) := by
  induction n with
  | zero =>
    refine ⟨0, rfl, by unfold Rust.Q; decide, fun B hB => ?_⟩
    constructor
    · intro _ i hi; omega
    · intro _; exact hB
  | succ n ih =>
    rcases ih (by omega) with ⟨m1, hfold, hm1_le, hm1_lt⟩
    rw [List.range_succ, List.foldlM_append, hfold, opt_bind_some]
    simp only [List.foldlM_cons, List.foldlM_nil]
    rcases rust_polyInfNorm_correct (v n) (hv n (by omega)) with ⟨pn, hpn, hpn_le, hpn_lt⟩
    rw [hpn, opt_bind_some, ctMax_eq_max]
    refine ⟨max m1 pn, rfl, by omega, fun B hB => ?_⟩
    constructor
    · intro hmax i hi j hj
      by_cases hin : i = n
      · subst hin; exact (hpn_lt B hB).mp (by omega) j hj
      · exact (hm1_lt B hB).mp (by omega) i (by omega) j hj
    · intro hall
      have hm1B : m1 < B := (hm1_lt B hB).mpr (fun i hi j hj => hall i (by omega) j hj)
      have hpnB : pn < B := (hpn_lt B hB).mpr (fun j hj => hall n (by omega) j hj)
      omega

/-- Checked Rust `Vector::infinity_norm` (`algebra.rs:246-251`) is panic-free, bounded by
`(Q - 1) / 2`, and satisfies `m < B ↔ ∀ i < k, ∀ j < 256, ‖v[i][j]‖∞ < B` for any `B > 0`. -/
theorem rust_vecInfNorm_correct (k : Nat) (v : PolyVec) (hv : VecWF k v) :
    ∃ m, rustVecInfNorm k v = some m ∧
      m ≤ (Rust.Q - 1) / 2 ∧
      (∀ B, 0 < B → (m < B ↔ ∀ i, i < k → ∀ j, j < 256 → specInfNorm (v i j) < B)) :=
  rustVecInfNorm_prefix k v hv k (Nat.le_refl k)

private theorem barrettShift_Q : Rust.barrettShift Rust.Q = 46 := by
  unfold Rust.barrettShift Rust.Q
  have h1 : 22 ≤ Nat.log2 8380417 := (Nat.le_log2 (by decide)).mpr (by decide)
  have h2 : Nat.log2 8380417 < 23 := (Nat.log2_lt (by decide)).mpr (by decide)
  omega

/-- Final signature normalization `z.mod_plus_minus::<SpecQ>()` (`signing.rs:370`) is panic-free
and acts as the identity on canonical field elements `x < Q`. -/
theorem modPlusMinus_specQ_id (x : Nat) (hx : x < Rust.Q) :
    Rust.modPlusMinus Rust.Q x = some x := by
  have hbar : Rust.barrettReduce Rust.Q x = some x := by
    unfold Rust.barrettReduce Rust.mul64 Rust.shr64 Rust.sub64 Rust.trunc32 Rust.wrappingSub64 Rust.ctSelect
    rw [barrettShift_Q]
    have hmult : Rust.barrettMultiplier Rust.Q = 8396807 := by
      unfold Rust.barrettMultiplier
      rw [barrettShift_Q]; unfold Rust.Q; decide
    rw [hmult]
    unfold Rust.Q at *
    have hp : x * 8396807 < 2 ^ 64 := by omega
    have hquot : x * 8396807 / 2 ^ 46 = 0 := by omega
    rw [if_pos hp, opt_bind_some, if_pos (by decide : 46 < 64), opt_bind_some, hquot]
    rw [if_pos (by decide : 0 * 8380417 < 2 ^ 64), opt_bind_some,
        if_pos (by omega : 0 * 8380417 ≤ x), opt_bind_some]
    simp only [Nat.zero_mul, Nat.sub_zero]
    rw [decide_eq_true hx, if_pos rfl, Nat.mod_eq_of_lt (by omega)]
    rfl
  unfold Rust.modPlusMinus
  rw [hbar, opt_bind_some]
  unfold Rust.elemSub Rust.add32 Rust.sub32 Rust.smallReduce Rust.ctSelect Rust.Q at *
  rw [if_pos (by omega : x + 8380417 < 2 ^ 32), opt_bind_some,
      if_pos (by omega : 8380417 ≤ x + 8380417), opt_bind_some,
      Nat.add_sub_cancel, decide_eq_true hx, if_pos rfl]
  simp [Rust.sub32]

/-! ## Section 2: ML-DSA-44 / 65 / 87 Parameter Sets (`lib.rs:209-258`, `param.rs`) -/

/-- FIPS 204 ML-DSA parameter set matching `ml_dsa::ParameterSet` (`lib.rs:209-258`). -/
structure MlDsaParams where
  k : Nat
  l : Nat
  eta : Nat
  gamma1 : Nat
  gamma2 : Nat
  twoGamma2 : Nat
  tau : Nat
  beta : Nat
  omega : Nat

/-- `GAMMA1_MINUS_BETA = γ₁ - β` (`param.rs:405`). -/
def MlDsaParams.gamma1MinusBeta (P : MlDsaParams) : Nat := P.gamma1 - P.beta

/-- `GAMMA2_MINUS_BETA = γ₂ - β` (`param.rs:406`). -/
def MlDsaParams.gamma2MinusBeta (P : MlDsaParams) : Nat := P.gamma2 - P.beta

/-- ML-DSA-44 parameters (`lib.rs:209-220`). -/
def mlDsa44 : MlDsaParams := {
  k := 4, l := 4, eta := 2,
  gamma1 := 2 ^ 17, gamma2 := 95232, twoGamma2 := 190464,
  tau := 39, beta := 78, omega := 80
}

/-- ML-DSA-65 parameters (`lib.rs:229-240`). -/
def mlDsa65 : MlDsaParams := {
  k := 6, l := 5, eta := 4,
  gamma1 := 2 ^ 19, gamma2 := 261888, twoGamma2 := 523776,
  tau := 49, beta := 196, omega := 55
}

/-- ML-DSA-87 parameters (`lib.rs:247-258`). -/
def mlDsa87 : MlDsaParams := {
  k := 8, l := 7, eta := 2,
  gamma1 := 2 ^ 19, gamma2 := 261888, twoGamma2 := 523776,
  tau := 60, beta := 120, omega := 75
}

/-- All three standardized FIPS 204 ML-DSA parameter sets. -/
def allParams : List MlDsaParams := [mlDsa44, mlDsa65, mlDsa87]

/-- Parameter consistency across ML-DSA-44, ML-DSA-65, and ML-DSA-87:
`β = τ · η`, `2γ₂ ∣ (q - 1)`, `0 < β < γ₂ < γ₁ < (q - 1) / 2`, and `twoGamma2` matches `RustModel`. -/
theorem params_consistent_all :
    ∀ P ∈ allParams,
      P.beta = P.tau * P.eta ∧
      P.twoGamma2 = 2 * P.gamma2 ∧
      (Rust.Q - 1) % P.twoGamma2 = 0 ∧
      0 < P.beta ∧ P.beta < P.gamma2 ∧ P.gamma2 < P.gamma1 ∧ P.gamma1 < (Rust.Q - 1) / 2 ∧
      (P.twoGamma2 = Rust.twoGamma2_44 ∨ P.twoGamma2 = Rust.twoGamma2_65_87) ∧
      P.omega + P.k < 256 := by
  intro P hP
  simp only [allParams, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl <;>
    decide

/-! ## Section 3: `SampleInBall` × `ExpandS` Challenge Product Bound (`‖c · s‖∞ ≤ τ · η = β`) -/

/-- Number of nonzero coefficients of `c` in `[0, n)`. -/
def countNonZero (c : Poly) : Nat → Nat
  | 0 => 0
  | n + 1 => countNonZero c n + if c n = 0 then 0 else 1

/-- Challenge polynomial invariant produced by `SampleInBall` (`sampling.rs:52-80`):
all coefficients in `{-1, 0, +1}` modulo `q` and Hamming weight `≤ τ`. -/
def IsChallengePoly (tau : Nat) (c : Poly) : Prop :=
  PolyWF c ∧ (∀ i, i < 256 → specInfNorm (c i) ≤ 1) ∧ countNonZero c 256 ≤ tau

/-- Polynomial infinity norm bound `‖f‖∞ ≤ b`. -/
def PolyNormLe (b : Nat) (f : Poly) : Prop :=
  PolyWF f ∧ ∀ i, i < 256 → specInfNorm (f i) ≤ b

private def intSum (n : Nat) (g : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => intSum k g + g k

private theorem intSum_emod_eq_fqSum (n : Nat) (g : Nat → Int) (h : Nat → Nat)
    (heq : ∀ i, i < n → g i % Spec.q = (h i : Int)) :
    (intSum n g % Spec.q).toNat = fqSum n h := by
  induction n with
  | zero =>
    unfold intSum fqSum Spec.q; decide
  | succ k ih =>
    unfold intSum fqSum
    have hih := ih (fun i hi => heq i (Nat.lt_succ_of_lt hi))
    have hk := heq k (Nat.lt_succ_self k)
    have hqpos : (0 : Int) < Spec.q := by unfold Spec.q; decide
    have hnn1 : 0 ≤ intSum k g % Spec.q := Int.emod_nonneg _ (by omega)
    have hnn2 : 0 ≤ (fqSum k h : Int) := Int.natCast_nonneg _
    have hcast1 : intSum k g % Spec.q = (fqSum k h : Int) := by omega
    rw [Int.add_emod, hcast1, hk]
    have hqeq : (Rust.Q : Int) = Spec.q := by unfold Rust.Q Spec.q; rfl
    rw [← hqeq]
    have hnat : (((fqSum k h : Int) + (h k : Int)) % (Rust.Q : Int)).toNat =
                (fqSum k h + h k) % Rust.Q := by
      have : ((fqSum k h + h k : Nat) : Int) = (fqSum k h : Int) + (h k : Int) := by omega
      rw [← this, ← Int.natCast_emod]
      rfl
    exact hnat

private theorem intSum_natAbs_le (n : Nat) (g : Nat → Int) (c : Poly) (eta : Nat)
    (hbound : ∀ i, i < n → (g i).natAbs ≤ if c i = 0 then 0 else eta) :
    (intSum n g).natAbs ≤ countNonZero c n * eta := by
  induction n with
  | zero =>
    simp [intSum, countNonZero]
  | succ k ih =>
    unfold intSum countNonZero
    have h1 := ih (fun i hi => hbound i (Nat.lt_succ_of_lt hi))
    have h2 := hbound k (Nat.lt_succ_self k)
    have htri : (intSum k g + g k).natAbs ≤ (intSum k g).natAbs + (g k).natAbs := by omega
    rw [Nat.add_mul]
    split at h2
    · rename_i hc0
      rw [if_pos hc0]; omega
    · rename_i hc0
      rw [if_neg hc0]; omega

private theorem modPM_emod (x : Int) : Spec.modPM x Spec.q % Spec.q = x % Spec.q := by
  simp only [Spec.modPM]
  by_cases h : x % Spec.q ≤ Spec.q / 2
  · rw [if_pos h, Int.emod_emod]
  · rw [if_neg h, Int.sub_emod_right, Int.emod_emod]

private theorem modPM_eq_of_bound (x : Int) (hlo : -(4190208 : Int) ≤ x) (hhi : x ≤ 4190208) :
    Spec.modPM x Spec.q = x := by
  simp only [Spec.modPM, Spec.q]
  by_cases h : 0 ≤ x
  · have heq : x % 8380417 = x := Int.emod_eq_of_lt h (by omega)
    simp only [heq, if_pos (show x ≤ 8380417 / 2 by omega)]
  · have heq : (x + 8380417) % 8380417 = x + 8380417 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.add_emod_right] at heq
    simp only [heq, if_neg (show ¬ (x + 8380417 ≤ 8380417 / 2) by omega)]
    omega

private theorem modPM_mul_emod (a b : Nat) :
    (Spec.modPM (a : Int) Spec.q * Spec.modPM (b : Int) Spec.q) % Spec.q = (fqMul a b : Int) := by
  rw [Int.mul_emod, modPM_emod, modPM_emod, ← Int.mul_emod]
  unfold fqMul
  simp only [Int.natCast_emod, Int.natCast_mul]
  rfl

private theorem neg_modPM_mul_emod (a b : Nat) :
    (-(Spec.modPM (a : Int) Spec.q * Spec.modPM (b : Int) Spec.q)) % Spec.q =
      (fqNeg (fqMul a b) : Int) := by
  rw [Int.neg_emod_eq_sub_emod, ← Int.sub_emod_emod, modPM_mul_emod]
  unfold fqNeg
  have hlt := fqMul_lt a b
  rw [Nat.mod_eq_of_lt hlt, Int.natCast_emod, Int.natCast_sub (Nat.le_of_lt hlt)]
  rfl

/-- Challenge-secret negacyclic product bound: if `c` has coefficients in `{-1, 0, 1}` with
weight `≤ τ` (`SampleInBall`) and `‖s‖∞ ≤ η` (`ExpandS`) with `τ · η ≤ (q - 1) / 2`, then
`‖c *_{X^256+1} s‖∞ ≤ τ · η`. -/
theorem challenge_mul_negacyclic_bound (tau eta : Nat) (c s : Poly)
    (hc : IsChallengePoly tau c) (hs : PolyNormLe eta s)
    (hsmall : tau * eta ≤ (Rust.Q - 1) / 2) :
    PolyNormLe (tau * eta) (polyMulNegacyclic c s) := by
  rcases hc with ⟨_, hc_norm, hc_wt⟩
  rcases hs with ⟨_, hs_norm⟩
  refine ⟨fun t _ => fqSum_lt 256 _, fun t ht => ?_⟩
  let term : Nat → Int := fun i =>
    if i ≤ t then Spec.modPM (c i : Int) Spec.q * Spec.modPM (s (t - i) : Int) Spec.q
    else -(Spec.modPM (c i : Int) Spec.q * Spec.modPM (s (t + 256 - i) : Int) Spec.q)
  have hsum_eq : (intSum 256 term % Spec.q).toNat = polyMulNegacyclic c s t := by
    unfold polyMulNegacyclic
    apply intSum_emod_eq_fqSum
    intro i hi
    dsimp only [term]
    by_cases hle : i ≤ t
    · rw [if_pos hle, if_pos hle]
      exact modPM_mul_emod (c i) (s (t - i))
    · rw [if_neg hle, if_neg hle]
      exact neg_modPM_mul_emod (c i) (s (t + 256 - i))
  have hterm_bound : ∀ i, i < 256 → (term i).natAbs ≤ if c i = 0 then 0 else eta := by
    intro i hi
    dsimp only [term]
    have hci : (Spec.modPM (c i : Int) Spec.q).natAbs ≤ 1 := hc_norm i hi
    by_cases hc0 : c i = 0
    · rw [if_pos hc0]
      have hzero : Spec.modPM (c i : Int) Spec.q = 0 := by
        rw [hc0]; unfold Spec.modPM Spec.q; decide
      split <;> simp [hzero]
    · rw [if_neg hc0]
      split
      · have hsi : (Spec.modPM (s (t - i) : Int) Spec.q).natAbs ≤ eta := hs_norm (t - i) (by omega)
        rw [Int.natAbs_mul]
        calc (Spec.modPM (c i : Int) Spec.q).natAbs * (Spec.modPM (s (t - i) : Int) Spec.q).natAbs
            ≤ 1 * eta := Nat.mul_le_mul hci hsi
          _ = eta := Nat.one_mul eta
      · have hsi : (Spec.modPM (s (t + 256 - i) : Int) Spec.q).natAbs ≤ eta :=
          hs_norm (t + 256 - i) (by omega)
        rw [Int.natAbs_neg, Int.natAbs_mul]
        calc (Spec.modPM (c i : Int) Spec.q).natAbs * (Spec.modPM (s (t + 256 - i) : Int) Spec.q).natAbs
            ≤ 1 * eta := Nat.mul_le_mul hci hsi
          _ = eta := Nat.one_mul eta
  have hnatAbs : (intSum 256 term).natAbs ≤ tau * eta :=
    Nat.le_trans (intSum_natAbs_le 256 term c eta hterm_bound) (Nat.mul_le_mul_right eta hc_wt)
  -- Since `|intSum 256 term| ≤ tau * eta ≤ (q - 1) / 2`, `specInfNorm (polyMulNegacyclic c s t) = |intSum 256 term|`.
  have hnn : 0 ≤ intSum 256 term % Spec.q := Int.emod_nonneg _ (by unfold Spec.q; decide)
  have hcast : ((polyMulNegacyclic c s t : Nat) : Int) = intSum 256 term % Spec.q := by
    rw [← hsum_eq]; omega
  rw [hcast, specInfNorm_emod]
  generalize intSum 256 term = value at hnatAbs ⊢
  change (Spec.modPM value Spec.q).natAbs ≤ tau * eta
  unfold Rust.Q at hsmall
  rw [modPM_eq_of_bound value (by omega) (by omega)]
  exact hnatAbs

/-! ## Section 4: HighBits Perturbation Lemma & Strictness of `< γ₂ - β` -/

private theorem mod_add_three_cases (u e : Int) (he1 : -Spec.q < e) (he2 : e < Spec.q) :
    (u + e) % Spec.q = u % Spec.q + e ∨
    (u + e) % Spec.q = u % Spec.q + e - Spec.q ∨
    (u + e) % Spec.q = u % Spec.q + e + Spec.q := by
  have hq : (0 : Int) < Spec.q := by unfold Spec.q; decide
  have hu0 : 0 ≤ u % Spec.q := Int.emod_nonneg u (by omega)
  have hu1 : u % Spec.q < Spec.q := Int.emod_lt_of_pos u hq
  have heq : (u + e) % Spec.q = (u % Spec.q + e) % Spec.q := by
    exact (Int.emod_add_emod u Spec.q e).symm
  rw [heq]
  by_cases hlo : u % Spec.q + e < 0
  · right; right
    have : (u % Spec.q + e) % Spec.q = (u % Spec.q + e + Spec.q) % Spec.q := by
      rw [Int.add_emod_right]
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  · by_cases hhi : u % Spec.q + e < Spec.q
    · left; exact Int.emod_eq_of_lt (by omega) hhi
    · right; left
      have : (u % Spec.q + e) % Spec.q = (u % Spec.q + e - Spec.q) % Spec.q := by
        rw [Int.sub_emod_right]
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]

/-- HighBits perturbation invariance for ML-DSA-44 (`γ₂ = 95232`):
if `|LowBits(u)| < γ₂ - β` and `|e| ≤ β`, then `HighBits(u + e) = HighBits(u)`. -/
theorem highBits_add_small_lowBits_44 (u e β : Int)
    (hβ0 : 0 ≤ β) (hβ : β < Spec.gamma2_44)
    (hr0_lo : -(Spec.gamma2_44 - β) < Spec.lowBits Spec.gamma2_44 u)
    (hr0_hi : Spec.lowBits Spec.gamma2_44 u < Spec.gamma2_44 - β)
    (he_lo : -β ≤ e) (he_hi : e ≤ β) :
    Spec.highBits Spec.gamma2_44 (u + e) = Spec.highBits Spec.gamma2_44 u := by
  have hγ : Spec.gamma2_44 = 95232 := by unfold Spec.gamma2_44 Spec.q; decide
  have hrel := mod_add_three_cases u e (by unfold Spec.q at *; omega) (by unfold Spec.q at *; omega)
  simp only [Spec.highBits, Spec.lowBits, Spec.decompose, Spec.modPM, hγ, Spec.q,
    show (2 : Int) * 95232 = 190464 by decide,
    show (190464 : Int) / 2 = 95232 by decide] at hr0_lo hr0_hi ⊢
  unfold Spec.q at hrel
  generalize hup_eq : u % 8380417 = up at hr0_lo hr0_hi hrel ⊢
  generalize huep_eq : (u + e) % 8380417 = uep at hrel ⊢
  have hup0 : 0 ≤ up := hup_eq ▸ Int.emod_nonneg u (by decide)
  have hup1 : up < 8380417 := hup_eq ▸ Int.emod_lt_of_pos u (by decide)
  have huep0 : 0 ≤ uep := huep_eq ▸ Int.emod_nonneg (u + e) (by decide)
  have huep1 : uep < 8380417 := huep_eq ▸ Int.emod_lt_of_pos (u + e) (by decide)
  rw [hγ] at hβ
  by_cases c1 : up % 190464 ≤ 95232 <;> by_cases c2 : uep % 190464 ≤ 95232 <;>
    simp only [c1, c2, if_true, if_false] at hr0_lo hr0_hi ⊢ <;>
    split <;> split <;> rename_i hright <;>
    simp only [hright, if_true, if_false] at hr0_lo hr0_hi <;>
    rcases hrel with hrel | hrel | hrel <;> omega

/-- HighBits perturbation invariance for ML-DSA-65/87 (`γ₂ = 261888`):
if `|LowBits(u)| < γ₂ - β` and `|e| ≤ β`, then `HighBits(u + e) = HighBits(u)`. -/
theorem highBits_add_small_lowBits_65_87 (u e β : Int)
    (hβ0 : 0 ≤ β) (hβ : β < Spec.gamma2_65_87)
    (hr0_lo : -(Spec.gamma2_65_87 - β) < Spec.lowBits Spec.gamma2_65_87 u)
    (hr0_hi : Spec.lowBits Spec.gamma2_65_87 u < Spec.gamma2_65_87 - β)
    (he_lo : -β ≤ e) (he_hi : e ≤ β) :
    Spec.highBits Spec.gamma2_65_87 (u + e) = Spec.highBits Spec.gamma2_65_87 u := by
  have hγ : Spec.gamma2_65_87 = 261888 := by unfold Spec.gamma2_65_87 Spec.q; decide
  have hrel := mod_add_three_cases u e (by unfold Spec.q at *; omega) (by unfold Spec.q at *; omega)
  simp only [Spec.highBits, Spec.lowBits, Spec.decompose, Spec.modPM, hγ, Spec.q,
    show (2 : Int) * 261888 = 523776 by decide,
    show (523776 : Int) / 2 = 261888 by decide] at hr0_lo hr0_hi ⊢
  unfold Spec.q at hrel
  generalize hup_eq : u % 8380417 = up at hr0_lo hr0_hi hrel ⊢
  generalize huep_eq : (u + e) % 8380417 = uep at hrel ⊢
  have hup0 : 0 ≤ up := hup_eq ▸ Int.emod_nonneg u (by decide)
  have hup1 : up < 8380417 := hup_eq ▸ Int.emod_lt_of_pos u (by decide)
  have huep0 : 0 ≤ uep := huep_eq ▸ Int.emod_nonneg (u + e) (by decide)
  have huep1 : uep < 8380417 := huep_eq ▸ Int.emod_lt_of_pos (u + e) (by decide)
  rw [hγ] at hβ
  by_cases c1 : up % 523776 ≤ 261888 <;> by_cases c2 : uep % 523776 ≤ 261888 <;>
    simp only [c1, c2, if_true, if_false] at hr0_lo hr0_hi ⊢ <;>
    split <;> split <;> rename_i hright <;>
    simp only [hright, if_true, if_false] at hr0_lo hr0_hi <;>
    rcases hrel with hrel | hrel | hrel <;> omega

/-- Sharpness of the strict bound `‖r₀‖∞ < γ₂ - β` for ML-DSA-44 (`β = 78`):
at the boundary `|LowBits(u)| = γ₂ - β` and `|e| = β`, `HighBits(u + e) ≠ HighBits(u)`. -/
theorem highBits_strict_bound_tight_44 :
    ∃ u e : Int,
      (Spec.lowBits Spec.gamma2_44 u).natAbs = mlDsa44.gamma2MinusBeta ∧
      e.natAbs = mlDsa44.beta ∧
      Spec.highBits Spec.gamma2_44 (u + e) ≠ Spec.highBits Spec.gamma2_44 u := by
  refine ⟨190464 - 95154, -78, ?_, ?_, ?_⟩ <;>
    decide

/-- Sharpness of the strict bound `‖r₀‖∞ < γ₂ - β` for ML-DSA-65 (`β = 196`) and ML-DSA-87 (`β = 120`):
at the boundary `|LowBits(u)| = γ₂ - β` and `|e| = β`, `HighBits(u + e) ≠ HighBits(u)`. -/
theorem highBits_strict_bound_tight_65_87 :
    (∃ u e : Int,
      (Spec.lowBits Spec.gamma2_65_87 u).natAbs = mlDsa65.gamma2MinusBeta ∧
      e.natAbs = mlDsa65.beta ∧
      Spec.highBits Spec.gamma2_65_87 (u + e) ≠ Spec.highBits Spec.gamma2_65_87 u) ∧
    (∃ u e : Int,
      (Spec.lowBits Spec.gamma2_65_87 u).natAbs = mlDsa87.gamma2MinusBeta ∧
      e.natAbs = mlDsa87.beta ∧
      Spec.highBits Spec.gamma2_65_87 (u + e) ≠ Spec.highBits Spec.gamma2_65_87 u) := by
  constructor
  · refine ⟨523776 - 261692, -196, ?_, ?_, ?_⟩ <;>
      decide
  · refine ⟨523776 - 261768, -120, ?_, ?_, ?_⟩ <;>
      decide

/-! ## Section 5: Signing Rejection Loop & End-to-End Verifier Reconstruction -/

/-- Mathematical signing rejection-loop acceptance predicate (`signing.rs:356-368`, FIPS 204 Alg 7). -/
def PassesRejectionLoop (P : MlDsaParams) (z r0 ct0 : PolyVec) (h : Spec.HintVec) : Prop :=
  (∀ i, i < P.l → ∀ j, j < 256 → specInfNorm (z i j) < P.gamma1MinusBeta) ∧
  (∀ i, i < P.k → ∀ j, j < 256 → specInfNorm (r0 i j) < P.gamma2MinusBeta) ∧
  (∀ i, i < P.k → ∀ j, j < 256 → specInfNorm (ct0 i j) < P.gamma2) ∧
  Spec.weight P.k h ≤ P.omega

/-- Checked Rust signing rejection-loop predicate (`signing.rs:356-368`):
```rust
if z.infinity_norm() >= P::GAMMA1_MINUS_BETA || r0.infinity_norm() >= P::GAMMA2_MINUS_BETA { continue; }
if ct0.infinity_norm() >= P::Gamma2::U32 || h.hamming_weight() > P::Omega::USIZE { continue; }
```
Returns `some true` iff the candidate passes all four checks without panic. -/
def rustRejectionCheck (P : MlDsaParams) (z r0 ct0 : PolyVec) (h : Spec.HintVec) : Option Bool := do
  let zn ← rustVecInfNorm P.l z
  let r0n ← rustVecInfNorm P.k r0
  if decide (zn ≥ P.gamma1MinusBeta) || decide (r0n ≥ P.gamma2MinusBeta) then
    some false
  else
    let ct0n ← rustVecInfNorm P.k ct0
    let hw := Spec.weight P.k h
    if decide (ct0n ≥ P.gamma2) || decide (hw > P.omega) then
      some false
    else
      some true

/-- Checked Rust rejection check (`signing.rs:356-368`) is panic-free and returns `some true`
iff the four mathematical signing-loop norm & weight invariants hold. -/
theorem rustRejectionCheck_eq_spec (P : MlDsaParams) (hP : P ∈ allParams)
    (z r0 ct0 : PolyVec) (h : Spec.HintVec)
    (hz : VecWF P.l z) (hr0 : VecWF P.k r0) (hct0 : VecWF P.k ct0) :
    ∃ b, rustRejectionCheck P z r0 ct0 h = some b ∧
      (b = true ↔ PassesRejectionLoop P z r0 ct0 h) := by
  have hcons := params_consistent_all P hP
  have hg1b : 0 < P.gamma1MinusBeta := by unfold MlDsaParams.gamma1MinusBeta; omega
  have hg2b : 0 < P.gamma2MinusBeta := by unfold MlDsaParams.gamma2MinusBeta; omega
  have hg2 : 0 < P.gamma2 := by omega
  rcases rust_vecInfNorm_correct P.l z hz with ⟨zn, hzn, _, hzn_lt⟩
  rcases rust_vecInfNorm_correct P.k r0 hr0 with ⟨r0n, hr0n, _, hr0n_lt⟩
  rcases rust_vecInfNorm_correct P.k ct0 hct0 with ⟨ct0n, hct0n, _, hct0n_lt⟩
  unfold rustRejectionCheck
  rw [hzn, opt_bind_some, hr0n, opt_bind_some]
  by_cases h1 : zn ≥ P.gamma1MinusBeta ∨ r0n ≥ P.gamma2MinusBeta
  · have hcond : (decide (zn ≥ P.gamma1MinusBeta) || decide (r0n ≥ P.gamma2MinusBeta)) = true := by
      rcases h1 with h1 | h1 <;> simp [h1]
    rw [hcond, if_pos rfl]
    refine ⟨false, rfl, ?_⟩
    constructor
    · intro hf; exact absurd hf Bool.false_ne_true
    · intro ⟨hza, hr0a, _, _⟩
      have : zn < P.gamma1MinusBeta := (hzn_lt _ hg1b).mpr hza
      have : r0n < P.gamma2MinusBeta := (hr0n_lt _ hg2b).mpr hr0a
      omega
  · have hcond : (decide (zn ≥ P.gamma1MinusBeta) || decide (r0n ≥ P.gamma2MinusBeta)) = false := by
      have ha : ¬ (zn ≥ P.gamma1MinusBeta) := fun h => h1 (Or.inl h)
      have hb : ¬ (r0n ≥ P.gamma2MinusBeta) := fun h => h1 (Or.inr h)
      simp [ha, hb]
    rw [hcond, if_neg Bool.false_ne_true, hct0n, opt_bind_some]
    dsimp only
    by_cases h2 : ct0n ≥ P.gamma2 ∨ Spec.weight P.k h > P.omega
    · have hcond2 : (decide (ct0n ≥ P.gamma2) || decide (Spec.weight P.k h > P.omega)) = true := by
        rcases h2 with h2 | h2 <;> simp [h2]
      rw [hcond2, if_pos rfl]
      refine ⟨false, rfl, ?_⟩
      constructor
      · intro hf; exact absurd hf Bool.false_ne_true
      · intro ⟨_, _, hct0a, hwa⟩
        have : ct0n < P.gamma2 := (hct0n_lt _ hg2).mpr hct0a
        omega
    · have hcond2 : (decide (ct0n ≥ P.gamma2) || decide (Spec.weight P.k h > P.omega)) = false := by
        have ha : ¬ (ct0n ≥ P.gamma2) := fun h => h2 (Or.inl h)
        have hb : ¬ (Spec.weight P.k h > P.omega) := fun h => h2 (Or.inr h)
        simp [ha, hb]
      rw [hcond2, if_neg Bool.false_ne_true]
      refine ⟨true, rfl, ?_⟩
      constructor
      · intro _
        exact ⟨(hzn_lt _ hg1b).mp (by omega),
               (hr0n_lt _ hg2b).mp (by omega),
               (hct0n_lt _ hg2).mp (by omega),
               by omega⟩
      · intro _; rfl

/-- Checked Rust `Signature::decode` norm gate (`lib.rs:122-124`): `!(z.infinity_norm() >= γ₁ - β)`. -/
def rustVerifierZCheck (P : MlDsaParams) (z : PolyVec) : Option Bool := do
  let zn ← rustVecInfNorm P.l z
  some (!(decide (zn ≥ P.gamma1MinusBeta)))

/-- Whenever a signature passes the signing rejection loop, the verifier's `Signature::decode`
`‖z‖∞ < γ₁ - β` check passes AND every coefficient of `z` lies in the `BitPack` range
`[-(γ₁ - 1), γ₁]` (so `encode_z` in `encode.rs:61` never panics). -/
theorem verifier_z_bound_holds (P : MlDsaParams) (hP : P ∈ allParams)
    (z r0 ct0 : PolyVec) (h : Spec.HintVec) (hz : VecWF P.l z)
    (hpass : PassesRejectionLoop P z r0 ct0 h) :
    rustVerifierZCheck P z = some true ∧
    ∀ i, i < P.l → ∀ j, j < 256 →
      z i j ≤ P.gamma1 ∨ Rust.Q - (P.gamma1 - 1) ≤ z i j := by
  have hcons := params_consistent_all P hP
  have hg1b : 0 < P.gamma1MinusBeta := by unfold MlDsaParams.gamma1MinusBeta; omega
  rcases rust_vecInfNorm_correct P.l z hz with ⟨zn, hzn, _, hzn_lt⟩
  have hzn_lt_b : zn < P.gamma1MinusBeta := (hzn_lt _ hg1b).mpr hpass.1
  constructor
  · unfold rustVerifierZCheck
    rw [hzn, opt_bind_some]
    have hnot : ¬ (zn ≥ P.gamma1MinusBeta) := by omega
    simp [hnot]
  · intro i hi j hj
    have hnij : specInfNorm (z i j) < P.gamma1MinusBeta := hpass.1 i hi j hj
    have hle : specInfNorm (z i j) ≤ P.gamma1 - 1 := by
      unfold MlDsaParams.gamma1MinusBeta at hnij; omega
    have hnorm := (elemInfNorm_le_iff_normLe (z i j) (P.gamma1 - 1) (hz i hi j hj) (by omega)).mp hle
    unfold Spec.normLe Spec.q at hnorm
    unfold Rust.Q
    rcases hnorm with h1 | h2
    · left; omega
    · right; omega

/-- Matrix-vector product in NTT domain (`algebra.rs:33-35`):
`(Â · v̂)[i][k] = ∑_{j=0}^{L-1} Â[i][j][k] · v̂[j][k] (mod q)`. -/
def nttMatVecMul (L : Nat) (A_hat : Nat → Nat → Poly) (v_hat : PolyVec) : PolyVec :=
  fun i k => fqSum L (fun j => fqMul (A_hat i j k) (v_hat j k))

private theorem nttMatVecMul_add (L : Nat) (A_hat : Nat → Nat → Poly) (u v : PolyVec) (i k : Nat) :
    nttMatVecMul L A_hat (fun j => polyAdd (u j) (v j)) i k =
      fqAdd (nttMatVecMul L A_hat u i k) (nttMatVecMul L A_hat v i k) := by
  unfold nttMatVecMul
  induction L with
  | zero => unfold fqSum fqAdd; simp
  | succ L ih =>
    unfold fqSum
    rw [ih]
    unfold polyAdd
    rw [fqMul_add_distrib]
    unfold fqAdd
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1
    omega

private theorem nttMatVecMul_scale_poly (L : Nat) (A_hat : Nat → Nat → Poly) (c_hat : Poly)
    (v_hat : PolyVec) (i k : Nat) :
    nttMatVecMul L A_hat (fun j => multiplyNtt c_hat (v_hat j)) i k =
      fqMul (c_hat k) (nttMatVecMul L A_hat v_hat i k) := by
  unfold nttMatVecMul multiplyNtt
  induction L with
  | zero => unfold fqSum fqMul; simp
  | succ L ih =>
    unfold fqSum
    rw [ih]
    change fqAdd (fqMul (c_hat k) _) (fqMul (A_hat i L k) (fqMul (c_hat k) (v_hat L k))) =
      fqMul (c_hat k) (fqAdd _ (fqMul (A_hat i L k) (v_hat L k)))
    rw [fqMul_add_distrib, ← fqMul_assoc, fqMul_comm (A_hat i L k), fqMul_assoc]

private theorem nttMatVecMul_congr (L : Nat) (A_hat : Nat → Nat → Poly) (u v : PolyVec)
    (h : ∀ j, j < L → ∀ k, k < 256 → u j k = v j k) (i k : Nat) (hk : k < 256) :
    nttMatVecMul L A_hat u i k = nttMatVecMul L A_hat v i k := by
  unfold nttMatVecMul
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold fqSum
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h L (Nat.lt_succ_self L) k hk]

private theorem fqAdd_neg_cancel (a b : Nat) :
    fqAdd (fqAdd a b) (fqNeg b) = a % Rust.Q := by
  rw [fqAdd_assoc, fqAdd_neg_self]
  simp [fqAdd]

private theorem fqSub_mod_cancel (a b : Nat) : fqSub (fqAdd a b) b = a % Rust.Q := by
  rw [fqSub_eq_add_neg, fqAdd_neg_cancel]

private theorem fqAdd_cast (a b : Nat) : (fqAdd a b : Int) = ((a : Int) + b) % Spec.q := by
  simp only [fqAdd, Int.natCast_emod, Int.natCast_add]
  rfl

private theorem fqSub_cast (a b : Nat) : (fqSub a b : Int) = ((a : Int) - b) % Spec.q := by
  have hb : b % Rust.Q ≤ a + Rust.Q := by
    have := Nat.mod_lt b (show 0 < Rust.Q by decide)
    omega
  simp only [fqSub, Int.natCast_emod, Int.natCast_sub hb, Int.natCast_add]
  change ((a : Int) + Spec.q - (b : Int) % Spec.q) % Spec.q = _
  rw [Int.sub_emod_emod, show (a : Int) + Spec.q - b = (a : Int) - b + Spec.q by omega,
    Int.add_emod_right]

private theorem fqSub_add_assoc_rearr (w as1 s2 t0 : Nat) :
    fqSub (fqAdd w as1) (fqSub (fqAdd as1 s2) t0) = fqAdd (fqSub w s2) t0 := by
  apply Int.ofNat.inj
  change (fqSub (fqAdd w as1) (fqSub (fqAdd as1 s2) t0) : Int) =
    (fqAdd (fqSub w s2) t0 : Int)
  simp only [fqSub_cast, fqAdd_cast, Int.emod_sub_emod, Int.sub_emod_emod, Int.emod_add_emod]
  congr 1
  omega

/-- Verifier's NTT reconstruction algebra (`verifying.rs:118-123` vs `signing.rs:74-78, 342` &
`signing/steps.rs:28-32, 43-45`):
Given `t = InvNTT(Â · NTT(s₁)) + s₂`, `(t₁, t₀) = Power2Round(t)`, `w = InvNTT(Â · NTT(y))`,
`z = y + InvNTT(ĉ · NTT(s₁))`, `cs₂ = InvNTT(ĉ · NTT(s₂))`, `ct₀ = InvNTT(ĉ · NTT(t₀))`,
the verifier's `w'_approx = InvNTT(Â · NTT(z) - ĉ · NTT(2^13 · t₁))` equals `w - cs₂ + ct₀`
in `R_q` (every polynomial `i < K`, every coefficient `j < 256`). -/
theorem verifier_wp_approx_eq (K L : Nat) (A_hat : Nat → Nat → Poly)
    (s1 y : PolyVec) (s2 t1 t0 : PolyVec) (c : Poly)
    -- KeyGen `Power2Round` relation: `2^13 * t1 + t0 ≡ InvNTT(A_hat * NTT(s1)) + s2 (mod Q)`
    (hp2r : ∀ i, i < K → ∀ j, j < 256 →
      fqAdd (fqMul (2 ^ 13) (t1 i j)) (t0 i j) =
        fqAdd (nttInv (nttMatVecMul L A_hat (fun m => ntt (s1 m)) i) j) (s2 i j)) :
    let c_hat := ntt c
    let w : PolyVec := fun i => nttInv (nttMatVecMul L A_hat (fun m => ntt (y m)) i)
    let cs1 : PolyVec := fun m => nttInv (multiplyNtt c_hat (ntt (s1 m)))
    let cs2 : PolyVec := fun i => nttInv (multiplyNtt c_hat (ntt (s2 i)))
    let ct0 : PolyVec := fun i => nttInv (multiplyNtt c_hat (ntt (t0 i)))
    let z : PolyVec := fun m => polyAdd (y m) (cs1 m)
    let t1_2d_hat : PolyVec := fun i => ntt (polyScale (2 ^ 13) (t1 i))
    let wp_approx : PolyVec := fun i =>
      nttInv (polySub (nttMatVecMul L A_hat (fun m => ntt (z m)) i)
                      (multiplyNtt c_hat (t1_2d_hat i)))
    ∀ i, i < K → ∀ j, j < 256 →
      wp_approx i j = fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j) := by
  intro c_hat w cs1 cs2 ct0 z t1_2d_hat wp_approx i hi j hj
  -- Show in NTT domain: `Â·NTT(z) - ĉ·NTT(2^13·t1) = Â·NTT(y) - ĉ·NTT(s2) + ĉ·NTT(t0)`
  have hntt_z : ∀ m, m < L → ∀ k, k < 256 →
      ntt (z m) k = polyAdd (ntt (y m)) (multiplyNtt c_hat (ntt (s1 m))) k := by
    intro m hm k hk
    show ntt (polyAdd (y m) (nttInv (multiplyNtt c_hat (ntt (s1 m))))) k = _
    rw [ntt_add]
    unfold polyAdd
    have hmul_wf : PolyWF (multiplyNtt c_hat (ntt (s1 m))) := fun _ _ => fqMul_lt _ _
    rw [ntt_nttInv _ hmul_wf k hk]
  have hntt_t1_2d : ∀ k, k < 256 →
      t1_2d_hat i k =
        fqSub (fqAdd (nttMatVecMul L A_hat (fun m => ntt (s1 m)) i k) (ntt (s2 i) k))
              (ntt (t0 i) k) := by
    intro k hk
    -- From `2^13 * t1 + t0 = InvNTT(A*s1) + s2`, take NTT of both sides
    have hpoly_eq : ∀ r, r < 256 →
        polyAdd (polyScale (2 ^ 13) (t1 i)) (t0 i) r =
        polyAdd (nttInv (nttMatVecMul L A_hat (fun m => ntt (s1 m)) i)) (s2 i) r :=
      fun r hr => hp2r i hi r hr
    have hntt_eq : ntt (polyAdd (polyScale (2 ^ 13) (t1 i)) (t0 i)) k =
                   ntt (polyAdd (nttInv (nttMatVecMul L A_hat (fun m => ntt (s1 m)) i)) (s2 i)) k :=
      ntt_congr hpoly_eq k hk
    rw [ntt_add, ntt_add] at hntt_eq
    unfold polyAdd at hntt_eq
    have hAs1_wf : PolyWF (nttMatVecMul L A_hat (fun m => ntt (s1 m)) i) :=
      fun _ _ => fqSum_lt L _
    rw [ntt_nttInv _ hAs1_wf k hk] at hntt_eq
    have hsub := congrArg (fun x => fqSub x (ntt (t0 i) k)) hntt_eq
    change fqSub (fqAdd (t1_2d_hat i k) (ntt (t0 i) k)) (ntt (t0 i) k) = _ at hsub
    rw [fqSub_mod_cancel, Nat.mod_eq_of_lt (ntt_wf _ k hk)] at hsub
    exact hsub
  -- Combine inside the NTT domain for every coordinate `k < 256`
  have hntt_match : ∀ k, k < 256 →
      polySub (nttMatVecMul L A_hat (fun m => ntt (z m)) i) (multiplyNtt c_hat (t1_2d_hat i)) k =
      polyAdd (polySub (nttMatVecMul L A_hat (fun m => ntt (y m)) i) (multiplyNtt c_hat (ntt (s2 i))))
              (multiplyNtt c_hat (ntt (t0 i))) k := by
    intro k hk
    unfold polySub polyAdd multiplyNtt
    rw [nttMatVecMul_congr L A_hat (fun m => ntt (z m))
          (fun m => polyAdd (ntt (y m)) (multiplyNtt c_hat (ntt (s1 m)))) hntt_z i k hk]
    rw [nttMatVecMul_add, nttMatVecMul_scale_poly, hntt_t1_2d k hk]
    rw [fqMul_sub_distrib, fqMul_add_distrib]
    exact fqSub_add_assoc_rearr _ _ _ _
  change nttInv (polySub (nttMatVecMul L A_hat (fun m => ntt (z m)) i)
                         (multiplyNtt c_hat (t1_2d_hat i))) j = _
  rw [nttInv_congr hntt_match j hj, nttInv_add, polyAdd, nttInv_sub]
  rfl

/-! ### Coefficient-level Hint Reconstruction Theorems (Spec & Checked Rust) -/

private theorem highBits_mod_q (γ2 r : Int) :
    Spec.highBits γ2 (r % Spec.q) = Spec.highBits γ2 r := by
  unfold Spec.highBits Spec.decompose Spec.modPM
  rw [Int.emod_emod]

private theorem specInfNorm_toZq (x : Int) : specInfNorm (Spec.toZq x) = specInfNorm x := by
  have h : 0 ≤ x % Spec.q := Int.emod_nonneg _ (by decide)
  unfold Spec.toZq
  rw [Int.toNat_of_nonneg h, specInfNorm_emod]

private theorem highBits_fqSub_add_centered (γ2 : Int) (w cs2 : Nat) :
    Spec.highBits γ2 ((fqSub w cs2 : Nat) + Spec.modPM (cs2 : Int) Spec.q) =
      Spec.highBits γ2 w := by
  rw [← highBits_mod_q γ2 ((fqSub w cs2 : Nat) + Spec.modPM (cs2 : Int) Spec.q)]
  rw [Int.add_emod, modPM_emod, fqSub_cast]
  simp only [Int.emod_emod, Int.emod_add_emod, Int.add_emod_emod, Int.sub_add_cancel,
    highBits_mod_q]

private theorem lowBits_interval {low γ : Int} {β : Nat}
    (hγ : γ ≤ 4190208) (hβ : (β : Int) ≤ γ) (hrange : -γ ≤ low ∧ low ≤ γ)
    (hnorm : specInfNorm low < γ.toNat - β) :
    -(γ - (β : Int)) < low ∧ low < γ - (β : Int) := by
  have hcenter := modPM_eq_of_bound low (by omega) (by omega)
  unfold specInfNorm at hnorm
  rw [hcenter] at hnorm
  omega

private theorem highBits_restore_44 (u e : Int)
    (hr0 : specInfNorm (Spec.lowBits Spec.gamma2_44 u) < 95154)
    (he : e.natAbs ≤ 78) :
    Spec.highBits Spec.gamma2_44 u = Spec.highBits Spec.gamma2_44 (u + e) := by
  have hrange := Proofs.decompose_44_bounds_and_reconstruct u
  have hlow : -Spec.gamma2_44 ≤ Spec.lowBits Spec.gamma2_44 u ∧
      Spec.lowBits Spec.gamma2_44 u ≤ Spec.gamma2_44 := ⟨hrange.2.2.1, hrange.2.2.2.1⟩
  have hr0_int := lowBits_interval (β := 78) (γ := Spec.gamma2_44)
    (by decide) (by decide) hlow hr0
  exact (highBits_add_small_lowBits_44 u e 78 (by decide) (by decide)
    hr0_int.1 hr0_int.2 (by omega) (by omega)).symm

/-- Coefficient-level ML-DSA-44 signing-to-verification hint reconstruction (Rust checked model):
given `w, cs2, ct0 < Q` with `‖LowBits(w - cs2)‖∞ < γ₂ - β`, `‖cs2‖∞ ≤ β`, and `‖ct0‖∞ < γ₂`,
`UseHint(MakeHint(-ct0, w - cs2 + ct0), w - cs2 + ct0) = HighBits(w)`. -/
theorem rust_useHint_reconstruct_44 (w cs2 ct0 : Nat)
    (hw : w < Rust.Q) (_hcs2 : cs2 < Rust.Q) (hct0 : ct0 < Rust.Q)
    (hr0 : specInfNorm (Spec.lowBits Spec.gamma2_44 ((fqSub w cs2 : Nat) : Int)) < mlDsa44.gamma2MinusBeta)
    (hcs2_b : specInfNorm cs2 ≤ mlDsa44.beta)
    (hct0_b : specInfNorm ct0 < mlDsa44.gamma2) :
    let u := fqSub w cs2
    let wp := fqAdd u ct0
    let negCt0 := fqNeg ct0
    (do let h ← Rust.makeHint Rust.twoGamma2_44 negCt0 wp
        Rust.useHint Rust.twoGamma2_44 h wp) =
      Rust.highBits Rust.twoGamma2_44 w := by
  intro u wp negCt0
  have hu_lt : u < Rust.Q := fqSub_lt _ _
  have hwp_lt : wp < Rust.Q := fqAdd_lt _ _
  have hneg_lt : negCt0 < Rust.Q := fqNeg_lt _
  have hneg_norm : Spec.normLe negCt0 Spec.gamma2_44.toNat := by
    have h1 : specInfNorm negCt0 ≤ Spec.gamma2_44.toNat := by
      rw [elemInfNorm_neg ct0 hct0]
      simp only [mlDsa44, Spec.gamma2_44, Spec.q] at hct0_b ⊢; omega
    exact (elemInfNorm_le_iff_normLe negCt0 _ hneg_lt
      (by unfold Spec.gamma2_44 Spec.q Rust.Q; decide)).mp h1
  have hadd := rustElemAdd_eq hwp_lt hneg_lt
  have hcancel : fqAdd wp negCt0 = u := by
    change fqAdd (fqAdd u ct0) (fqNeg ct0) = u
    rw [fqAdd_neg_cancel, Nat.mod_eq_of_lt hu_lt]
  calc
    _ = (do let t ← Rust.elemAdd wp negCt0; Rust.highBits Rust.twoGamma2_44 t) :=
      Proofs.rust_useHint_makeHint_44 negCt0 wp hneg_lt hwp_lt hneg_norm
    _ = Rust.highBits Rust.twoGamma2_44 u := by rw [hadd, opt_bind_some, hcancel]
    _ = some (Spec.highBits Spec.gamma2_44 (u : Int)).toNat :=
      Proofs.highBits_44_eq_spec u hu_lt
    _ = some (Spec.highBits Spec.gamma2_44 (w : Int)).toNat :=
      congrArg (fun x : Int => some x.toNat)
        ((highBits_restore_44 (u : Int) (Spec.modPM (cs2 : Int) Spec.q) hr0 hcs2_b).trans
          (highBits_fqSub_add_centered Spec.gamma2_44 w cs2))
    _ = Rust.highBits Rust.twoGamma2_44 w := (Proofs.highBits_44_eq_spec w hw).symm

private theorem highBits_restore_65_87 (u e : Int) (β : Nat) (hβ : β < 261888)
    (hr0 : specInfNorm (Spec.lowBits Spec.gamma2_65_87 u) < 261888 - β)
    (he : e.natAbs ≤ β) :
    Spec.highBits Spec.gamma2_65_87 u = Spec.highBits Spec.gamma2_65_87 (u + e) := by
  have hrange := Proofs.decompose_65_87_bounds_and_reconstruct u
  have hlow : -Spec.gamma2_65_87 ≤ Spec.lowBits Spec.gamma2_65_87 u ∧
      Spec.lowBits Spec.gamma2_65_87 u ≤ Spec.gamma2_65_87 := ⟨hrange.2.2.1, hrange.2.2.2.1⟩
  have hr0_int := lowBits_interval (β := β) (γ := Spec.gamma2_65_87)
    (by decide) (by change (β : Int) ≤ 261888; omega) hlow hr0
  exact (highBits_add_small_lowBits_65_87 u e β (by omega) (by change (β : Int) < 261888; omega)
    hr0_int.1 hr0_int.2 (by omega) (by omega)).symm

/-- Coefficient-level ML-DSA-65/87 signing-to-verification hint reconstruction (Rust checked model):
given `w, cs2, ct0 < Q`, `β < γ₂ = 261888`, `‖LowBits(w - cs2)‖∞ < γ₂ - β`, `‖cs2‖∞ ≤ β`, and
`‖ct0‖∞ < γ₂`, `UseHint(MakeHint(-ct0, w - cs2 + ct0), w - cs2 + ct0) = HighBits(w)`. -/
theorem rust_useHint_reconstruct_65_87 (β : Nat) (hβ : β < 261888)
    (w cs2 ct0 : Nat) (hw : w < Rust.Q) (_hcs2 : cs2 < Rust.Q) (hct0 : ct0 < Rust.Q)
    (hr0 : specInfNorm (Spec.lowBits Spec.gamma2_65_87 ((fqSub w cs2 : Nat) : Int)) < 261888 - β)
    (hcs2_b : specInfNorm cs2 ≤ β)
    (hct0_b : specInfNorm ct0 < 261888) :
    let u := fqSub w cs2
    let wp := fqAdd u ct0
    let negCt0 := fqNeg ct0
    (do let h ← Rust.makeHint Rust.twoGamma2_65_87 negCt0 wp
        Rust.useHint Rust.twoGamma2_65_87 h wp) =
      Rust.highBits Rust.twoGamma2_65_87 w := by
  intro u wp negCt0
  have hu_lt : u < Rust.Q := fqSub_lt _ _
  have hwp_lt : wp < Rust.Q := fqAdd_lt _ _
  have hneg_lt : negCt0 < Rust.Q := fqNeg_lt _
  have hneg_norm : Spec.normLe negCt0 Spec.gamma2_65_87.toNat := by
    have h1 : specInfNorm negCt0 ≤ Spec.gamma2_65_87.toNat := by
      rw [elemInfNorm_neg ct0 hct0]
      simp only [Spec.gamma2_65_87, Spec.q] at *; omega
    exact (elemInfNorm_le_iff_normLe negCt0 _ hneg_lt
      (by unfold Spec.gamma2_65_87 Spec.q Rust.Q; decide)).mp h1
  have hadd := rustElemAdd_eq hwp_lt hneg_lt
  have hcancel : fqAdd wp negCt0 = u := by
    change fqAdd (fqAdd u ct0) (fqNeg ct0) = u
    rw [fqAdd_neg_cancel, Nat.mod_eq_of_lt hu_lt]
  calc
    _ = (do let t ← Rust.elemAdd wp negCt0; Rust.highBits Rust.twoGamma2_65_87 t) :=
      Proofs.rust_useHint_makeHint_65_87 negCt0 wp hneg_lt hwp_lt hneg_norm
    _ = Rust.highBits Rust.twoGamma2_65_87 u := by rw [hadd, opt_bind_some, hcancel]
    _ = some (Spec.highBits Spec.gamma2_65_87 (u : Int)).toNat :=
      Proofs.highBits_65_87_eq_spec u hu_lt
    _ = some (Spec.highBits Spec.gamma2_65_87 (w : Int)).toNat :=
      congrArg (fun x : Int => some x.toNat)
        ((highBits_restore_65_87 (u : Int) (Spec.modPM (cs2 : Int) Spec.q) β hβ hr0 hcs2_b).trans
          (highBits_fqSub_add_centered Spec.gamma2_65_87 w cs2))
    _ = Rust.highBits Rust.twoGamma2_65_87 w := (Proofs.highBits_65_87_eq_spec w hw).symm

/-- Direct single-perturbation corollary (`UseHint(MakeHint(ct0, w - ct0), w - ct0) = HighBits(w)`)
for both `γ₂ = 95232` (ML-DSA-44) and `γ₂ = 261888` (ML-DSA-65/87) whenever `‖ct0‖∞ < γ₂`. -/
theorem useHint_w_minus_ct0_reconstruct (w ct0 : Nat) (hw : w < Rust.Q) (hct0 : ct0 < Rust.Q) :
    (specInfNorm ct0 < 95232 →
      (do let h ← Rust.makeHint Rust.twoGamma2_44 ct0 (fqSub w ct0)
          Rust.useHint Rust.twoGamma2_44 h (fqSub w ct0)) =
        Rust.highBits Rust.twoGamma2_44 w) ∧
    (specInfNorm ct0 < 261888 →
      (do let h ← Rust.makeHint Rust.twoGamma2_65_87 ct0 (fqSub w ct0)
          Rust.useHint Rust.twoGamma2_65_87 h (fqSub w ct0)) =
        Rust.highBits Rust.twoGamma2_65_87 w) := by
  have hsub_lt : fqSub w ct0 < Rust.Q := fqSub_lt _ _
  have hcancel : fqAdd (fqSub w ct0) ct0 = w := by
    apply Int.ofNat.inj
    change (fqAdd (fqSub w ct0) ct0 : Int) = (w : Int)
    rw [fqAdd_cast, fqSub_cast, Int.emod_add_emod, Int.sub_add_cancel]
    exact Int.emod_eq_of_lt (by omega) (by unfold Rust.Q Spec.q at *; omega)
  constructor
  · intro hlt
    have hnorm : Spec.normLe ct0 Spec.gamma2_44.toNat :=
      (elemInfNorm_le_iff_normLe ct0 _ hct0 (by unfold Spec.gamma2_44 Spec.q Rust.Q; decide)).mp
        (by unfold Spec.gamma2_44 Spec.q; omega)
    rw [Proofs.rust_useHint_makeHint_44 ct0 (fqSub w ct0) hct0 hsub_lt hnorm,
        rustElemAdd_eq hsub_lt hct0, opt_bind_some, hcancel]
  · intro hlt
    have hnorm : Spec.normLe ct0 Spec.gamma2_65_87.toNat :=
      (elemInfNorm_le_iff_normLe ct0 _ hct0 (by unfold Spec.gamma2_65_87 Spec.q Rust.Q; decide)).mp
        (by unfold Spec.gamma2_65_87 Spec.q; omega)
    rw [Proofs.rust_useHint_makeHint_65_87 ct0 (fqSub w ct0) hct0 hsub_lt hnorm,
        rustElemAdd_eq hsub_lt hct0, opt_bind_some, hcancel]

/-- End-to-end Signing Rejection-Loop Soundness across ALL 3 FIPS 204 parameter sets
(ML-DSA-44, ML-DSA-65, ML-DSA-87):
whenever a candidate `(z, r0, ct0, h)` passes the Rust signing rejection loop
(`‖z‖∞ < γ₁ - β`, `‖r₀‖∞ < γ₂ - β`, `‖ct₀‖∞ < γ₂`, `weight(h) ≤ ω`), where
`r0[i][j] = LowBits(w[i][j] - cs2[i][j])`, `‖cs2‖∞ ≤ β`, and
`h[i][j] = MakeHint(-ct0[i][j], w[i][j] - cs2[i][j] + ct0[i][j])`, then unconditionally:
1. The verifier's `Signature::decode` norm gate `‖z‖∞ < γ₁ - β` passes (and `z` is in `BitPack` range).
2. `Hint::bit_unpack(Hint::bit_pack(h)) = some h` (canonical round-trip).
3. For every polynomial `i < P.k` and coefficient `j < 256`, the verifier's `UseHint` on
   `w'_approx[i][j] = w[i][j] - cs2[i][j] + ct0[i][j]` succeeds without panic and reconstructs
   `HighBits(w[i][j])` identically. -/
theorem signing_loop_soundness_all_params (P : MlDsaParams) (hP : P ∈ allParams)
    (w cs2 ct0 r0 : PolyVec) (z : PolyVec) (h : Spec.HintVec)
    (hw : VecWF P.k w) (hcs2 : VecWF P.k cs2) (hct0 : VecWF P.k ct0)
    (hr0_wf : VecWF P.k r0) (hz : VecWF P.l z) (hh_wf : Spec.HintWF P.k h)
    -- `r0 = LowBits(w - cs2)` as computed by `steps::response` (`signing/steps.rs:31`)
    (hr0_def : ∀ i, i < P.k → ∀ j, j < 256 →
      Rust.lowBits P.twoGamma2 (fqSub (w i j) (cs2 i j)) = some (r0 i j))
    -- `‖cs2‖∞ ≤ β` (guaranteed by `challenge_mul_negacyclic_bound` on `c` and `s2`)
    (hcs2_bound : ∀ i, i < P.k → ∀ j, j < 256 → specInfNorm (cs2 i j) ≤ P.beta)
    -- `h = MakeHint(-ct0, w - cs2 + ct0)` (`signing.rs:363-364`)
    (hh_def : ∀ i, i < P.k → ∀ j, j < 256 →
      Rust.makeHint P.twoGamma2 (fqNeg (ct0 i j)) (fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j)) =
        some (h i j))
    -- Candidate passes the Rust signing rejection loop (`signing.rs:356-368`)
    (haccept : rustRejectionCheck P z r0 ct0 h = some true) :
    rustVerifierZCheck P z = some true ∧
    (∀ i, i < P.l → ∀ j, j < 256 → z i j ≤ P.gamma1 ∨ Rust.Q - (P.gamma1 - 1) ≤ z i j) ∧
    Rust.bitUnpack P.omega P.k (Rust.bitPack P.omega P.k h) = some h ∧
    (∀ i, i < P.k → ∀ j, j < 256 →
      Rust.useHint P.twoGamma2 (h i j) (fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j)) =
        Rust.highBits P.twoGamma2 (w i j)) := by
  rcases rustRejectionCheck_eq_spec P hP z r0 ct0 h hz hr0_wf hct0 with ⟨b, hb, hiff⟩
  rw [hb] at haccept
  have hb_true : b = true := Option.some.inj haccept
  have hpass : PassesRejectionLoop P z r0 ct0 h := hiff.mp hb_true
  have hz_ok := verifier_z_bound_holds P hP z r0 ct0 h hz hpass
  have hcons := params_consistent_all P hP
  have hhint_rt : Rust.bitUnpack P.omega P.k (Rust.bitPack P.omega P.k h) = some h :=
    Proofs.bitUnpack_bitPack P.omega P.k h hh_wf hpass.2.2.2 (by omega)
  refine ⟨hz_ok.1, hz_ok.2, hhint_rt, ?_⟩
  intro i hi j hj
  have hmh := hh_def i hi j hj
  have hu_lt : fqSub (w i j) (cs2 i j) < Rust.Q := Nat.mod_lt _ (by unfold Rust.Q; decide)
  simp only [allParams, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · -- ML-DSA-44 (`twoGamma2 = 190464`, `gamma2 = 95232`, `beta = 78`)
    have hlow := Proofs.lowBits_44_eq_spec (fqSub (w i j) (cs2 i j)) hu_lt
    have hr0_spec := hr0_def i hi j hj
    change Rust.lowBits Rust.twoGamma2_44 (fqSub (w i j) (cs2 i j)) = some (r0 i j) at hr0_spec
    rw [hlow] at hr0_spec
    have hr0_eq : r0 i j = Spec.toZq (Spec.lowBits Spec.gamma2_44 (fqSub (w i j) (cs2 i j))) :=
      (Option.some.inj hr0_spec).symm
    have hr0_norm : specInfNorm (Spec.lowBits Spec.gamma2_44 ((fqSub (w i j) (cs2 i j) : Nat) : Int)) <
                    mlDsa44.gamma2MinusBeta := by
      have h1 := hpass.2.1 i hi j hj
      rwa [hr0_eq, specInfNorm_toZq] at h1
    have hrec := rust_useHint_reconstruct_44 (w i j) (cs2 i j) (ct0 i j)
      (hw i hi j hj) (hcs2 i hi j hj) (hct0 i hi j hj)
      hr0_norm (hcs2_bound i hi j hj) (hpass.2.2.1 i hi j hj)
    change Rust.makeHint Rust.twoGamma2_44 (fqNeg (ct0 i j))
             (fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j)) = some (h i j) at hmh
    change Rust.useHint Rust.twoGamma2_44 (h i j)
             (fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j)) = Rust.highBits Rust.twoGamma2_44 (w i j)
    dsimp only at hrec
    rw [hmh, opt_bind_some] at hrec
    exact hrec
  · -- ML-DSA-65 (`twoGamma2 = 523776`, `gamma2 = 261888`, `beta = 196`)
    have hlow := Proofs.lowBits_65_87_eq_spec (fqSub (w i j) (cs2 i j)) hu_lt
    have hr0_spec := hr0_def i hi j hj
    change Rust.lowBits Rust.twoGamma2_65_87 (fqSub (w i j) (cs2 i j)) = some (r0 i j) at hr0_spec
    rw [hlow] at hr0_spec
    have hr0_eq : r0 i j = Spec.toZq (Spec.lowBits Spec.gamma2_65_87 (fqSub (w i j) (cs2 i j))) :=
      (Option.some.inj hr0_spec).symm
    have hr0_norm : specInfNorm (Spec.lowBits Spec.gamma2_65_87 ((fqSub (w i j) (cs2 i j) : Nat) : Int)) <
                    261888 - mlDsa65.beta := by
      have h1 := hpass.2.1 i hi j hj
      rwa [hr0_eq, specInfNorm_toZq] at h1
    have hrec := rust_useHint_reconstruct_65_87 mlDsa65.beta (by unfold mlDsa65; decide)
      (w i j) (cs2 i j) (ct0 i j)
      (hw i hi j hj) (hcs2 i hi j hj) (hct0 i hi j hj)
      hr0_norm (hcs2_bound i hi j hj) (hpass.2.2.1 i hi j hj)
    change Rust.makeHint Rust.twoGamma2_65_87 (fqNeg (ct0 i j))
             (fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j)) = some (h i j) at hmh
    change Rust.useHint Rust.twoGamma2_65_87 (h i j)
             (fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j)) = Rust.highBits Rust.twoGamma2_65_87 (w i j)
    dsimp only at hrec
    rw [hmh, opt_bind_some] at hrec
    exact hrec
  · -- ML-DSA-87 (`twoGamma2 = 523776`, `gamma2 = 261888`, `beta = 120`)
    have hlow := Proofs.lowBits_65_87_eq_spec (fqSub (w i j) (cs2 i j)) hu_lt
    have hr0_spec := hr0_def i hi j hj
    change Rust.lowBits Rust.twoGamma2_65_87 (fqSub (w i j) (cs2 i j)) = some (r0 i j) at hr0_spec
    rw [hlow] at hr0_spec
    have hr0_eq : r0 i j = Spec.toZq (Spec.lowBits Spec.gamma2_65_87 (fqSub (w i j) (cs2 i j))) :=
      (Option.some.inj hr0_spec).symm
    have hr0_norm : specInfNorm (Spec.lowBits Spec.gamma2_65_87 ((fqSub (w i j) (cs2 i j) : Nat) : Int)) <
                    261888 - mlDsa87.beta := by
      have h1 := hpass.2.1 i hi j hj
      rwa [hr0_eq, specInfNorm_toZq] at h1
    have hrec := rust_useHint_reconstruct_65_87 mlDsa87.beta (by unfold mlDsa87; decide)
      (w i j) (cs2 i j) (ct0 i j)
      (hw i hi j hj) (hcs2 i hi j hj) (hct0 i hi j hj)
      hr0_norm (hcs2_bound i hi j hj) (hpass.2.2.1 i hi j hj)
    change Rust.makeHint Rust.twoGamma2_65_87 (fqNeg (ct0 i j))
             (fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j)) = some (h i j) at hmh
    change Rust.useHint Rust.twoGamma2_65_87 (h i j)
             (fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j)) = Rust.highBits Rust.twoGamma2_65_87 (w i j)
    dsimp only at hrec
    rw [hmh, opt_bind_some] at hrec
    exact hrec

/-- An accepted signing attempt passes the verifier norm gate and reconstructs the signer's
high bits from the verifier's NTT computation. The challenge and secret satisfy the
coefficient bounds from `SampleInBall` and `ExpandS`, respectively. -/
theorem accepted_signing_attempt (P : MlDsaParams) (hP : P ∈ allParams)
    (A_hat : Nat → Nat → Poly) (y s1 s2 t1 t0 : PolyVec) (c : Poly)
    (hc : IsChallengePoly P.tau c)
    (hs2 : ∀ i, i < P.k → PolyNormLe P.eta (s2 i))
    (hp2r : ∀ i, i < P.k → ∀ j, j < 256 →
      fqAdd (fqMul (2 ^ 13) (t1 i j)) (t0 i j) =
        fqAdd (nttInv (nttMatVecMul P.l A_hat (fun m => ntt (s1 m)) i) j) (s2 i j))
    (r0 : PolyVec) (h : Spec.HintVec) (hr0 : VecWF P.k r0) (hh : Spec.HintWF P.k h) :
    let c_hat := ntt c
    let w : PolyVec := fun i => nttInv (nttMatVecMul P.l A_hat (fun m => ntt (y m)) i)
    let z : PolyVec := fun i => polyAdd (y i) (nttInv (multiplyNtt c_hat (ntt (s1 i))))
    let cs2 : PolyVec := fun i => nttInv (multiplyNtt c_hat (ntt (s2 i)))
    let ct0 : PolyVec := fun i => nttInv (multiplyNtt c_hat (ntt (t0 i)))
    let wp_approx : PolyVec := fun i =>
      nttInv (polySub (nttMatVecMul P.l A_hat (fun m => ntt (z m)) i)
        (multiplyNtt c_hat (ntt (polyScale (2 ^ 13) (t1 i)))))
    (∀ i, i < P.k → ∀ j, j < 256 →
      Rust.lowBits P.twoGamma2 (fqSub (w i j) (cs2 i j)) = some (r0 i j)) →
    (∀ i, i < P.k → ∀ j, j < 256 →
      Rust.makeHint P.twoGamma2 (fqNeg (ct0 i j)) (fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j)) =
        some (h i j)) →
    rustRejectionCheck P z r0 ct0 h = some true →
    rustVerifierZCheck P z = some true ∧
    (∀ i, i < P.l → ∀ j, j < 256 → Rust.modPlusMinus Rust.Q (z i j) = some (z i j)) ∧
    Rust.bitUnpack P.omega P.k (Rust.bitPack P.omega P.k h) = some h ∧
    (∀ i, i < P.k → ∀ j, j < 256 →
      Rust.useHint P.twoGamma2 (h i j) (wp_approx i j) = Rust.highBits P.twoGamma2 (w i j)) := by
  intro c_hat w z cs2 ct0 wp_approx hr0_def hh_def haccept
  have hw : VecWF P.k w := fun i _ => nttInv_wf _
  have hz : VecWF P.l z := fun i _ j _ => fqAdd_lt _ _
  have hcs2 : VecWF P.k cs2 := fun i _ => nttInv_wf _
  have hct0 : VecWF P.k ct0 := fun i _ => nttInv_wf _
  have hparams := params_consistent_all P hP
  have hbeta : P.tau * P.eta ≤ (Rust.Q - 1) / 2 := by omega
  have hcs2_bound : ∀ i, i < P.k → ∀ j, j < 256 → specInfNorm (cs2 i j) ≤ P.beta := by
    intro i hi j hj
    change specInfNorm (nttInv (multiplyNtt (ntt c) (ntt (s2 i))) j) ≤ P.beta
    rw [nttInv_multiplyNtt c (s2 i) hc.1 (hs2 i hi).1 j hj, hparams.1]
    exact (challenge_mul_negacyclic_bound P.tau P.eta c (s2 i) hc (hs2 i hi) hbeta).2 j hj
  obtain ⟨hz_check, _, hh_roundtrip, huse⟩ :=
    signing_loop_soundness_all_params P hP w cs2 ct0 r0 z h hw hcs2 hct0 hr0 hz hh
      hr0_def hcs2_bound hh_def haccept
  refine ⟨hz_check, fun i hi j hj => modPlusMinus_specQ_id _ (hz i hi j hj), hh_roundtrip, ?_⟩
  intro i hi j hj
  have hwp : wp_approx i j = fqAdd (fqSub (w i j) (cs2 i j)) (ct0 i j) :=
    verifier_wp_approx_eq P.k P.l A_hat s1 y s2 t1 t0 c hp2r i hi j hj
  rw [hwp, huse i hi j hj]

end SigningLoop
