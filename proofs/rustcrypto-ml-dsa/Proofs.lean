import Spec
import RustModel

/-!
# Formal Proofs for RustCrypto `ml-dsa` (FIPS 204)

Machine-checked Lean 4.33.1 proofs (zero `sorry`, zero external dependencies, pure kernel tactics)
covering:
1. Group 1 — `Power2Round` (FIPS 204 Alg 35)
2. Group 2 — `Decompose`, `HighBits`, `LowBits` (FIPS 204 Algs 36, 37, 38) for ML-DSA-44 and ML-DSA-65/87
3. Group 3 — `MakeHint`, `UseHint` (FIPS 204 Algs 39, 40) and hint-reconstruction identity
4. Group 4 — `HintBitPack`, `HintBitUnpack` (FIPS 204 Algs 20, 21) bijection and strict rejection
-/

namespace Proofs

/-! ## Shared low-level Rust arithmetic & constant-time lemmas -/

private theorem opt_bind_some {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

private theorem opt_pure {α : Type} (x : α) :
    (pure x : Option α) = some x := rfl

private theorem opt_bind_pure {α : Type} (x : Option α) :
    (x >>= pure) = x := by
  cases x <;> rfl

private theorem smallReduce_of_lt_two_Q {x : Nat} (hx : x < 2 * Rust.Q) :
    Rust.smallReduce x = some (x % Rust.Q) := by
  unfold Rust.smallReduce Rust.sub32 Rust.ctSelect Rust.Q at *
  split <;> simp_all <;> omega

private theorem elemAdd_eq {a b : Nat} (ha : a < Rust.Q) (hb : b < Rust.Q) :
    Rust.elemAdd a b = some ((a + b) % Rust.Q) := by
  unfold Rust.elemAdd Rust.add32 Rust.Q at *
  have h1 : a + b < 2 ^ 32 := by omega
  rw [if_pos h1, opt_bind_some]
  exact smallReduce_of_lt_two_Q (by unfold Rust.Q; omega)

private theorem elemSub_eq {a b : Nat} (ha : a < Rust.Q) (hb : b < Rust.Q) :
    Rust.elemSub a b = some ((a + Rust.Q - b) % Rust.Q) := by
  unfold Rust.elemSub Rust.add32 Rust.sub32 Rust.Q at *
  have h1 : a + 8380417 < 2 ^ 32 := by omega
  have h2 : b ≤ a + 8380417 := by omega
  rw [if_pos h1, opt_bind_some, if_pos h2, opt_bind_some]
  exact smallReduce_of_lt_two_Q (by unfold Rust.Q; omega)

/-! ### Barrett reduction and constant-time division for ML-DSA moduli -/

private theorem nat_log2_eq {n k : Nat} (hn : n ≠ 0) (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) :
    Nat.log2 n = k := by
  have hge : k ≤ Nat.log2 n := (Nat.le_log2 hn).mpr h1
  have hlt : Nat.log2 n < k + 1 := (Nat.log2_lt hn).mpr h2
  omega

private theorem barrettShift_pow2d : Rust.barrettShift (2 ^ 13) = 28 := by
  unfold Rust.barrettShift
  rw [nat_log2_eq (k := 13) (by decide) (by decide) (by decide)]

private theorem barrettMult_pow2d : Rust.barrettMultiplier (2 ^ 13) = 32768 := by
  unfold Rust.barrettMultiplier
  rw [barrettShift_pow2d]

private theorem barrettShift_44 : Rust.barrettShift Rust.twoGamma2_44 = 36 := by
  unfold Rust.barrettShift Rust.twoGamma2_44 Rust.Q
  rw [nat_log2_eq (k := 17) (by decide) (by decide) (by decide)]

private theorem barrettMult_44 : Rust.barrettMultiplier Rust.twoGamma2_44 = 360800 := by
  unfold Rust.barrettMultiplier
  rw [barrettShift_44]
  unfold Rust.twoGamma2_44 Rust.Q
  decide

private theorem barrettShift_65_87 : Rust.barrettShift Rust.twoGamma2_65_87 = 38 := by
  unfold Rust.barrettShift Rust.twoGamma2_65_87 Rust.Q
  rw [nat_log2_eq (k := 18) (by decide) (by decide) (by decide)]

private theorem barrettMult_65_87 : Rust.barrettMultiplier Rust.twoGamma2_65_87 = 524800 := by
  unfold Rust.barrettMultiplier
  rw [barrettShift_65_87]
  unfold Rust.twoGamma2_65_87 Rust.Q
  decide

private theorem ctDivMult_44 : Rust.ctDivMultiplier Rust.twoGamma2_44 = 1477838210 := by
  unfold Rust.ctDivMultiplier Rust.ctDivShift Rust.twoGamma2_44 Rust.Q
  decide

private theorem ctDivMult_65_87 : Rust.ctDivMultiplier Rust.twoGamma2_65_87 = 537395713 := by
  unfold Rust.ctDivMultiplier Rust.ctDivShift Rust.twoGamma2_65_87 Rust.Q
  decide

private theorem barrettReduce_pow2d {x : Nat} (hx : x < Rust.Q) :
    Rust.barrettReduce (2 ^ 13) x = some (x % 2 ^ 13) := by
  unfold Rust.barrettReduce
  rw [barrettShift_pow2d, barrettMult_pow2d]
  unfold Rust.mul64 Rust.shr64 Rust.sub64 Rust.trunc32 Rust.wrappingSub64 Rust.ctSelect Rust.Q at *
  have h1 : x * 32768 < 2 ^ 64 := by omega
  have h2 : (28 : Nat) < 64 := by omega
  have h4 : (x * 32768 / 2 ^ 28) * 2 ^ 13 ≤ x := by
    have hpow : (2 : Nat) ^ 28 = 268435456 := by decide
    have hpow13 : (2 : Nat) ^ 13 = 8192 := by decide
    rw [hpow, hpow13]; omega
  have h3 : (x * 32768 / 2 ^ 28) * 2 ^ 13 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt h4 (by omega)
  rw [if_pos h1, opt_bind_some, if_pos h2, opt_bind_some, if_pos h3, opt_bind_some, if_pos h4, opt_bind_some, opt_pure]
  congr 1
  have hpow28 : (2 : Nat) ^ 28 = 268435456 := by decide
  have hpow13 : (2 : Nat) ^ 13 = 8192 := by decide
  have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [hpow28, hpow13, hpow32, hpow64]
  have hrem : x - x * 32768 / 268435456 * 8192 < 16384 := by omega
  have hdecomp : x = x * 32768 / 268435456 * 8192 + (x - x * 32768 / 268435456 * 8192) := by omega
  generalize x - x * 32768 / 268435456 * 8192 = rem at hrem hdecomp ⊢
  generalize x * 32768 / 268435456 = q at hdecomp
  split <;> simp only [decide_eq_true_eq] at * <;> omega

private theorem barrettReduce_44 {x : Nat} (hx : x < Rust.Q) :
    Rust.barrettReduce Rust.twoGamma2_44 x = some (x % Rust.twoGamma2_44) := by
  unfold Rust.barrettReduce
  rw [barrettShift_44, barrettMult_44]
  unfold Rust.mul64 Rust.shr64 Rust.sub64 Rust.trunc32 Rust.wrappingSub64 Rust.ctSelect
    Rust.twoGamma2_44 Rust.Q at *
  have hM : 2 * ((8380417 - 1) / 88) = 190464 := by decide
  have hpow36 : (2 : Nat) ^ 36 = 68719476736 := by decide
  have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [hM, hpow36, hpow64]
  have h1 : x * 360800 < 18446744073709551616 := by omega
  have h2 : (36 : Nat) < 64 := by omega
  have h4 : x * 360800 / 68719476736 * 190464 ≤ x := by omega
  have h3 : x * 360800 / 68719476736 * 190464 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt h4 (by omega)
  rw [if_pos h1, opt_bind_some, if_pos h2, opt_bind_some, if_pos h3, opt_bind_some, if_pos h4, opt_bind_some, opt_pure]
  congr 1
  rw [hpow32]
  have hrem : x - x * 360800 / 68719476736 * 190464 < 380928 := by omega
  have hdecomp : x = x * 360800 / 68719476736 * 190464 + (x - x * 360800 / 68719476736 * 190464) := by omega
  generalize x - x * 360800 / 68719476736 * 190464 = rem at hrem hdecomp ⊢
  generalize x * 360800 / 68719476736 = q at hdecomp
  split
  · simp only [decide_eq_true_eq] at *
    rw [Nat.mod_eq_of_lt (by omega : rem < 4294967296)]
    omega
  · simp only [decide_eq_true_eq] at *
    have hwrap : (rem + 18446744073709551616 - 190464) % 18446744073709551616 % 4294967296 = rem - 190464 := by omega
    rw [hwrap]
    omega

private theorem barrettReduce_65_87 {x : Nat} (hx : x < Rust.Q) :
    Rust.barrettReduce Rust.twoGamma2_65_87 x = some (x % Rust.twoGamma2_65_87) := by
  unfold Rust.barrettReduce
  rw [barrettShift_65_87, barrettMult_65_87]
  unfold Rust.mul64 Rust.shr64 Rust.sub64 Rust.trunc32 Rust.wrappingSub64 Rust.ctSelect
    Rust.twoGamma2_65_87 Rust.Q at *
  have hM : 2 * ((8380417 - 1) / 32) = 523776 := by decide
  have hpow38 : (2 : Nat) ^ 38 = 274877906944 := by decide
  have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [hM, hpow38, hpow64]
  have h1 : x * 524800 < 18446744073709551616 := by omega
  have h2 : (38 : Nat) < 64 := by omega
  have h4 : x * 524800 / 274877906944 * 523776 ≤ x := by omega
  have h3 : x * 524800 / 274877906944 * 523776 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt h4 (by omega)
  rw [if_pos h1, opt_bind_some, if_pos h2, opt_bind_some, if_pos h3, opt_bind_some, if_pos h4, opt_bind_some, opt_pure]
  congr 1
  rw [hpow32]
  have hrem : x - x * 524800 / 274877906944 * 523776 < 1047552 := by omega
  have hdecomp : x = x * 524800 / 274877906944 * 523776 + (x - x * 524800 / 274877906944 * 523776) := by omega
  generalize x - x * 524800 / 274877906944 * 523776 = rem at hrem hdecomp ⊢
  generalize x * 524800 / 274877906944 = q at hdecomp
  split
  · simp only [decide_eq_true_eq] at *
    rw [Nat.mod_eq_of_lt (by omega : rem < 4294967296)]
    omega
  · simp only [decide_eq_true_eq] at *
    have hwrap : (rem + 18446744073709551616 - 523776) % 18446744073709551616 % 4294967296 = rem - 523776 := by omega
    rw [hwrap]
    omega

private theorem ctDiv_44 {x : Nat} (hx : x < Rust.Q) :
    Rust.ctDiv Rust.twoGamma2_44 x = some (x / Rust.twoGamma2_44) := by
  unfold Rust.ctDiv
  rw [ctDivMult_44]
  unfold Rust.mul64 Rust.shr64 Rust.trunc32 Rust.ctDivShift Rust.twoGamma2_44 Rust.Q at *
  have hM : 2 * ((8380417 - 1) / 88) = 190464 := by decide
  have hpow48 : (2 : Nat) ^ 48 = 281474976710656 := by decide
  have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [hM, hpow48, hpow64]
  have h1 : x * 1477838210 < 18446744073709551616 := by omega
  have h2 : (48 : Nat) < 64 := by omega
  rw [if_pos h1, opt_bind_some, if_pos h2, opt_bind_some, opt_pure]
  congr 1
  rw [hpow32]
  have hq : x * 1477838210 / 281474976710656 = x / 190464 := by omega
  rw [hq]
  omega

private theorem ctDiv_65_87 {x : Nat} (hx : x < Rust.Q) :
    Rust.ctDiv Rust.twoGamma2_65_87 x = some (x / Rust.twoGamma2_65_87) := by
  unfold Rust.ctDiv
  rw [ctDivMult_65_87]
  unfold Rust.mul64 Rust.shr64 Rust.trunc32 Rust.ctDivShift Rust.twoGamma2_65_87 Rust.Q at *
  have hM : 2 * ((8380417 - 1) / 32) = 523776 := by decide
  have hpow48 : (2 : Nat) ^ 48 = 281474976710656 := by decide
  have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [hM, hpow48, hpow64]
  have h1 : x * 537395713 < 18446744073709551616 := by omega
  have h2 : (48 : Nat) < 64 := by omega
  rw [if_pos h1, opt_bind_some, if_pos h2, opt_bind_some, opt_pure]
  congr 1
  rw [hpow32]
  have hq : x * 537395713 / 281474976710656 = x / 523776 := by omega
  rw [hq]
  omega

private theorem modPlusMinus_pow2d {x : Nat} (hx : x < Rust.Q) :
    Rust.modPlusMinus (2 ^ 13) x = some (Spec.toZq (Spec.modPM x (2 ^ Spec.d))) := by
  unfold Rust.modPlusMinus
  rw [barrettReduce_pow2d hx, opt_bind_some]
  have hlt1 : x % 2 ^ 13 < Rust.Q := by unfold Rust.Q; omega
  have hlt2 : (2 ^ 13 : Nat) < Rust.Q := by unfold Rust.Q; omega
  rw [elemSub_eq hlt1 hlt2, opt_bind_some, opt_pure]
  congr 1
  unfold Rust.ctSelect Spec.toZq Spec.modPM Spec.d Spec.q Rust.Q at *
  dsimp only
  have h1 : (2 : Nat) ^ 13 = 8192 := by decide
  have h2 : (2 : Int) ^ 13 = 8192 := by decide
  rw [h1, h2]
  split <;> split <;> simp_all only [Bool.not_eq_true', decide_eq_false_iff_not] <;> omega

private theorem modPlusMinus_44 {x : Nat} (hx : x < Rust.Q) :
    Rust.modPlusMinus Rust.twoGamma2_44 x =
      some (Spec.toZq (Spec.modPM x (2 * Spec.gamma2_44))) := by
  unfold Rust.modPlusMinus
  rw [barrettReduce_44 hx, opt_bind_some]
  have hlt1 : x % Rust.twoGamma2_44 < Rust.Q := by unfold Rust.twoGamma2_44 Rust.Q; omega
  have hlt2 : Rust.twoGamma2_44 < Rust.Q := by unfold Rust.twoGamma2_44 Rust.Q; omega
  rw [elemSub_eq hlt1 hlt2, opt_bind_some, opt_pure]
  congr 1
  unfold Rust.ctSelect Spec.toZq Spec.modPM Spec.gamma2_44 Spec.q Rust.twoGamma2_44 Rust.Q at *
  dsimp only
  have h1 : 2 * ((8380417 - 1) / 88) = 190464 := by decide
  have h2 : (2 : Int) * ((8380417 - 1) / 88) = 190464 := by decide
  rw [h1, h2]
  split <;> split <;> simp_all only [Bool.not_eq_true', decide_eq_false_iff_not] <;> omega

private theorem modPlusMinus_65_87 {x : Nat} (hx : x < Rust.Q) :
    Rust.modPlusMinus Rust.twoGamma2_65_87 x =
      some (Spec.toZq (Spec.modPM x (2 * Spec.gamma2_65_87))) := by
  unfold Rust.modPlusMinus
  rw [barrettReduce_65_87 hx, opt_bind_some]
  have hlt1 : x % Rust.twoGamma2_65_87 < Rust.Q := by unfold Rust.twoGamma2_65_87 Rust.Q; omega
  have hlt2 : Rust.twoGamma2_65_87 < Rust.Q := by unfold Rust.twoGamma2_65_87 Rust.Q; omega
  rw [elemSub_eq hlt1 hlt2, opt_bind_some, opt_pure]
  congr 1
  unfold Rust.ctSelect Spec.toZq Spec.modPM Spec.gamma2_65_87 Spec.q Rust.twoGamma2_65_87 Rust.Q at *
  dsimp only
  have h1 : 2 * ((8380417 - 1) / 32) = 523776 := by decide
  have h2 : (2 : Int) * ((8380417 - 1) / 32) = 523776 := by decide
  rw [h1, h2]
  split <;> split <;> simp_all only [Bool.not_eq_true', decide_eq_false_iff_not] <;> omega

private theorem toZq_lt_Q (z : Int) : Spec.toZq z < Rust.Q := by
  unfold Spec.toZq Spec.q Rust.Q
  omega

/-! ## Group 1: `power2round` (FIPS 204 Algorithm 35) -/

/-- Rust `power2round` never overflows/panics for `r < Q` and matches FIPS 204 Algorithm 35. -/
theorem power2round_eq_spec (r : Nat) (hr : r < Rust.Q) :
    Rust.power2round r =
      some ((Spec.power2round r).1.toNat, Spec.toZq (Spec.power2round r).2) := by
  unfold Rust.power2round
  rw [modPlusMinus_pow2d hr, opt_bind_some, elemSub_eq hr (toZq_lt_Q _), opt_bind_some]
  unfold Rust.shr32
  rw [if_pos (by decide : (13 : Nat) < 32), opt_bind_some, opt_pure]
  congr 1
  unfold Spec.power2round Spec.toZq Spec.modPM Spec.d Spec.q Rust.Q at *
  have hmod : ((r : Int) % 8380417) = r := by omega
  have h1 : (2 : Nat) ^ 13 = 8192 := by decide
  have h2 : (2 : Int) ^ 13 = 8192 := by decide
  rw [hmod, h1, h2]
  dsimp only
  apply Prod.ext
  · have hmod_pos : ((r : Int) % 8192 % 8380417).toNat = r % 8192 := by omega
    have hmod_neg : (((r : Int) % 8192 - 8192) % 8380417).toNat = r % 8192 + 8380417 - 8192 := by omega
    split
    · rw [hmod_pos]; omega
    · rw [hmod_neg]; omega
  · rfl

/-- Exact FIPS 204 Algorithm 35 range bounds (`0 ≤ r1 ≤ 1023 ≤ 1024`, `-4096 < r0 ≤ 4096`)
and exact reconstruction `r1 * 2^13 + r0 ≡ r (mod q)`. -/
theorem power2round_spec_bounds_and_reconstruct (r : Int) :
    let (r1, r0) := Spec.power2round r
    0 ≤ r1 ∧ r1 ≤ 1023 ∧ -4096 < r0 ∧ r0 ≤ 4096 ∧
      r1 * 2 ^ Spec.d + r0 = r % Spec.q ∧
      (r1 * 2 ^ Spec.d + r0) % Spec.q = r % Spec.q := by
  unfold Spec.power2round Spec.modPM Spec.d Spec.q
  dsimp only
  split <;> omega

/-- Rust-level `power2round` no-overflow, range bounds (`0 ≤ r1 ≤ 1024`, `r0 ∈ [0,4096] ∪ (Q-4096,Q)`),
and exact modular reconstruction `(r1 * 2^13 + r0) % Q = r` for all `r < Q`. -/
theorem rust_power2round_correct (r : Nat) (hr : r < Rust.Q) :
    ∃ r1 r0, Rust.power2round r = some (r1, r0) ∧
      r1 ≤ 1024 ∧
      (r0 ≤ 4096 ∨ (Rust.Q - 4096 < r0 ∧ r0 < Rust.Q)) ∧
      (r1 * 2 ^ 13 + r0) % Rust.Q = r := by
  rw [power2round_eq_spec r hr]
  refine ⟨_, _, rfl, ?_⟩
  have hspec := power2round_spec_bounds_and_reconstruct (r : Int)
  unfold Spec.toZq Spec.d Spec.q Rust.Q at *
  omega

/-! ## Group 2: `decompose`, `high_bits`, `low_bits` (FIPS 204 Algorithms 36–38) -/

/-- Rust `decompose` (ML-DSA-44, `γ₂ = 95232`) never overflows/panics and matches FIPS 204 Alg 36
for all `r < Q`, including the `r - r0 = q - 1` wrap-around case. -/
theorem decompose_44_eq_spec (r : Nat) (hr : r < Rust.Q) :
    Rust.decompose Rust.twoGamma2_44 r =
      some ((Spec.decompose Spec.gamma2_44 r).1.toNat,
            Spec.toZq (Spec.decompose Spec.gamma2_44 r).2) := by
  unfold Rust.decompose
  rw [modPlusMinus_44 hr, opt_bind_some, elemSub_eq hr (toZq_lt_Q _), opt_bind_some,
      elemSub_eq (toZq_lt_Q _) (by unfold Rust.Q; omega), opt_bind_some]
  have hdiff_lt : (r + Rust.Q - Spec.toZq (Spec.modPM (↑r) (2 * Spec.gamma2_44))) % Rust.Q < Rust.Q :=
    Nat.mod_lt _ (by unfold Rust.Q; omega)
  rw [ctDiv_44 hdiff_lt, opt_bind_some, opt_pure]
  congr 1
  unfold Spec.decompose Rust.ctSelect Spec.toZq Spec.modPM Spec.gamma2_44 Spec.q
    Rust.twoGamma2_44 Rust.Q at *
  have hmod : ((r : Int) % 8380417) = r := by omega
  have h1 : 2 * ((8380417 - 1) / 88) = 190464 := by decide
  have h2 : (2 : Int) * ((8380417 - 1) / 88) = 190464 := by decide
  rw [hmod, h1, h2]
  dsimp only
  by_cases hle : (r : Int) % 190464 ≤ 95232
  · have hr0_nat : ((r : Int) % 190464 % 8380417).toNat = r % 190464 := by omega
    simp only [show (190464 : Int) / 2 = 95232 by decide, hle, ↓reduceIte, hr0_nat]
    apply Prod.ext <;> (dsimp only; split <;> split <;> simp_all only [decide_eq_true_eq] <;> omega)
  · have hr0_nat : (((r : Int) % 190464 - 190464) % 8380417).toNat = r % 190464 + 8380417 - 190464 := by omega
    simp only [show (190464 : Int) / 2 = 95232 by decide, hle, ↓reduceIte, hr0_nat]
    apply Prod.ext <;> (dsimp only; split <;> split <;> simp_all only [decide_eq_true_eq] <;> omega)

/-- Rust `decompose` (ML-DSA-65/87, `γ₂ = 261888`) never overflows/panics and matches FIPS 204 Alg 36
for all `r < Q`, including the `r - r0 = q - 1` wrap-around case. -/
theorem decompose_65_87_eq_spec (r : Nat) (hr : r < Rust.Q) :
    Rust.decompose Rust.twoGamma2_65_87 r =
      some ((Spec.decompose Spec.gamma2_65_87 r).1.toNat,
            Spec.toZq (Spec.decompose Spec.gamma2_65_87 r).2) := by
  unfold Rust.decompose
  rw [modPlusMinus_65_87 hr, opt_bind_some, elemSub_eq hr (toZq_lt_Q _), opt_bind_some,
      elemSub_eq (toZq_lt_Q _) (by unfold Rust.Q; omega), opt_bind_some]
  have hdiff_lt : (r + Rust.Q - Spec.toZq (Spec.modPM (↑r) (2 * Spec.gamma2_65_87))) % Rust.Q < Rust.Q :=
    Nat.mod_lt _ (by unfold Rust.Q; omega)
  rw [ctDiv_65_87 hdiff_lt, opt_bind_some, opt_pure]
  congr 1
  unfold Spec.decompose Rust.ctSelect Spec.toZq Spec.modPM Spec.gamma2_65_87 Spec.q
    Rust.twoGamma2_65_87 Rust.Q at *
  have hmod : ((r : Int) % 8380417) = r := by omega
  have h1 : 2 * ((8380417 - 1) / 32) = 523776 := by decide
  have h2 : (2 : Int) * ((8380417 - 1) / 32) = 523776 := by decide
  rw [hmod, h1, h2]
  dsimp only
  by_cases hle : (r : Int) % 523776 ≤ 261888
  · have hr0_nat : ((r : Int) % 523776 % 8380417).toNat = r % 523776 := by omega
    simp only [show (523776 : Int) / 2 = 261888 by decide, hle, ↓reduceIte, hr0_nat]
    apply Prod.ext <;> (dsimp only; split <;> split <;> simp_all only [decide_eq_true_eq] <;> omega)
  · have hr0_nat : (((r : Int) % 523776 - 523776) % 8380417).toNat = r % 523776 + 8380417 - 523776 := by omega
    simp only [show (523776 : Int) / 2 = 261888 by decide, hle, ↓reduceIte, hr0_nat]
    apply Prod.ext <;> (dsimp only; split <;> split <;> simp_all only [decide_eq_true_eq] <;> omega)

/-- Rust `high_bits` equivalence to FIPS 204 Algorithm 37 (ML-DSA-44). -/
theorem highBits_44_eq_spec (r : Nat) (hr : r < Rust.Q) :
    Rust.highBits Rust.twoGamma2_44 r = some (Spec.highBits Spec.gamma2_44 r).toNat := by
  unfold Rust.highBits Spec.highBits
  rw [decompose_44_eq_spec r hr]
  rfl

/-- Rust `low_bits` equivalence to FIPS 204 Algorithm 38 (ML-DSA-44). -/
theorem lowBits_44_eq_spec (r : Nat) (hr : r < Rust.Q) :
    Rust.lowBits Rust.twoGamma2_44 r = some (Spec.toZq (Spec.lowBits Spec.gamma2_44 r)) := by
  unfold Rust.lowBits Spec.lowBits
  rw [decompose_44_eq_spec r hr]
  rfl

/-- Rust `high_bits` equivalence to FIPS 204 Algorithm 37 (ML-DSA-65/87). -/
theorem highBits_65_87_eq_spec (r : Nat) (hr : r < Rust.Q) :
    Rust.highBits Rust.twoGamma2_65_87 r = some (Spec.highBits Spec.gamma2_65_87 r).toNat := by
  unfold Rust.highBits Spec.highBits
  rw [decompose_65_87_eq_spec r hr]
  rfl

/-- Rust `low_bits` equivalence to FIPS 204 Algorithm 38 (ML-DSA-65/87). -/
theorem lowBits_65_87_eq_spec (r : Nat) (hr : r < Rust.Q) :
    Rust.lowBits Rust.twoGamma2_65_87 r = some (Spec.toZq (Spec.lowBits Spec.gamma2_65_87 r)) := by
  unfold Rust.lowBits Spec.lowBits
  rw [decompose_65_87_eq_spec r hr]
  rfl

/-- Exact range bounds and reconstruction for FIPS 204 Algorithm 36 (`γ₂ = 95232`, ML-DSA-44). -/
theorem decompose_44_bounds_and_reconstruct (r : Int) :
    let (r1, r0) := Spec.decompose Spec.gamma2_44 r
    0 ≤ r1 ∧ r1 < 44 ∧ -Spec.gamma2_44 ≤ r0 ∧ r0 ≤ Spec.gamma2_44 ∧
      (r1 * (2 * Spec.gamma2_44) + r0) % Spec.q = r % Spec.q := by
  unfold Spec.decompose Spec.modPM Spec.gamma2_44 Spec.q
  dsimp only
  split <;> split <;> omega

/-- Exact range bounds and reconstruction for FIPS 204 Algorithm 36 (`γ₂ = 261888`, ML-DSA-65/87). -/
theorem decompose_65_87_bounds_and_reconstruct (r : Int) :
    let (r1, r0) := Spec.decompose Spec.gamma2_65_87 r
    0 ≤ r1 ∧ r1 < 16 ∧ -Spec.gamma2_65_87 ≤ r0 ∧ r0 ≤ Spec.gamma2_65_87 ∧
      (r1 * (2 * Spec.gamma2_65_87) + r0) % Spec.q = r % Spec.q := by
  unfold Spec.decompose Spec.modPM Spec.gamma2_65_87 Spec.q
  dsimp only
  split <;> split <;> omega

/-- Explicit edge-case characterization (`r - r0 = q - 1` wrap case) for ML-DSA-44. -/
theorem decompose_44_edge_case (r : Nat) (hr1 : Rust.Q - 95232 ≤ r) (hr2 : r < Rust.Q) :
    Rust.decompose Rust.twoGamma2_44 r = some (0, r) := by
  rw [decompose_44_eq_spec r hr2]
  unfold Spec.decompose Spec.modPM Spec.toZq Spec.gamma2_44 Spec.q Rust.Q at *
  congr 1
  have hmod : ((r : Int) % 8380417) = r := by omega
  rw [hmod]
  ext <;> (dsimp only; split <;> split <;> omega)

/-- Explicit edge-case characterization (`r - r0 = q - 1` wrap case) for ML-DSA-65/87. -/
theorem decompose_65_87_edge_case (r : Nat) (hr1 : Rust.Q - 261888 ≤ r) (hr2 : r < Rust.Q) :
    Rust.decompose Rust.twoGamma2_65_87 r = some (0, r) := by
  rw [decompose_65_87_eq_spec r hr2]
  unfold Spec.decompose Spec.modPM Spec.toZq Spec.gamma2_65_87 Spec.q Rust.Q at *
  congr 1
  have hmod : ((r : Int) % 8380417) = r := by omega
  rw [hmod]
  ext <;> (dsimp only; split <;> split <;> omega)

/-- Rust-level `decompose` range bounds and reconstruction for ML-DSA-44. -/
theorem rust_decompose_44_correct (r : Nat) (hr : r < Rust.Q) :
    ∃ r1 r0, Rust.decompose Rust.twoGamma2_44 r = some (r1, r0) ∧
      r1 < 44 ∧
      (r0 ≤ 95232 ∨ (Rust.Q - 95232 ≤ r0 ∧ r0 < Rust.Q)) ∧
      (r1 * Rust.twoGamma2_44 + r0) % Rust.Q = r := by
  rw [decompose_44_eq_spec r hr]
  refine ⟨_, _, rfl, ?_⟩
  have hspec := decompose_44_bounds_and_reconstruct (r : Int)
  unfold Spec.toZq Spec.gamma2_44 Spec.q Rust.twoGamma2_44 Rust.Q at *
  omega

/-- Rust-level `decompose` range bounds and reconstruction for ML-DSA-65/87. -/
theorem rust_decompose_65_87_correct (r : Nat) (hr : r < Rust.Q) :
    ∃ r1 r0, Rust.decompose Rust.twoGamma2_65_87 r = some (r1, r0) ∧
      r1 < 16 ∧
      (r0 ≤ 261888 ∨ (Rust.Q - 261888 ≤ r0 ∧ r0 < Rust.Q)) ∧
      (r1 * Rust.twoGamma2_65_87 + r0) % Rust.Q = r := by
  rw [decompose_65_87_eq_spec r hr]
  refine ⟨_, _, rfl, ?_⟩
  have hspec := decompose_65_87_bounds_and_reconstruct (r : Int)
  unfold Spec.toZq Spec.gamma2_65_87 Spec.q Rust.twoGamma2_65_87 Rust.Q at *
  omega

/-! ## Group 3: `make_hint`, `use_hint` (FIPS 204 Algorithms 39 & 40) -/

private theorem highBits_mod_q (γ2 r : Int) :
    Spec.highBits γ2 (r % Spec.q) = Spec.highBits γ2 r := by
  unfold Spec.highBits Spec.decompose
  simp only [Int.emod_emod]

/-- Rust `make_hint` equivalence to FIPS 204 Algorithm 39 (ML-DSA-44). -/
theorem makeHint_44_eq_spec (z r : Nat) (hz : z < Rust.Q) (hr : r < Rust.Q) :
    Rust.makeHint Rust.twoGamma2_44 z r = some (Spec.makeHint Spec.gamma2_44 z r) := by
  unfold Rust.makeHint
  rw [highBits_44_eq_spec r hr]
  rw [opt_bind_some]
  rw [elemAdd_eq hr hz]
  rw [opt_bind_some]
  have hs_lt : (r + z) % Rust.Q < Rust.Q := Nat.mod_lt _ (by unfold Rust.Q; omega)
  rw [highBits_44_eq_spec _ hs_lt]
  rw [opt_bind_some]
  congr 1
  have hcast : (((r + z) % Rust.Q : Nat) : Int) = ((r : Int) + (z : Int)) % Spec.q := by
    unfold Rust.Q Spec.q; omega
  rw [hcast, highBits_mod_q]
  have hb1 := decompose_44_bounds_and_reconstruct (r : Int)
  have hb2 := decompose_44_bounds_and_reconstruct ((r : Int) + (z : Int))
  unfold Spec.makeHint Spec.highBits at *
  cases h : decide ((Spec.decompose Spec.gamma2_44 (↑r)).1 ≠ (Spec.decompose Spec.gamma2_44 (↑r + ↑z)).1) <;>
    simp_all <;> omega

/-- Rust `make_hint` equivalence to FIPS 204 Algorithm 39 (ML-DSA-65/87). -/
theorem makeHint_65_87_eq_spec (z r : Nat) (hz : z < Rust.Q) (hr : r < Rust.Q) :
    Rust.makeHint Rust.twoGamma2_65_87 z r = some (Spec.makeHint Spec.gamma2_65_87 z r) := by
  unfold Rust.makeHint
  rw [highBits_65_87_eq_spec r hr]
  rw [opt_bind_some]
  rw [elemAdd_eq hr hz]
  rw [opt_bind_some]
  have hs_lt : (r + z) % Rust.Q < Rust.Q := Nat.mod_lt _ (by unfold Rust.Q; omega)
  rw [highBits_65_87_eq_spec _ hs_lt]
  rw [opt_bind_some]
  congr 1
  have hcast : (((r + z) % Rust.Q : Nat) : Int) = ((r : Int) + (z : Int)) % Spec.q := by
    unfold Rust.Q Spec.q; omega
  rw [hcast, highBits_mod_q]
  have hb1 := decompose_65_87_bounds_and_reconstruct (r : Int)
  have hb2 := decompose_65_87_bounds_and_reconstruct ((r : Int) + (z : Int))
  unfold Spec.makeHint Spec.highBits at *
  cases h : decide ((Spec.decompose Spec.gamma2_65_87 (↑r)).1 ≠ (Spec.decompose Spec.gamma2_65_87 (↑r + ↑z)).1) <;>
    simp_all <;> omega

/-- Rust `use_hint` equivalence to FIPS 204 Algorithm 40 (ML-DSA-44). -/
theorem useHint_44_eq_spec (h : Bool) (r : Nat) (hr : r < Rust.Q) :
    Rust.useHint Rust.twoGamma2_44 h r = some (Spec.useHint Spec.gamma2_44 h r).toNat := by
  unfold Rust.useHint
  have hb := decompose_44_bounds_and_reconstruct (r : Int)
  rw [decompose_44_eq_spec r hr]
  unfold Rust.sub32 Rust.div32 Rust.add32 Rust.rem32 Rust.ctSelect
    Spec.useHint Spec.toZq Spec.gamma2_44 Spec.q Rust.twoGamma2_44 Rust.Q at *
  have hr1_lt : (Spec.decompose ((8380417 - 1) / 88) (↑r)).1.toNat < 44 := by omega
  have hadd1 : (Spec.decompose ((8380417 - 1) / 88) (↑r)).1.toNat + 1 < 2 ^ 32 := by omega
  have hadd2 : (Spec.decompose ((8380417 - 1) / 88) (↑r)).1.toNat + 44 < 2 ^ 32 := by omega
  have hsub2 : 1 ≤ (Spec.decompose ((8380417 - 1) / 88) (↑r)).1.toNat + 44 := by omega
  rw [if_pos (by decide : (1 : Nat) ≤ 8380417), opt_bind_some,
      if_neg (by decide : ¬(2 * ((8380417 - 1) / 88) = 0)), opt_bind_some,
      opt_bind_some,
      if_neg (by decide : ¬((2 : Nat) = 0)), opt_bind_some,
      if_pos hadd1, opt_bind_some]
  have hm : (8380417 - 1) / (2 * ((8380417 - 1) / 88)) = 44 := by decide
  rw [hm, if_neg (by decide : ¬((44 : Nat) = 0)), opt_bind_some,
      if_pos hadd2, opt_bind_some, if_pos hsub2, opt_bind_some,
      if_neg (by decide : ¬((44 : Nat) = 0)), opt_bind_some, opt_pure]
  congr 1
  dsimp only at hb
  generalize (Spec.decompose ((8380417 - 1) / 88) (↑r)).1 = r1 at hb ⊢
  generalize (Spec.decompose ((8380417 - 1) / 88) (↑r)).2 = r0 at hb ⊢
  have hr1_eq : (r1.toNat : Int) = r1 := by omega
  have h44 : (8380417 - 1 : Int) / (2 * ((8380417 - 1) / 88)) = 44 := by decide
  have h95232 : 2 * ((8380417 - 1) / 88) / 2 = 95232 := by decide
  rw [h44, h95232]
  cases h
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  · simp only [true_and, ↓reduceIte]
    by_cases hr0 : r0 > 0
    · have hpos : ((!(decide ((r0 % 8380417).toNat = 0))) && !(decide ((r0 % 8380417).toNat > 95232))) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega
      rw [if_pos hpos, if_pos hr0]; omega
    · have hneg : ¬((!(decide ((r0 % 8380417).toNat = 0))) && !(decide ((r0 % 8380417).toNat > 95232))) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega
      have hle : r0 ≤ 0 := by omega
      rw [if_neg hneg, if_neg hr0, if_pos hle]; omega

/-- Rust `use_hint` equivalence to FIPS 204 Algorithm 40 (ML-DSA-65/87). -/
theorem useHint_65_87_eq_spec (h : Bool) (r : Nat) (hr : r < Rust.Q) :
    Rust.useHint Rust.twoGamma2_65_87 h r = some (Spec.useHint Spec.gamma2_65_87 h r).toNat := by
  unfold Rust.useHint
  have hb := decompose_65_87_bounds_and_reconstruct (r : Int)
  rw [decompose_65_87_eq_spec r hr]
  unfold Rust.sub32 Rust.div32 Rust.add32 Rust.rem32 Rust.ctSelect
    Spec.useHint Spec.toZq Spec.gamma2_65_87 Spec.q Rust.twoGamma2_65_87 Rust.Q at *
  have hr1_lt : (Spec.decompose ((8380417 - 1) / 32) (↑r)).1.toNat < 16 := by omega
  have hadd1 : (Spec.decompose ((8380417 - 1) / 32) (↑r)).1.toNat + 1 < 2 ^ 32 := by omega
  have hadd2 : (Spec.decompose ((8380417 - 1) / 32) (↑r)).1.toNat + 16 < 2 ^ 32 := by omega
  have hsub2 : 1 ≤ (Spec.decompose ((8380417 - 1) / 32) (↑r)).1.toNat + 16 := by omega
  rw [if_pos (by decide : (1 : Nat) ≤ 8380417), opt_bind_some,
      if_neg (by decide : ¬(2 * ((8380417 - 1) / 32) = 0)), opt_bind_some,
      opt_bind_some,
      if_neg (by decide : ¬((2 : Nat) = 0)), opt_bind_some,
      if_pos hadd1, opt_bind_some]
  have hm : (8380417 - 1) / (2 * ((8380417 - 1) / 32)) = 16 := by decide
  rw [hm, if_neg (by decide : ¬((16 : Nat) = 0)), opt_bind_some,
      if_pos hadd2, opt_bind_some, if_pos hsub2, opt_bind_some,
      if_neg (by decide : ¬((16 : Nat) = 0)), opt_bind_some, opt_pure]
  congr 1
  dsimp only at hb
  generalize (Spec.decompose ((8380417 - 1) / 32) (↑r)).1 = r1 at hb ⊢
  generalize (Spec.decompose ((8380417 - 1) / 32) (↑r)).2 = r0 at hb ⊢
  have hr1_eq : (r1.toNat : Int) = r1 := by omega
  have h16 : (8380417 - 1 : Int) / (2 * ((8380417 - 1) / 32)) = 16 := by decide
  have h261888 : 2 * ((8380417 - 1) / 32) / 2 = 261888 := by decide
  rw [h16, h261888]
  cases h
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  · simp only [true_and, ↓reduceIte]
    by_cases hr0 : r0 > 0
    · have hpos : ((!(decide ((r0 % 8380417).toNat = 0))) && !(decide ((r0 % 8380417).toNat > 261888))) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega
      rw [if_pos hpos, if_pos hr0]; omega
    · have hneg : ¬((!(decide ((r0 % 8380417).toNat = 0))) && !(decide ((r0 % 8380417).toNat > 261888))) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega
      have hle : r0 ≤ 0 := by omega
      rw [if_neg hneg, if_neg hr0, if_pos hle]; omega

/-- Helper: `(r + z) % q` relates linearly to `r % q + z` when `|z| < q`. -/
private theorem mod_add_cases (r z : Int) (hz1 : -Spec.q < z) (hz2 : z < Spec.q) :
    (r + z) % Spec.q = r % Spec.q + z ∨
    (r + z) % Spec.q = r % Spec.q + z - Spec.q ∨
    (r + z) % Spec.q = r % Spec.q + z + Spec.q := by
  have hq : (0 : Int) < Spec.q := by unfold Spec.q; omega
  have h1 := Int.emod_nonneg r (by omega : Spec.q ≠ 0)
  have h2 := Int.emod_lt_of_pos r hq
  have heq : (r + z) % Spec.q = (r % Spec.q + z) % Spec.q := by
    rw [Int.emod_add_emod]
  rw [heq]
  by_cases hlo : r % Spec.q + z < 0
  · right; right
    have : (r % Spec.q + z) % Spec.q = (r % Spec.q + z + Spec.q) % Spec.q := by
      rw [Int.add_emod_right]
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  · by_cases hhi : r % Spec.q + z < Spec.q
    · left; exact Int.emod_eq_of_lt (by omega) hhi
    · right; left
      have : (r % Spec.q + z) % Spec.q = (r % Spec.q + z - Spec.q) % Spec.q := by
        rw [Int.sub_emod_right]
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Hint-reconstruction identity (FIPS 204): `UseHint(MakeHint(z, r), r) = HighBits(r + z)`
for all `|z| ≤ γ₂` (ML-DSA-44, `γ₂ = 95232`). -/
theorem useHint_makeHint_44_spec (z r : Int)
    (hz1 : -Spec.gamma2_44 ≤ z) (hz2 : z ≤ Spec.gamma2_44) :
    Spec.useHint Spec.gamma2_44 (Spec.makeHint Spec.gamma2_44 z r) r =
      Spec.highBits Spec.gamma2_44 (r + z) := by
  have hγ : Spec.gamma2_44 = 95232 := by unfold Spec.gamma2_44 Spec.q; decide
  have hrel := mod_add_cases r z (by unfold Spec.q at *; omega) (by unfold Spec.q at *; omega)
  unfold Spec.useHint Spec.makeHint Spec.highBits Spec.decompose Spec.modPM
  rw [hγ]
  unfold Spec.q at *
  generalize hrp_eq : r % 8380417 = rp
  generalize hrzp_eq : (r + z) % 8380417 = rzp
  have hrp0 : 0 ≤ rp := hrp_eq ▸ Int.emod_nonneg r (by decide)
  have hrp1 : rp < 8380417 := hrp_eq ▸ Int.emod_lt_of_pos r (by decide)
  have hrz0 : 0 ≤ rzp := hrzp_eq ▸ Int.emod_nonneg (r + z) (by decide)
  have hrz1 : rzp < 8380417 := hrzp_eq ▸ Int.emod_lt_of_pos (r + z) (by decide)
  rw [hrp_eq, hrzp_eq] at hrel
  simp only [show (2 : Int) * 95232 = 190464 by decide,
    show (190464 : Int) / 2 = 95232 by decide,
    show (8380417 - 1 : Int) / 190464 = 44 by decide]
  by_cases c1 : rp % 190464 ≤ 95232 <;> by_cases c2 : rzp % 190464 ≤ 95232 <;>
    simp only [c1, c2, ↓reduceIte] <;>
    split <;> split <;> simp only [decide_eq_true_eq] <;>
    (split
     · rcases hrel with hrel | hrel | hrel <;> omega
     · split <;> (rcases hrel with hrel | hrel | hrel <;> omega))

/-- Hint-reconstruction identity (FIPS 204): `UseHint(MakeHint(z, r), r) = HighBits(r + z)`
for all `|z| ≤ γ₂` (ML-DSA-65/87, `γ₂ = 261888`). -/
theorem useHint_makeHint_65_87_spec (z r : Int)
    (hz1 : -Spec.gamma2_65_87 ≤ z) (hz2 : z ≤ Spec.gamma2_65_87) :
    Spec.useHint Spec.gamma2_65_87 (Spec.makeHint Spec.gamma2_65_87 z r) r =
      Spec.highBits Spec.gamma2_65_87 (r + z) := by
  have hγ : Spec.gamma2_65_87 = 261888 := by unfold Spec.gamma2_65_87 Spec.q; decide
  have hrel := mod_add_cases r z (by unfold Spec.q at *; omega) (by unfold Spec.q at *; omega)
  unfold Spec.useHint Spec.makeHint Spec.highBits Spec.decompose Spec.modPM
  rw [hγ]
  unfold Spec.q at *
  generalize hrp_eq : r % 8380417 = rp
  generalize hrzp_eq : (r + z) % 8380417 = rzp
  have hrp0 : 0 ≤ rp := hrp_eq ▸ Int.emod_nonneg r (by decide)
  have hrp1 : rp < 8380417 := hrp_eq ▸ Int.emod_lt_of_pos r (by decide)
  have hrz0 : 0 ≤ rzp := hrzp_eq ▸ Int.emod_nonneg (r + z) (by decide)
  have hrz1 : rzp < 8380417 := hrzp_eq ▸ Int.emod_lt_of_pos (r + z) (by decide)
  rw [hrp_eq, hrzp_eq] at hrel
  simp only [show (2 : Int) * 261888 = 523776 by decide,
    show (523776 : Int) / 2 = 261888 by decide,
    show (8380417 - 1 : Int) / 523776 = 16 by decide]
  by_cases c1 : rp % 523776 ≤ 261888 <;> by_cases c2 : rzp % 523776 ≤ 261888 <;>
    simp only [c1, c2, ↓reduceIte] <;>
    split <;> split <;> simp only [decide_eq_true_eq] <;>
    (split
     · rcases hrel with hrel | hrel | hrel <;> omega
     · split <;> (rcases hrel with hrel | hrel | hrel <;> omega))

/-- Rust-level hint-reconstruction identity for ML-DSA-44:
`use_hint(make_hint(z, r), r) == high_bits(r + z)` for all `z, r < Q` with `‖z‖∞ ≤ γ₂`. -/
theorem rust_useHint_makeHint_44 (z r : Nat) (hz : z < Rust.Q) (hr : r < Rust.Q)
    (hnorm : Spec.normLe z Spec.gamma2_44.toNat) :
    (do let h ← Rust.makeHint Rust.twoGamma2_44 z r
        Rust.useHint Rust.twoGamma2_44 h r) =
    (do let s ← Rust.elemAdd r z
        Rust.highBits Rust.twoGamma2_44 s) := by
  rw [makeHint_44_eq_spec z r hz hr, elemAdd_eq hr hz, opt_bind_some, opt_bind_some]
  have hs_lt : (r + z) % Rust.Q < Rust.Q := Nat.mod_lt _ (by unfold Rust.Q; omega)
  rw [useHint_44_eq_spec _ r hr, highBits_44_eq_spec _ hs_lt]
  congr 1
  have hcast : (((r + z) % Rust.Q : Nat) : Int) = ((r : Int) + (z : Int)) % Spec.q := by
    unfold Rust.Q Spec.q; omega
  rw [hcast, highBits_mod_q]
  unfold Spec.normLe Spec.gamma2_44 Spec.q at hnorm
  rcases hnorm with hle | hge
  · rw [useHint_makeHint_44_spec (z : Int) (r : Int)
      (by unfold Spec.gamma2_44 Spec.q; omega) (by unfold Spec.gamma2_44 Spec.q; omega)]
  · have hz_eq : ((r : Int) + (z : Int)) % Spec.q = ((r : Int) + ((z : Int) - Spec.q)) % Spec.q := by
      unfold Spec.q; omega
    have hmh : Spec.makeHint Spec.gamma2_44 (z : Int) (r : Int) =
        Spec.makeHint Spec.gamma2_44 ((z : Int) - Spec.q) (r : Int) := by
      unfold Spec.makeHint
      rw [← highBits_mod_q Spec.gamma2_44 ((r : Int) + (z : Int)), hz_eq, highBits_mod_q]
    rw [hmh, useHint_makeHint_44_spec ((z : Int) - Spec.q) (r : Int)
      (by unfold Spec.gamma2_44 Spec.q Rust.Q at *; omega) (by unfold Spec.gamma2_44 Spec.q Rust.Q at *; omega)]
    rw [← highBits_mod_q Spec.gamma2_44 ((r : Int) + ((z : Int) - Spec.q)), ← hz_eq, highBits_mod_q]

/-- Rust-level hint-reconstruction identity for ML-DSA-65/87:
`use_hint(make_hint(z, r), r) == high_bits(r + z)` for all `z, r < Q` with `‖z‖∞ ≤ γ₂`. -/
theorem rust_useHint_makeHint_65_87 (z r : Nat) (hz : z < Rust.Q) (hr : r < Rust.Q)
    (hnorm : Spec.normLe z Spec.gamma2_65_87.toNat) :
    (do let h ← Rust.makeHint Rust.twoGamma2_65_87 z r
        Rust.useHint Rust.twoGamma2_65_87 h r) =
    (do let s ← Rust.elemAdd r z
        Rust.highBits Rust.twoGamma2_65_87 s) := by
  rw [makeHint_65_87_eq_spec z r hz hr, elemAdd_eq hr hz, opt_bind_some, opt_bind_some]
  have hs_lt : (r + z) % Rust.Q < Rust.Q := Nat.mod_lt _ (by unfold Rust.Q; omega)
  rw [useHint_65_87_eq_spec _ r hr, highBits_65_87_eq_spec _ hs_lt]
  congr 1
  have hcast : (((r + z) % Rust.Q : Nat) : Int) = ((r : Int) + (z : Int)) % Spec.q := by
    unfold Rust.Q Spec.q; omega
  rw [hcast, highBits_mod_q]
  unfold Spec.normLe Spec.gamma2_65_87 Spec.q at hnorm
  rcases hnorm with hle | hge
  · rw [useHint_makeHint_65_87_spec (z : Int) (r : Int)
      (by unfold Spec.gamma2_65_87 Spec.q; omega) (by unfold Spec.gamma2_65_87 Spec.q; omega)]
  · have hz_eq : ((r : Int) + (z : Int)) % Spec.q = ((r : Int) + ((z : Int) - Spec.q)) % Spec.q := by
      unfold Spec.q; omega
    have hmh : Spec.makeHint Spec.gamma2_65_87 (z : Int) (r : Int) =
        Spec.makeHint Spec.gamma2_65_87 ((z : Int) - Spec.q) (r : Int) := by
      unfold Spec.makeHint
      rw [← highBits_mod_q Spec.gamma2_65_87 ((r : Int) + (z : Int)), hz_eq, highBits_mod_q]
    rw [hmh, useHint_makeHint_65_87_spec ((z : Int) - Spec.q) (r : Int)
      (by unfold Spec.gamma2_65_87 Spec.q Rust.Q at *; omega) (by unfold Spec.gamma2_65_87 Spec.q Rust.Q at *; omega)]
    rw [← highBits_mod_q Spec.gamma2_65_87 ((r : Int) + ((z : Int) - Spec.q)), ← hz_eq, highBits_mod_q]

/-! ## Group 4: `Hint::bit_pack` & `Hint::bit_unpack` (FIPS 204 Algorithms 20 & 21) -/

private theorem listMax_foldl_ge (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init x) (ih (max init x))

private theorem listMax_foldl_mem {l : List Nat} {init x : Nat} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.foldl_cons]
    cases hx with
    | head => exact Nat.le_trans (Nat.le_max_right init x) (listMax_foldl_ge xs (max init x))
    | tail _ hmem => exact ih hmem

private theorem listMax_foldl_le {l : List Nat} {init b : Nat}
    (hinit : init ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max init ≤ b := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, hl a (List.mem_cons_self ..)⟩
    · intro x hx; exact hl x (List.mem_cons_of_mem a hx)

private theorem listMax_mem_le {l : List Nat} {x : Nat} (hx : x ∈ l) :
    x ≤ Rust.listMax l :=
  listMax_foldl_mem hx

private theorem listMax_le {l : List Nat} {b : Nat} (hl : ∀ x ∈ l, x ≤ b) :
    Rust.listMax l ≤ b :=
  listMax_foldl_le (Nat.zero_le b) hl

private theorem cut_mono (h : Spec.HintVec) {a b : Nat} (hab : a ≤ b) :
    Spec.cut h a ≤ Spec.cut h b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have hstep : Spec.cut h b ≤ Spec.cut h (b + 1) := by
        change Spec.cut h b ≤ Spec.cut h b + (Spec.rowIdx h b).length
        omega
      exact Nat.le_trans (ih hlt) hstep
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

private theorem flatMap_rowIdx_length (h : Spec.HintVec) (n : Nat) :
    ((List.range n).flatMap (Spec.rowIdx h)).length = Spec.cut h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
    rfl

private theorem getD_append_left {l1 l2 : List Nat} {p d : Nat} (hp : p < l1.length) :
    (l1 ++ l2).getD p d = l1.getD p d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hp]

private theorem getD_append_right {l1 l2 : List Nat} {p d : Nat} (hp : l1.length ≤ p) :
    (l1 ++ l2).getD p d = l2.getD (p - l1.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hp]

private theorem getD_out_of_bounds {l : List Nat} {p d : Nat} (hp : l.length ≤ p) :
    l.getD p d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp, Option.getD_none]

private theorem getD_eq_getElem_of_lt {l : List Nat} {i : Nat} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem mem_range'_one {a s n : Nat} :
    a ∈ List.range' s n ↔ s ≤ a ∧ a < s + n := by
  simp only [List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨a - s, by omega, by omega⟩

private theorem range_split_prefix {a b : Nat} (hab : a ≤ b) :
    List.range b = List.range a ++ List.range' a (b - a) := by
  have hsum : a + (b - a) = b := by omega
  have h := @List.range_add a (b - a)
  rw [hsum, ← List.range'_eq_map_range] at h
  exact h

private theorem range_split_at {K i : Nat} (hi : i < K) :
    List.range K = List.range i ++ [i] ++ List.range' (i + 1) (K - (i + 1)) := by
  rw [range_split_prefix hi, List.range_succ]

private theorem dropLast_append_getLast_eq :
    ∀ (L : List Nat) (hne : L ≠ []), L.dropLast ++ [L.getLast hne] = L
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | x :: y :: rest, _ => by
    have hrec := dropLast_append_getLast_eq (y :: rest) (List.cons_ne_nil y rest)
    change x :: ((y :: rest).dropLast ++ [(y :: rest).getLast (List.cons_ne_nil y rest)]) = x :: y :: rest
    rw [hrec]

private theorem packInner_foldl (h : Spec.HintVec) (i : Nat) :
    ∀ (L : List Nat) (y : Nat → Nat) (idx : Nat),
      (∀ j ∈ L, j < 256) →
      let L' := L.filter (h i ·)
      let s' := L.foldl (Rust.packInnerStep h i) (y, idx)
      s'.2 = idx + L'.length ∧
      (∀ p, s'.1 p =
        if idx ≤ p ∧ p < idx + L'.length then L'.getD (p - idx) 0 else y p) := by
  intro L
  induction L with
  | nil =>
    intro y idx _
    refine ⟨by simp, fun p => ?_⟩
    simp only [List.foldl_nil, List.filter_nil, List.length_nil]
    have hfalse : ¬(idx ≤ p ∧ p < idx + 0) := by omega
    simp only [hfalse, ↓reduceIte]
  | cons a L ih =>
    intro y idx hL
    have ha : a < 256 := hL a (List.mem_cons_self ..)
    have hL' : ∀ j ∈ L, j < 256 := fun j hj => hL j (List.mem_cons_of_mem a hj)
    simp only [List.foldl_cons, List.filter_cons, Rust.packInnerStep]
    cases hia : h i a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih y idx hL'
    · simp only [↓reduceIte]
      have htr : Rust.trunc8 a = a := by unfold Rust.trunc8; omega
      rw [htr]
      have ⟨hlen, hfn⟩ := ih (Rust.upd y idx a) (idx + 1) hL'
      refine ⟨by simp only [List.length_cons]; omega, fun p => ?_⟩
      rw [hfn p]
      by_cases hp1 : p = idx
      · subst hp1
        have hlt : ¬(p + 1 ≤ p ∧ p < p + 1 + (L.filter (h i ·)).length) := by omega
        have hin : p ≤ p ∧ p < p + (a :: L.filter (h i ·)).length := by
          simp only [List.length_cons]; omega
        rw [if_neg hlt, if_pos hin]
        simp only [Rust.upd, ↓reduceIte, Nat.sub_self, List.getD_cons_zero]
      · by_cases hp2 : idx + 1 ≤ p ∧ p < idx + 1 + (L.filter (h i ·)).length
        · have hin : idx ≤ p ∧ p < idx + (a :: L.filter (h i ·)).length := by
            simp only [List.length_cons]; omega
          have hsub : p - idx = (p - (idx + 1)) + 1 := by omega
          rw [if_pos hp2, if_pos hin, hsub, List.getD_cons_succ]
        · have hout : ¬(idx ≤ p ∧ p < idx + (a :: L.filter (h i ·)).length) := by
            simp only [List.length_cons]; omega
          rw [if_neg hp2, if_neg hout]
          simp only [Rust.upd, hp1, ↓reduceIte]

private theorem packOuter_foldl (ω : Nat) (h : Spec.HintVec) (hω : ω < 256) :
    ∀ n, Spec.cut h n ≤ ω →
      let s := (List.range n).foldl (Rust.packOuterStep ω h) (fun _ => 0, 0)
      s.2 = Spec.cut h n ∧ ∀ p, s.1 p = Spec.hintBitPack ω n h p := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨rfl, fun p => ?_⟩
    unfold Spec.hintBitPack
    simp only [List.range_zero, List.foldl_nil, List.flatMap_nil, List.getD_nil]
    split
    · rfl
    · split <;> omega
  | succ n ih =>
    intro hcut_le
    have hcut_prev : Spec.cut h n ≤ ω :=
      Nat.le_trans (cut_mono h (Nat.le_succ n)) hcut_le
    have ⟨hidx, hfn⟩ := ih hcut_prev
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hs0_eq : (List.range n).foldl (Rust.packOuterStep ω h) (fun _ => 0, 0) = s0 at hidx hfn ⊢
    unfold Rust.packOuterStep
    have hinner := packInner_foldl h n (List.range 256) s0.1 s0.2 (fun j hj => by
      simpa [List.mem_range] using hj)
    have ⟨h2, h1⟩ := hinner
    have h2' : ((List.range 256).foldl (Rust.packInnerStep h n) s0).2 = Spec.cut h (n + 1) := by
      rw [h2, hidx]; rfl
    refine ⟨h2', fun p => ?_⟩
    dsimp only
    unfold Rust.upd Spec.hintBitPack
    rw [h2']
    have htr : Rust.trunc8 (Spec.cut h (n + 1)) = Spec.cut h (n + 1) := by
      unfold Rust.trunc8; omega
    rw [htr]
    by_cases hp_cut : p = ω + n
    · subst hp_cut
      have h1_lt : ¬(ω + n < ω) := by omega
      have h2_lt : ω + n < ω + (n + 1) := by omega
      have hsub : ω + n - ω + 1 = n + 1 := by omega
      simp only [↓reduceIte, h1_lt, h2_lt, hsub]
    · simp only [hp_cut, ↓reduceIte]
      rw [h1 p, hidx]
      have hlen_n : ((List.range n).flatMap (Spec.rowIdx h)).length = Spec.cut h n :=
        flatMap_rowIdx_length h n
      have hflat : (List.range (n + 1)).flatMap (Spec.rowIdx h) =
          (List.range n).flatMap (Spec.rowIdx h) ++ Spec.rowIdx h n := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
      change (if Spec.cut h n ≤ p ∧ p < Spec.cut h (n + 1) then
                (Spec.rowIdx h n).getD (p - Spec.cut h n) 0
              else s0.1 p) = _
      by_cases hmid : Spec.cut h n ≤ p ∧ p < Spec.cut h (n + 1)
      · have hp_lt_ω : p < ω := by omega
        rw [if_pos hmid, if_pos hp_lt_ω]
        rw [hflat, getD_append_right (by omega : ((List.range n).flatMap (Spec.rowIdx h)).length ≤ p),
            hlen_n]
      · rw [if_neg hmid]
        have hs0_p : s0.1 p = Spec.hintBitPack ω n h p := hfn p
        rw [hs0_p]
        unfold Spec.hintBitPack
        by_cases hp_lt_ω : p < ω
        · rw [if_pos hp_lt_ω, if_pos hp_lt_ω, hflat]
          by_cases hlo : p < Spec.cut h n
          · rw [getD_append_left (by omega)]
          · have hhi : Spec.cut h (n + 1) ≤ p := by omega
            rw [getD_out_of_bounds (by omega), getD_out_of_bounds (by
              rw [List.length_append, hlen_n]; exact hhi)]
        · have hlt_iff : (p < ω + n) ↔ (p < ω + (n + 1)) := by omega
          simp only [hp_lt_ω, hlt_iff, ↓reduceIte]

/-- Rust `Hint::bit_pack` matches FIPS 204 Algorithm 20 `HintBitPack` identically for any
hint of weight `≤ ω` (with `ω < 256`). -/
theorem bitPack_eq_spec (ω K : Nat) (h : Spec.HintVec)
    (hw : Spec.weight K h ≤ ω) (hω : ω < 256) :
    Rust.bitPack ω K h = Spec.hintBitPack ω K h := by
  funext p
  unfold Rust.bitPack
  exact (packOuter_foldl ω h hω K hw).2 p

private theorem list_range_pairwise (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

private theorem rowIdx_pairwise (h : Spec.HintVec) (i : Nat) :
    (Spec.rowIdx h i).Pairwise (· < ·) :=
  (list_range_pairwise 256).filter _

private theorem pairwise_getElem_lt {l : List Nat} (hpw : l.Pairwise (· < ·))
    {a b : Nat} (ha : a < l.length) (hb : b < l.length) (hab : a < b) :
    l[a] < l[b] := by
  induction l generalizing a b with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        have hb' : b < xs.length := Nat.lt_of_succ_lt_succ hb
        exact hpw.1 xs[b] (List.getElem_mem hb')
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        exact ih hpw.2 (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
          (Nat.lt_of_succ_lt_succ hab)

private theorem unpack_upd2_foldl (y : Nat → Nat) (i : Nat) :
    ∀ (ps : List Nat) (acc : Spec.HintVec) (a c : Nat),
      (ps.foldl (fun h p => Rust.upd2 h i (y p) true) acc) a c =
        if a = i ∧ ∃ p ∈ ps, y p = c then true else acc a c := by
  intro ps
  induction ps with
  | nil =>
    intro acc a c
    simp
  | cons p ps ih =>
    intro acc a c
    simp only [List.foldl_cons]
    rw [ih (Rust.upd2 acc i (y p) true) a c]
    unfold Rust.upd2
    by_cases h1 : a = i ∧ ∃ q ∈ ps, y q = c
    · have h2 : a = i ∧ ∃ q ∈ p :: ps, y q = c :=
        ⟨h1.1, let ⟨q, hq, heq⟩ := h1.2; ⟨q, List.mem_cons_of_mem p hq, heq⟩⟩
      rw [if_pos h1, if_pos h2]
    · by_cases h0 : a = i ∧ c = y p
      · have h2 : a = i ∧ ∃ q ∈ p :: ps, y q = c :=
          ⟨h0.1, ⟨p, List.mem_cons_self .., h0.2.symm⟩⟩
        rw [if_neg h1, if_pos h0, if_pos h2]
      · have h2 : ¬(a = i ∧ ∃ q ∈ p :: ps, y q = c) := by
          intro ⟨hai, q, hq, heq⟩
          cases hq with
          | head => exact h0 ⟨hai, heq.symm⟩
          | tail _ hq' => exact h1 ⟨hai, q, hq', heq⟩
        rw [if_neg h1, if_neg h0, if_neg h2]

private theorem hintBitPack_row_entry (ω K : Nat) (h : Spec.HintVec)
    (hw : Spec.weight K h ≤ ω) {i p : Nat} (hi : i < K)
    (hp1 : Spec.cut h i ≤ p) (hp2 : p < Spec.cut h (i + 1)) :
    Spec.hintBitPack ω K h p = (Spec.rowIdx h i).getD (p - Spec.cut h i) 0 := by
  have hcut_le : Spec.cut h (i + 1) ≤ Spec.weight K h := cut_mono h hi
  have hp_lt_ω : p < ω := by omega
  unfold Spec.hintBitPack
  rw [if_pos hp_lt_ω]
  rw [range_split_at hi, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  have hlen_i : ((List.range i).flatMap (Spec.rowIdx h)).length = Spec.cut h i :=
    flatMap_rowIdx_length h i
  have hlen_ip1 : ((List.range i).flatMap (Spec.rowIdx h) ++ Spec.rowIdx h i).length =
      Spec.cut h (i + 1) := by
    rw [List.length_append, hlen_i]; rfl
  rw [getD_append_left (by omega : p < ((List.range i).flatMap (Spec.rowIdx h) ++ Spec.rowIdx h i).length),
      getD_append_right (by omega : ((List.range i).flatMap (Spec.rowIdx h)).length ≤ p),
      hlen_i]

private theorem unpack_foldlM_spec (ω K : Nat) (h : Spec.HintVec)
    (hw : Spec.weight K h ≤ ω) :
    ∀ n ≤ K,
      (List.range n).foldlM (Rust.unpackStep ω (Spec.hintBitPack ω K h))
        (fun _ _ => false, 0) =
      some (fun a c => if a < n ∧ c < 256 then h a c else false, Spec.cut h n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [Spec.cut]
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.foldlM_append, ih (Nat.le_of_succ_le hn), opt_bind_some]
    simp only [List.foldlM_cons, List.foldlM_nil]
    rw [opt_bind_pure]
    unfold Rust.unpackStep
    have hcut_n : Spec.hintBitPack ω K h (ω + n) = Spec.cut h (n + 1) := by
      unfold Spec.hintBitPack
      have h1 : ¬(ω + n < ω) := by omega
      have h2 : ω + n < ω + K := by omega
      have h3 : ω + n - ω + 1 = n + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
    dsimp only
    rw [hcut_n]
    have hinc : (List.range' (Spec.cut h n) (Spec.cut h (n + 1) - Spec.cut h n - 1)).all
        (fun p => decide (Spec.hintBitPack ω K h p < Spec.hintBitPack ω K h (p + 1))) = true := by
      rw [List.all_eq_true]
      intro p hp
      simp only [List.mem_range'] at hp
      rw [decide_eq_true_eq]
      have hp1 : Spec.cut h n ≤ p := by omega
      have hp2 : p + 1 < Spec.cut h (n + 1) := by omega
      rw [hintBitPack_row_entry ω K h hw hn hp1 (by omega),
          hintBitPack_row_entry ω K h hw hn (by omega) hp2]
      have hlen : (Spec.rowIdx h n).length = Spec.cut h (n + 1) - Spec.cut h n := by
        change (Spec.rowIdx h n).length = Spec.cut h n + (Spec.rowIdx h n).length - Spec.cut h n
        omega
      have ha : p - Spec.cut h n < (Spec.rowIdx h n).length := by omega
      have hb : p + 1 - Spec.cut h n < (Spec.rowIdx h n).length := by omega
      rw [getD_eq_getElem_of_lt ha, getD_eq_getElem_of_lt hb]
      exact pairwise_getElem_lt (rowIdx_pairwise h n) ha hb (by omega)
    rw [hinc]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply Prod.ext
    · funext a c
      dsimp only
      rw [unpack_upd2_foldl]
      by_cases han : a = n
      · subst han
        have hlt_n : ¬(a < a ∧ c < 256) := by omega
        have hlt_s : a < a + 1 := Nat.lt_succ_self a
        have hex : (∃ p ∈ List.range' (Spec.cut h a) (Spec.cut h (a + 1) - Spec.cut h a),
            Spec.hintBitPack ω K h p = c) ↔ (c < 256 ∧ h a c = true) := by
          constructor
          · rintro ⟨p, hp, hpc⟩
            simp only [List.mem_range'] at hp
            rw [hintBitPack_row_entry ω K h hw hn (by omega) (by omega)] at hpc
            have hidx_lt : p - Spec.cut h a < (Spec.rowIdx h a).length := by
              change p - Spec.cut h a < (Spec.rowIdx h a).length
              have hlen : Spec.cut h (a + 1) = Spec.cut h a + (Spec.rowIdx h a).length := rfl
              omega
            rw [getD_eq_getElem_of_lt hidx_lt] at hpc
            have hmem : c ∈ Spec.rowIdx h a := hpc ▸ List.getElem_mem hidx_lt
            unfold Spec.rowIdx at hmem
            simpa [List.mem_filter, List.mem_range] using hmem
          · rintro ⟨hc, hac⟩
            have hmem : c ∈ Spec.rowIdx h a := by
              unfold Spec.rowIdx
              simpa [List.mem_filter, List.mem_range] using ⟨hc, hac⟩
            rcases List.getElem_of_mem hmem with ⟨k, hk, hkc⟩
            have hlen : Spec.cut h (a + 1) = Spec.cut h a + (Spec.rowIdx h a).length := rfl
            refine ⟨Spec.cut h a + k, ?_, ?_⟩
            · rw [mem_range'_one]; omega
            · rw [hintBitPack_row_entry ω K h hw hn (by omega) (by omega)]
              have hsub : Spec.cut h a + k - Spec.cut h a = k := by omega
              rw [hsub, getD_eq_getElem_of_lt hk, hkc]
        by_cases hc : c < 256 ∧ h a c = true
        · have hcond : a = a ∧ ∃ p ∈ List.range' (Spec.cut h a) (Spec.cut h (a + 1) - Spec.cut h a),
              Spec.hintBitPack ω K h p = c := ⟨rfl, hex.mpr hc⟩
          rw [if_pos hcond, if_pos ⟨hlt_s, hc.1⟩, hc.2]
        · have hcond : ¬(a = a ∧ ∃ p ∈ List.range' (Spec.cut h a) (Spec.cut h (a + 1) - Spec.cut h a),
              Spec.hintBitPack ω K h p = c) := fun ⟨_, hx⟩ => hc (hex.mp hx)
          rw [if_neg hcond, if_neg hlt_n]
          by_cases hc2 : c < 256
          · have hfalse : h a c = false := by
              cases hval : h a c
              · rfl
              · exact absurd ⟨hc2, hval⟩ hc
            rw [if_pos ⟨hlt_s, hc2⟩, hfalse]
          · rw [if_neg (fun h' => hc2 h'.2)]
      · have hcond : ¬(a = n ∧ ∃ p ∈ List.range' (Spec.cut h n) (Spec.cut h (n + 1) - Spec.cut h n),
            Spec.hintBitPack ω K h p = c) := fun ⟨h, _⟩ => han h
        have hlt_iff : (a < n) ↔ (a < n + 1) := by omega
        rw [if_neg hcond]
        simp only [hlt_iff]
    · rfl

/-- Exact round-trip bijection: `Hint::bit_unpack(Hint::bit_pack(h)) = some h` for every
well-formed hint `h` of weight `≤ ω` (`ω < 256`). -/
theorem bitUnpack_bitPack (ω K : Nat) (h : Spec.HintVec)
    (hwf : Spec.HintWF K h) (hw : Spec.weight K h ≤ ω) (hω : ω < 256) :
    Rust.bitUnpack ω K (Rust.bitPack ω K h) = some h := by
  rw [bitPack_eq_spec ω K h hw hω]
  unfold Rust.bitUnpack
  let y := Spec.hintBitPack ω K h
  have hcut_val : ∀ i < K, y (ω + i) = Spec.cut h (i + 1) := by
    intro i hi
    unfold y Spec.hintBitPack
    have h1 : ¬(ω + i < ω) := by omega
    have h2 : ω + i < ω + K := by omega
    have h3 : ω + i - ω + 1 = i + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
  have hmono : (List.range (K - 1)).all (fun i => decide (y (ω + i) ≤ y (ω + (i + 1)))) = true := by
    rw [List.all_eq_true]
    intro i hi
    simp only [List.mem_range, decide_eq_true_eq] at hi ⊢
    rw [hcut_val i (by omega), hcut_val (i + 1) (by omega)]
    exact cut_mono h (Nat.le_succ _)
  have hmax_le : Rust.listMax ((List.range K).map (fun i => y (ω + i))) ≤ Spec.weight K h := by
    apply listMax_le
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [hcut_val i hi]
    exact cut_mono h hi
  have hmax_ge : Spec.weight K h ≤ Rust.listMax ((List.range K).map (fun i => y (ω + i))) := by
    cases K with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hmem : y (ω + k) ∈ (List.range (k + 1)).map (fun i => y (ω + i)) := by
        simp only [List.mem_map, List.mem_range]
        exact ⟨k, Nat.lt_succ_self k, rfl⟩
      have hle := listMax_mem_le hmem
      rw [hcut_val k (Nat.lt_succ_self k)] at hle
      exact hle
  have hmax_eq : Rust.listMax ((List.range K).map (fun i => y (ω + i))) = Spec.weight K h :=
    Nat.le_antisymm hmax_le hmax_ge
  have hpad : Rust.listMax ((List.range' (Spec.weight K h) (ω - Spec.weight K h)).map y) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply listMax_le
    intro x hx
    simp only [List.mem_map, List.mem_range'] at hx
    rcases hx with ⟨p, hp, rfl⟩
    unfold y Spec.hintBitPack
    have hp_lt : p < ω := by omega
    rw [if_pos hp_lt]
    rw [getD_out_of_bounds (by rw [flatMap_rowIdx_length]; unfold Spec.weight at hp; omega)]
    exact Nat.le_refl 0
  dsimp only
  change (if (!((List.range (K - 1)).all (fun i => decide (y (ω + i) ≤ y (ω + (i + 1))))) ||
      decide (Rust.listMax ((List.range K).map (fun i => y (ω + i))) > ω) ||
      decide (Rust.listMax ((List.range' (Rust.listMax ((List.range K).map (fun i => y (ω + i))))
        (ω - Rust.listMax ((List.range K).map (fun i => y (ω + i))))).map y) > 0))
    then none
    else match (List.range K).foldlM (Rust.unpackStep ω y) (fun _ _ => false, 0) with
      | none => none
      | some s => some s.1) = some h
  rw [hmono, hmax_eq, hpad]
  have hnot_gt : ¬(Spec.weight K h > ω) := by omega
  simp only [Bool.not_true, hnot_gt, decide_false, Bool.false_or, Nat.not_lt_zero,
    Bool.false_eq_true, ↓reduceIte]
  rw [unpack_foldlM_spec ω K h hw K (Nat.le_refl K)]
  dsimp only
  congr 1
  funext a c
  by_cases hac : a < K ∧ c < 256
  · rw [if_pos hac]
  · rw [if_neg hac]
    cases hval : h a c
    · rfl
    · exact absurd (hwf a c hval) hac

/-! ### Strict canonicality & rejection of malformed hint encodings (FIPS 204 Alg 21) -/

/-- Strict rejection: `Hint::bit_unpack` returns `none` if the cut array is not monotonically
non-decreasing (`y[ω + i] > y[ω + i + 1]` for some `i < K - 1`). -/
theorem bitUnpack_rejects_decreasing_cuts (ω K : Nat) (y : Spec.Bytes)
    (i : Nat) (hi : i < K - 1) (hdec : y (ω + i) > y (ω + (i + 1))) :
    Rust.bitUnpack ω K y = none := by
  unfold Rust.bitUnpack
  dsimp only
  have hmono_false : (List.range (K - 1)).all (fun j => decide (y (ω + j) ≤ y (ω + (j + 1)))) = false := by
    cases hall : (List.range (K - 1)).all (fun j => decide (y (ω + j) ≤ y (ω + (j + 1))))
    · rfl
    · rw [List.all_eq_true] at hall
      have := hall i (by simpa [List.mem_range] using hi)
      simp only [decide_eq_true_eq] at this
      omega
  rw [hmono_false]
  simp

/-- Strict rejection: `Hint::bit_unpack` returns `none` if any cut exceeds `ω`
(`y[ω + i] > ω` for some `i < K`). -/
theorem bitUnpack_rejects_oversized_cut (ω K : Nat) (y : Spec.Bytes)
    (i : Nat) (hi : i < K) (hgt : y (ω + i) > ω) :
    Rust.bitUnpack ω K y = none := by
  unfold Rust.bitUnpack
  dsimp only
  have hmem : y (ω + i) ∈ (List.range K).map (fun j => y (ω + j)) := by
    simp only [List.mem_map, List.mem_range]
    exact ⟨i, hi, rfl⟩
  have hmax : y (ω + i) ≤ Rust.listMax ((List.range K).map (fun j => y (ω + j))) :=
    listMax_mem_le hmem
  have hcond : Rust.listMax ((List.range K).map (fun j => y (ω + j))) > ω := by omega
  simp [hcond]

/-- Strict rejection: `Hint::bit_unpack` returns `none` if any trailing padding byte
at index `p ∈ [maxCut, ω)` is non-zero. -/
theorem bitUnpack_rejects_nonzero_padding (ω K : Nat) (y : Spec.Bytes)
    (p : Nat) (hp_lo : ∀ i < K, y (ω + i) ≤ p) (hp_hi : p < ω) (hnz : y p > 0) :
    Rust.bitUnpack ω K y = none := by
  unfold Rust.bitUnpack
  dsimp only
  let maxCut := Rust.listMax ((List.range K).map (fun j => y (ω + j)))
  have hmax_le : maxCut ≤ p := by
    apply listMax_le
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact hp_lo i hi
  have hmem : y p ∈ (List.range' maxCut (ω - maxCut)).map y := by
    simp only [List.mem_map, mem_range'_one]
    exact ⟨p, ⟨by omega, by omega⟩, rfl⟩
  have hpad_gt : Rust.listMax ((List.range' maxCut (ω - maxCut)).map y) > 0 := by
    have := listMax_mem_le hmem
    omega
  simp [maxCut] at hpad_gt
  simp [hpad_gt]

private theorem unpack_foldlM_second_eq (ω : Nat) (y : Spec.Bytes) :
    ∀ n s,
      (List.range n).foldlM (Rust.unpackStep ω y) (fun _ _ => false, 0) = some s →
      s.2 = if n = 0 then 0 else y (ω + (n - 1)) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    simp only [List.range_zero, List.foldlM_nil, opt_pure, Option.some.injEq] at hs
    subst hs; rfl
  | succ n _ =>
    intro s hs
    rw [List.range_succ, List.foldlM_append] at hs
    cases hprev : (List.range n).foldlM (Rust.unpackStep ω y) (fun _ _ => false, 0) with
    | none => rw [hprev] at hs; cases hs
    | some s0 =>
      rw [hprev, opt_bind_some] at hs
      simp only [List.foldlM_cons, List.foldlM_nil] at hs
      rw [opt_bind_pure] at hs
      unfold Rust.unpackStep at hs
      dsimp only at hs
      split at hs
      · cases hs
      · simp only [Option.some.injEq] at hs
        subst hs
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- Strict rejection: `Hint::bit_unpack` returns `none` if any polynomial's index slice
contains duplicate or out-of-order indices (`y[p] ≥ y[p + 1]` within polynomial `i`'s slice). -/
theorem bitUnpack_rejects_nonincreasing_indices (ω K : Nat) (y : Spec.Bytes)
    (i : Nat) (hi : i < K) (p : Nat)
    (hp1 : (if i = 0 then 0 else y (ω + (i - 1))) ≤ p)
    (hp2 : p + 1 < y (ω + i))
    (hbad : y p ≥ y (p + 1)) :
    Rust.bitUnpack ω K y = none := by
  unfold Rust.bitUnpack
  dsimp only
  split
  · rfl
  · have hnone : (List.range K).foldlM (Rust.unpackStep ω y) (fun _ _ => false, 0) = none := by
      rw [range_split_at hi, List.foldlM_append, List.foldlM_append]
      cases hprev : (List.range i).foldlM (Rust.unpackStep ω y) (fun _ _ => false, 0) with
      | none => rfl
      | some s0 =>
        have hs0 := unpack_foldlM_second_eq ω y i s0 hprev
        rw [opt_bind_some]
        simp only [List.foldlM_cons, List.foldlM_nil]
        rw [opt_bind_pure]
        unfold Rust.unpackStep
        dsimp only
        rw [hs0]
        have hall_false : (List.range' (if i = 0 then 0 else y (ω + (i - 1)))
            (y (ω + i) - (if i = 0 then 0 else y (ω + (i - 1))) - 1)).all
            (fun q => decide (y q < y (q + 1))) = false := by
          cases hall : (List.range' (if i = 0 then 0 else y (ω + (i - 1)))
              (y (ω + i) - (if i = 0 then 0 else y (ω + (i - 1))) - 1)).all
              (fun q => decide (y q < y (q + 1)))
          · rfl
          · rw [List.all_eq_true] at hall
            have := hall p (by rw [mem_range'_one]; omega)
            simp only [decide_eq_true_eq] at this
            omega
        rw [hall_false]
        rfl
    rw [hnone]

private theorem pairwise_filter_range :
    ∀ (n : Nat) (L : List Nat),
      L.Pairwise (· < ·) →
      (∀ x ∈ L, x < n) →
      (List.range n).filter (fun x => decide (x ∈ L)) = L := by
  intro n
  induction n with
  | zero =>
    intro L _ hlt
    cases L with
    | nil => rfl
    | cons x xs => exact absurd (hlt x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro L hpw hlt
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hn : n ∈ L
    · have hne : L ≠ [] := by intro h; subst h; cases hn
      have hlast_eq : L = L.dropLast ++ [L.getLast hne] := (dropLast_append_getLast_eq L hne).symm
      have hlast_val : L.getLast hne = n := by
        have hle : L.getLast hne ≤ n := Nat.lt_succ_iff.mp (hlt _ (List.getLast_mem hne))
        have hge : n ≤ L.getLast hne := by
          rw [hlast_eq] at hn hpw
          rw [List.mem_append, List.mem_singleton] at hn
          rcases hn with hdl | hEq
          · rw [List.pairwise_append] at hpw
            have := hpw.2.2 n hdl (L.getLast hne) (List.mem_singleton.mpr rfl)
            omega
          · omega
        omega
      rw [hlast_val] at hlast_eq
      have hdl_pw : L.dropLast.Pairwise (· < ·) := by
        rw [hlast_eq, List.pairwise_append] at hpw
        exact hpw.1
      have hdl_lt : ∀ x ∈ L.dropLast, x < n := by
        intro x hx
        rw [hlast_eq, List.pairwise_append] at hpw
        exact hpw.2.2 x hx n (List.mem_singleton.mpr rfl)
      have hfilt_eq : (List.range n).filter (fun x => decide (x ∈ L)) =
          (List.range n).filter (fun x => decide (x ∈ L.dropLast)) := by
        apply List.filter_congr
        intro x hx
        simp only [List.mem_range] at hx
        have hiff : x ∈ L ↔ x ∈ L.dropLast := by
          constructor
          · intro hmem
            rw [hlast_eq, List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hmem | hEq
            · exact hmem
            · omega
          · intro hmem
            rw [hlast_eq, List.mem_append]
            exact Or.inl hmem
        simp [hiff]
      simp only [hn, decide_true, ↓reduceIte]
      rw [hfilt_eq, ih L.dropLast hdl_pw hdl_lt, ← hlast_eq]
    · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      apply ih L hpw
      intro x hx
      have hx_lt := hlt x hx
      have hx_ne : x ≠ n := fun h => hn (h ▸ hx)
      omega

private theorem range'_map_pairwise {y : Spec.Bytes} {s len : Nat}
    (hall : (List.range' s (len - 1)).all (fun p => decide (y p < y (p + 1))) = true) :
    ((List.range' s len).map y).Pairwise (· < ·) := by
  rw [List.all_eq_true] at hall
  have hstep : ∀ p, s ≤ p → p + 1 < s + len → y p < y (p + 1) := by
    intro p hp1 hp2
    have hmem : p ∈ List.range' s (len - 1) := by
      rw [mem_range'_one]; omega
    simpa [decide_eq_true_eq] using hall p hmem
  have hmono : ∀ a b, s ≤ a → a < b → b < s + len → y a < y b := by
    intro a b ha hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b
      · subst heq; exact hstep a ha hb
      · exact Nat.lt_trans (ih (by omega) (by omega)) (hstep b (by omega) hb)
  rw [List.pairwise_map]
  induction len generalizing s with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, List.pairwise_cons]
    refine ⟨?_, ih (by
      intro p hp
      apply hall p
      rw [mem_range'_one] at hp ⊢; omega) (by
      intro p hp1 hp2; exact hstep p (by omega) (by omega)) (by
      intro a b ha hab hb; exact hmono a b (by omega) hab (by omega))⟩
    intro b hb
    rw [mem_range'_one] at hb
    exact hmono s b (Nat.le_refl s) (by omega) (by omega)

private theorem unpack_foldlM_invariants (ω : Nat) (y : Spec.Bytes) :
    ∀ n s,
      (List.range n).foldlM (Rust.unpackStep ω y) (fun _ _ => false, 0) = some s →
      (∀ i < n,
        let st := if i = 0 then 0 else y (ω + (i - 1))
        let en := y (ω + i)
        ((List.range' st (en - st)).map y).Pairwise (· < ·) ∧
        ∀ c, s.1 i c = decide (c ∈ (List.range' st (en - st)).map y)) ∧
      (∀ i ≥ n, ∀ c, s.1 i c = false) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    simp only [List.range_zero, List.foldlM_nil, opt_pure, Option.some.injEq] at hs
    subst hs
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | succ n ih =>
    intro s hs
    rw [List.range_succ, List.foldlM_append] at hs
    cases hprev : (List.range n).foldlM (Rust.unpackStep ω y) (fun _ _ => false, 0) with
    | none => rw [hprev] at hs; cases hs
    | some s0 =>
      have ⟨hprev_in, hprev_out⟩ := ih s0 hprev
      have hs0_2 := unpack_foldlM_second_eq ω y n s0 hprev
      rw [hprev, opt_bind_some] at hs
      simp only [List.foldlM_cons, List.foldlM_nil] at hs
      rw [opt_bind_pure] at hs
      unfold Rust.unpackStep at hs
      dsimp only at hs
      rw [hs0_2] at hs
      cases hall : (List.range' (if n = 0 then 0 else y (ω + (n - 1)))
          (y (ω + n) - (if n = 0 then 0 else y (ω + (n - 1))) - 1)).all
          (fun p => decide (y p < y (p + 1)))
      · rw [hall] at hs; simp at hs
      · rw [hall] at hs
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        constructor
        · intro i hi
          by_cases hin : i = n
          · subst hin
            refine ⟨range'_map_pairwise hall, fun c => ?_⟩
            dsimp only
            rw [unpack_upd2_foldl]
            have hfalse : s0.1 i c = false := hprev_out i (Nat.le_refl i) c
            rw [hfalse]
            by_cases hex : ∃ p ∈ List.range' (if i = 0 then 0 else y (ω + (i - 1)))
                (y (ω + i) - (if i = 0 then 0 else y (ω + (i - 1)))), y p = c
            · have hmem : c ∈ (List.range' (if i = 0 then 0 else y (ω + (i - 1)))
                  (y (ω + i) - (if i = 0 then 0 else y (ω + (i - 1))))).map y := by
                simpa [List.mem_map] using hex
              rw [if_pos ⟨rfl, hex⟩, decide_eq_true hmem]
            · have hmem : c ∉ (List.range' (if i = 0 then 0 else y (ω + (i - 1)))
                  (y (ω + i) - (if i = 0 then 0 else y (ω + (i - 1))))).map y := by
                simpa [List.mem_map] using hex
              rw [if_neg (fun ⟨_, h⟩ => hex h), decide_eq_false hmem]
          · have hi' : i < n := by omega
            have ⟨hpw, hchar⟩ := hprev_in i hi'
            refine ⟨hpw, fun c => ?_⟩
            dsimp only
            rw [unpack_upd2_foldl]
            simp only [hin, false_and, ↓reduceIte, hchar c]
        · intro i hi c
          dsimp only
          rw [unpack_upd2_foldl]
          have hne : i ≠ n := by omega
          simp only [hne, false_and, ↓reduceIte]
          exact hprev_out i (by omega) c

/-- Canonicality / right-inverse bijection (FIPS 204 Alg 20 & 21): whenever `Hint::bit_unpack`
accepts a byte string `y` (`∀ p < ω + K, y p < 256`, `ω < 256`) and returns `some h`, the decoded
hint `h` is well-formed (`HintWF K h`), has weight `≤ ω`, and re-packing `h` reproduces `y`
byte-for-byte on `[0, ω + K)`. In particular, no two distinct encodings decode to the same hint. -/
theorem bitPack_bitUnpack (ω K : Nat) (y : Spec.Bytes) (h : Spec.HintVec)
    (hω : ω < 256) (hbytes : ∀ p < ω + K, y p < 256)
    (hunpack : Rust.bitUnpack ω K y = some h) :
    Spec.HintWF K h ∧ Spec.weight K h ≤ ω ∧
      ∀ p < ω + K, Rust.bitPack ω K h p = y p := by
  unfold Rust.bitUnpack at hunpack
  dsimp only at hunpack
  let cuts : Nat → Nat := fun i => y (ω + i)
  let maxCut := Rust.listMax ((List.range K).map cuts)
  let mono := (List.range (K - 1)).all (fun i => decide (cuts i ≤ cuts (i + 1)))
  cases hguard : (!mono || decide (maxCut > ω) ||
      decide (Rust.listMax ((List.range' maxCut (ω - maxCut)).map y) > 0))
  · change (if (!mono || decide (maxCut > ω) ||
        decide (Rust.listMax ((List.range' maxCut (ω - maxCut)).map y) > 0))
      then none
      else match (List.range K).foldlM (Rust.unpackStep ω y) (fun _ _ => false, 0) with
        | none => none
        | some s => some s.1) = some h at hunpack
    rw [hguard] at hunpack
    simp only [Bool.false_eq_true, ↓reduceIte] at hunpack
    have hmono_true : mono = true := by
      cases hm : mono
      · rw [hm] at hguard; simp at hguard
      · rfl
    have hmax_le_ω : maxCut ≤ ω := by
      cases hgt : decide (maxCut > ω)
      · simp only [decide_eq_false_iff_not] at hgt; omega
      · rw [hgt] at hguard; simp at hguard
    have hpad_zero : Rust.listMax ((List.range' maxCut (ω - maxCut)).map y) = 0 := by
      cases hnz : decide (Rust.listMax ((List.range' maxCut (ω - maxCut)).map y) > 0)
      · simp only [decide_eq_false_iff_not] at hnz; omega
      · rw [hnz] at hguard; simp at hguard
    cases hfold : (List.range K).foldlM (Rust.unpackStep ω y) (fun _ _ => false, 0) with
    | none => rw [hfold] at hunpack; cases hunpack
    | some s =>
      rw [hfold] at hunpack
      simp only [Option.some.injEq] at hunpack
      subst hunpack
      have ⟨hin, hout⟩ := unpack_foldlM_invariants ω y K s hfold
      have hcuts_mono : ∀ i < K - 1, cuts i ≤ cuts (i + 1) := by
        intro i hi
        rw [List.all_eq_true] at hmono_true
        have := hmono_true i (by simpa [List.mem_range] using hi)
        simpa [decide_eq_true_eq] using this
      have hcuts_le_max : ∀ i < K, cuts i ≤ maxCut := by
        intro i hi
        apply listMax_mem_le
        simp only [List.mem_map, List.mem_range]
        exact ⟨i, hi, rfl⟩
      have hcuts_le_ω : ∀ i < K, cuts i ≤ ω := fun i hi => Nat.le_trans (hcuts_le_max i hi) hmax_le_ω
      have hrow_eq : ∀ i < K,
          Spec.rowIdx s.1 i =
            (List.range' (if i = 0 then 0 else cuts (i - 1))
              (cuts i - (if i = 0 then 0 else cuts (i - 1)))).map y := by
        intro i hi
        have ⟨hpw, hchar⟩ := hin i hi
        unfold Spec.rowIdx
        have hfilt : (List.range 256).filter (s.1 i ·) =
            (List.range 256).filter (fun c => decide (c ∈ (List.range'
              (if i = 0 then 0 else cuts (i - 1))
              (cuts i - (if i = 0 then 0 else cuts (i - 1)))).map y)) := by
          apply List.filter_congr
          intro c _; exact hchar c
        rw [hfilt]
        apply pairwise_filter_range 256 _ hpw
        intro x hx
        simp only [List.mem_map, mem_range'_one] at hx
        rcases hx with ⟨p, hp, rfl⟩
        have hci : y (ω + i) ≤ ω := hcuts_le_ω i hi
        have hst_le : (if i = 0 then 0 else y (ω + (i - 1))) ≤ y (ω + i) := by
          split
          · exact Nat.zero_le _
          · have := hcuts_mono (i - 1) (by omega)
            have heq : i - 1 + 1 = i := by omega
            rwa [heq] at this
        exact hbytes p (by omega)
      have hcut_eq : ∀ n ≤ K, Spec.cut s.1 n = if n = 0 then 0 else cuts (n - 1) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          change Spec.cut s.1 n + (Spec.rowIdx s.1 n).length = _
          rw [ih (Nat.le_of_succ_le hn), hrow_eq n hn, List.length_map, List.length_range']
          have hst_le : (if n = 0 then 0 else cuts (n - 1)) ≤ cuts n := by
            split
            · exact Nat.zero_le _
            · have := hcuts_mono (n - 1) (by omega)
              have heq : n - 1 + 1 = n := by omega
              rwa [heq] at this
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          omega
      have hweight_eq : Spec.weight K s.1 = maxCut := by
        unfold Spec.weight
        rw [hcut_eq K (Nat.le_refl K)]
        cases K with
        | zero =>
          unfold maxCut Rust.listMax
          rfl
        | succ k =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          apply Nat.le_antisymm
          · exact hcuts_le_max k (Nat.lt_succ_self k)
          · apply listMax_le
            intro x hx
            simp only [List.mem_map, List.mem_range] at hx
            rcases hx with ⟨i, hi, rfl⟩
            have hle_chain : ∀ a b, a ≤ b → b ≤ k → cuts a ≤ cuts b := by
              intro a b hab hbk
              induction b with
              | zero =>
                have : a = 0 := by omega
                subst this; exact Nat.le_refl _
              | succ b ihb =>
                by_cases hlt : a ≤ b
                · exact Nat.le_trans (ihb hlt (by omega)) (hcuts_mono b (by omega))
                · have : a = b + 1 := by omega
                  subst this; exact Nat.le_refl _
            exact hle_chain i k (by omega) (Nat.le_refl k)
      have hwf : Spec.HintWF K s.1 := by
        intro i j hij
        by_cases hi : i < K
        · refine ⟨hi, ?_⟩
          have ⟨_, hchar⟩ := hin i hi
          rw [hchar j, decide_eq_true_eq, List.mem_map] at hij
          rcases hij with ⟨p, hp, rfl⟩
          rw [mem_range'_one] at hp
          have hci : y (ω + i) ≤ ω := hcuts_le_ω i hi
          have hst_le : (if i = 0 then 0 else y (ω + (i - 1))) ≤ y (ω + i) := by
            split
            · exact Nat.zero_le _
            · have := hcuts_mono (i - 1) (by omega)
              have heq : i - 1 + 1 = i := by omega
              rwa [heq] at this
          exact hbytes p (by omega)
        · exact absurd (hout i (by omega) j ▸ hij) (by decide)
      have hw : Spec.weight K s.1 ≤ ω := hweight_eq ▸ hmax_le_ω
      refine ⟨hwf, hw, fun p hp => ?_⟩
      rw [bitPack_eq_spec ω K s.1 hw hω]
      unfold Spec.hintBitPack
      by_cases hp_ω : p < ω
      · rw [if_pos hp_ω]
        have hflat_eq : ∀ n ≤ K,
            (List.range n).flatMap (Spec.rowIdx s.1) =
              (List.range (Spec.cut s.1 n)).map y := by
          intro n
          induction n with
          | zero => intro _; simp [Spec.cut]
          | succ n ih =>
            intro hn
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, ih (Nat.le_of_succ_le hn), hrow_eq n hn,
                hcut_eq n (Nat.le_of_succ_le hn), hcut_eq (n + 1) hn]
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hst_le : (if n = 0 then 0 else cuts (n - 1)) ≤ cuts n := by
              split
              · exact Nat.zero_le _
              · have := hcuts_mono (n - 1) (by omega)
                have heq : n - 1 + 1 = n := by omega
                rwa [heq] at this
            rw [← List.map_append]
            congr 1
            exact (range_split_prefix hst_le).symm
        rw [hflat_eq K (Nat.le_refl K)]
        by_cases hp_cut : p < Spec.weight K s.1
        · have hlen : p < ((List.range (Spec.cut s.1 K)).map y).length := by
            rw [List.length_map, List.length_range]; exact hp_cut
          rw [getD_eq_getElem_of_lt hlen, List.getElem_map, List.getElem_range]
        · rw [getD_out_of_bounds (by rw [List.length_map, List.length_range]; exact Nat.le_of_not_lt hp_cut)]
          have hmem : y p ∈ (List.range' maxCut (ω - maxCut)).map y := by
            simp only [List.mem_map, mem_range'_one]
            exact ⟨p, by omega, rfl⟩
          have hle := listMax_mem_le hmem
          omega
      · rw [if_neg hp_ω, if_pos hp]
        rw [hcut_eq (p - ω + 1) (by omega)]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hidx : ω + (p - ω) = p := by omega
        exact congrArg y hidx
  · change (if (!mono || decide (maxCut > ω) ||
        decide (Rust.listMax ((List.range' maxCut (ω - maxCut)).map y) > 0))
      then none
      else match (List.range K).foldlM (Rust.unpackStep ω y) (fun _ _ => false, 0) with
        | none => none
        | some s => some s.1) = some h at hunpack
    rw [hguard] at hunpack
    simp at hunpack

/-- Concrete FIPS 204 ML-DSA-44/65/87 (`(K, ω) ∈ [(4, 80), (6, 55), (8, 75)]`) round-trip
bijection for `Hint::bit_pack` / `Hint::bit_unpack`. -/
theorem hint_bijection_all_fips204_params :
    ∀ param ∈ Rust.hintParams,
      ∀ h : Spec.HintVec, Spec.HintWF param.1 h → Spec.weight param.1 h ≤ param.2 →
        Rust.bitUnpack param.2 param.1 (Rust.bitPack param.2 param.1 h) = some h := by
  intro param hmem h hwf hw
  unfold Rust.hintParams at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;>
    exact bitUnpack_bitPack _ _ h hwf hw (by decide)

/-- Concrete FIPS 204 ML-DSA-44/65/87 (`(K, ω) ∈ [(4, 80), (6, 55), (8, 75)]`) canonicality:
every accepted byte string is byte-for-byte identical to re-packing its decoded hint. -/
theorem hint_canonical_all_fips204_params :
    ∀ param ∈ Rust.hintParams,
      ∀ (y : Spec.Bytes) (h : Spec.HintVec),
        (∀ p < param.2 + param.1, y p < 256) →
        Rust.bitUnpack param.2 param.1 y = some h →
        Spec.HintWF param.1 h ∧ Spec.weight param.1 h ≤ param.2 ∧
          ∀ p < param.2 + param.1, Rust.bitPack param.2 param.1 h p = y p := by
  intro param hmem y h hbytes hunpack
  unfold Rust.hintParams at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;>
    exact bitPack_bitUnpack _ _ y h (by decide) hbytes hunpack

end Proofs

#print axioms Proofs.power2round_eq_spec
#print axioms Proofs.power2round_spec_bounds_and_reconstruct
#print axioms Proofs.rust_power2round_correct
#print axioms Proofs.decompose_44_eq_spec
#print axioms Proofs.decompose_65_87_eq_spec
#print axioms Proofs.highBits_44_eq_spec
#print axioms Proofs.lowBits_44_eq_spec
#print axioms Proofs.highBits_65_87_eq_spec
#print axioms Proofs.lowBits_65_87_eq_spec
#print axioms Proofs.decompose_44_bounds_and_reconstruct
#print axioms Proofs.decompose_65_87_bounds_and_reconstruct
#print axioms Proofs.decompose_44_edge_case
#print axioms Proofs.decompose_65_87_edge_case
#print axioms Proofs.rust_decompose_44_correct
#print axioms Proofs.rust_decompose_65_87_correct
#print axioms Proofs.makeHint_44_eq_spec
#print axioms Proofs.makeHint_65_87_eq_spec
#print axioms Proofs.useHint_44_eq_spec
#print axioms Proofs.useHint_65_87_eq_spec
#print axioms Proofs.useHint_makeHint_44_spec
#print axioms Proofs.useHint_makeHint_65_87_spec
#print axioms Proofs.rust_useHint_makeHint_44
#print axioms Proofs.rust_useHint_makeHint_65_87
#print axioms Proofs.bitPack_eq_spec
#print axioms Proofs.bitUnpack_bitPack
#print axioms Proofs.bitUnpack_rejects_decreasing_cuts
#print axioms Proofs.bitUnpack_rejects_oversized_cut
#print axioms Proofs.bitUnpack_rejects_nonzero_padding
#print axioms Proofs.bitUnpack_rejects_nonincreasing_indices
#print axioms Proofs.bitPack_bitUnpack
#print axioms Proofs.hint_bijection_all_fips204_params
#print axioms Proofs.hint_canonical_all_fips204_params
