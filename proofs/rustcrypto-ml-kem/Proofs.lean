import Spec
import RustModel

/-!
# Machine-checked refinement proofs: RustCrypto `ml-kem` ↔ FIPS 203

All proofs are pure-kernel (`omega`, `simp`, `decide`); no `sorry`, no custom axioms,
no `native_decide`, no `bv_decide` (hence no `Lean.ofReduceBool`).
-/

open Rust

namespace Proofs

/-! ## Theorem 1 — `Compress_d` (compress.rs:38-45) -/

theorem pow_le_2048 {d : Nat} (hd : d ≤ 11) : 2 ^ d ≤ 2048 :=
  Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) hd) (by decide)

theorem toNat_toUInt64_small {d : Nat} (hd : d ≤ 11) : d.toUInt64.toNat % 64 = d := by
  simp [Nat.toUInt64]; omega

theorem compressProd_toNat (d : Nat) (hd : d ≤ 11) (x : UInt16) :
    (compressProd d x).toNat = (x.toNat * 2 ^ d + 1665) * 5160669 := by
  have hx := x.toNat_lt
  have hp := pow_le_2048 hd
  have ha : x.toNat * 2 ^ d ≤ 65535 * 2048 := Nat.mul_le_mul (by omega) hp
  have hDM : DIV_MUL = 5160669 := by decide
  have hQH : Q_HALF = 1665 := by decide
  simp only [compressProd, hDM, hQH, UInt64.toNat_mul, UInt64.toNat_add,
    UInt64.toNat_shiftLeft, UInt16.toNat_toUInt64, toNat_toUInt64_small hd, Nat.shiftLeft_eq]
  generalize x.toNat * 2 ^ d = a at *
  simp
  omega

theorem MASK_toNat {d : Nat} (hd : d ≤ 11) : (MASK d).toNat = 2 ^ d - 1 := by
  have hp := pow_le_2048 hd
  have h1 : (1 : Nat) ≤ 2 ^ d := Nat.one_le_two_pow
  simp [MASK, UInt16.toNat_sub, UInt16.toNat_shiftLeft, Nat.toUInt16, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : d < 16)]
  omega

/-- Barrett-style division error lemma: `⌊(a+1665)·⌊2^34/q⌋ / 2^34⌋ = ⌊(a+1664)/q⌋`. -/
theorem divmul_exact (a : Nat) (ha : a ≤ 3328 * 2048) :
    (a + 1665) * 5160669 / 2 ^ 34 = (a + 1664) / 3329 := by omega

theorem roundDiv_q (a : Nat) : Spec.roundDiv a Spec.q = (a + 1664) / 3329 := by
  unfold Spec.roundDiv Spec.q; omega

theorem compress_toNat (d : Nat) (hd : d ≤ 11) (x : UInt16) :
    (Rust.compress d x).toNat = (x.toNat * 2 ^ d + 1665) * 5160669 / 2 ^ 34 % 2 ^ d := by
  have hp := pow_le_2048 hd
  have hdvd : 2 ^ d ∣ 2 ^ 16 := Nat.pow_dvd_pow 2 (by omega)
  simp only [Rust.compress, trunc64to16, UInt16.toNat_and, MASK_toNat hd, UInt64.toNat_shiftRight,
    compressProd_toNat d hd, UInt64.toNat_toUInt16, UInt64.toNat_and]
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rw [show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show DIV_SHIFT.toUInt64.toNat % 64 = 34 from rfl]
  rw [Nat.mod_mod]; exact Nat.mod_mod_of_dvd _ hdvd

/-- **Theorem 1 (Compress_d exact equivalence).** -/
theorem compress_eq_spec (d : Nat) (hd : d ≤ 11) (x : UInt16)
    (hx : x.toNat < Spec.q) :
    (Rust.compress d x).toNat = Spec.compress d x.toNat := by
  have hp := pow_le_2048 hd
  have ha : x.toNat * 2 ^ d ≤ 3328 * 2048 :=
    Nat.mul_le_mul (by unfold Spec.q at hx; omega) hp
  rw [compress_toNat d hd, divmul_exact _ ha, Spec.compress, roundDiv_q, Nat.mul_comm (2 ^ d)]

/-- **Theorem 1 (no overflow).** For every `u16` input (not just canonical ones) and every
`d ≤ 11`, the `u64` intermediate `((x << d) + Q_HALF) * DIV_MUL` is exact (`< 2^64`). -/
theorem compress_no_overflow (d : Nat) (hd : d ≤ 11) (x : UInt16) :
    (x.toNat * 2 ^ d + 1665) * 5160669 < 2 ^ 64 ∧
    (compressProd d x).toNat = (x.toNat * 2 ^ d + 1665) * 5160669 := by
  have ha : x.toNat * 2 ^ d ≤ 65535 * 2048 := Nat.mul_le_mul (by have := x.toNat_lt; omega) (pow_le_2048 hd)
  exact ⟨by omega, compressProd_toNat d hd x⟩

theorem compress_lt (d : Nat) (hd : d ≤ 11) (x : UInt16) : (Rust.compress d x).toNat < 2 ^ d := by
  rw [compress_toNat d hd]; exact Nat.mod_lt _ (Nat.two_pow_pos d)

theorem compress_mlkem (d : Nat) (hd : d = 1 ∨ d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11) (x : UInt16)
    (hx : x.toNat < Spec.q) : (Rust.compress d x).toNat = Spec.compress d x.toNat :=
  compress_eq_spec d (by omega) x hx

/-! ## Theorem 2 — `Decompress_d` (compress.rs:48-53) -/

theorem POW2_HALF_toNat {d : Nat} (hd1 : 1 ≤ d) (hd : d ≤ 11) : (POW2_HALF d).toNat = 2 ^ (d - 1) := by
  have hp := pow_le_2048 (d := d - 1) (by omega)
  simp [POW2_HALF, UInt32.toNat_shiftLeft, Nat.toUInt32, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : d - 1 < 32)]
  generalize 2 ^ (d - 1) = h at *
  omega

theorem decompressSum_toNat (d : Nat) (hd1 : 1 ≤ d) (hd : d ≤ 11) (x : UInt16) :
    (decompressSum d x).toNat = x.toNat * 3329 + 2 ^ (d - 1) := by
  have hx := x.toNat_lt
  have hp := pow_le_2048 (d := d - 1) (by omega)
  simp only [decompressSum, UInt32.toNat_add, UInt32.toNat_mul, UInt16.toNat_toUInt32,
    POW2_HALF_toNat hd1 hd]
  rw [show QL.toNat = 3329 from rfl]
  generalize 2 ^ (d - 1) = h at *
  omega

theorem decompress_toNat (d : Nat) (hd1 : 1 ≤ d) (hd : d ≤ 11) (x : UInt16) :
    (Rust.decompress d x).toNat = (x.toNat * 3329 + 2 ^ (d - 1)) / 2 ^ d % 65536 := by
  simp only [Rust.decompress, trunc32to16, UInt32.toNat_toUInt16, UInt32.toNat_and,
    UInt32.toNat_shiftRight, decompressSum_toNat d hd1 hd]
  rw [show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.mod_mod]
  simp [Nat.toUInt32]
  rw [Nat.mod_eq_of_lt (by omega : d < 32)]

theorem spec_decompress_eq (d : Nat) (hd1 : 1 ≤ d) (y : Nat) :
    Spec.decompress d y = (y * 3329 + 2 ^ (d - 1)) / 2 ^ d := by
  have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  unfold Spec.decompress Spec.roundDiv Spec.q
  rw [h2, show 2 * (3329 * y) + 2 * 2 ^ (d - 1) = 2 * (y * 3329 + 2 ^ (d - 1)) by
    rw [Nat.mul_comm 3329 y, Nat.mul_add], Nat.mul_div_mul_left _ _ (by decide)]

theorem decompress_lt_q (d : Nat) (hd1 : 1 ≤ d) (hd : d ≤ 11) (y : Nat) (hy : y < 2 ^ d) :
    (y * 3329 + 2 ^ (d - 1)) / 2 ^ d < 3329 := by
  have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hp := pow_le_2048 (d := d - 1) (by omega)
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)]
  omega

/-- **Theorem 2 (Decompress_d exact equivalence & bounds).** -/
theorem decompress_eq_spec (d : Nat) (hd1 : 1 ≤ d) (hd : d ≤ 11) (y : UInt16)
    (hy : y.toNat < 2 ^ d) :
    (Rust.decompress d y).toNat = Spec.decompress d y.toNat ∧
    (Rust.decompress d y).toNat < Spec.q := by
  have hlt := decompress_lt_q d hd1 hd y.toNat hy
  rw [decompress_toNat d hd1 hd, Nat.mod_eq_of_lt (by omega), spec_decompress_eq d hd1]
  exact ⟨rfl, hlt⟩

/-- **Theorem 2 (no overflow).** For every `u16` input the `u32` intermediate
`x * QL + POW2_HALF` is exact (`< 2^32`). -/
theorem decompress_no_overflow (d : Nat) (hd1 : 1 ≤ d) (hd : d ≤ 11) (x : UInt16) :
    x.toNat * 3329 + 2 ^ (d - 1) < 2 ^ 32 ∧
    (decompressSum d x).toNat = x.toNat * 3329 + 2 ^ (d - 1) := by
  have hp := pow_le_2048 (d := d - 1) (by omega)
  exact ⟨by have := x.toNat_lt; omega, decompressSum_toNat d hd1 hd x⟩

/-! ## Theorem 3 — `ByteEncode_12` / `ByteDecode_12` + FIPS 203 §7.2 modulus check
(encoding.rs:91-143, pke.rs:222-255) -/

theorem smallReduce_toNat (x : UInt16) :
    (smallReduce x).toNat = if x.toNat < 3329 then x.toNat else x.toNat - 3329 := by
  unfold smallReduce
  by_cases h : x < Q
  · have h' : x.toNat < 3329 := by simpa [UInt16.lt_iff_toNat_lt, Q] using h
    rw [if_pos h]; simp [h']
  · have h' : ¬ x.toNat < 3329 := by simpa [UInt16.lt_iff_toNat_lt, Q] using h
    have hle : Q ≤ x := by simp [UInt16.le_iff_toNat_le, Q]; omega
    rw [if_neg h, UInt16.toNat_sub_of_le _ _ hle]; simp [h', Q]

theorem fromLeBytes3_toNat (b0 b1 b2 : UInt8) :
    (fromLeBytes3 b0 b1 b2).toNat = Spec.leValue3 b0.toNat b1.toNat b2.toNat := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt
  simp only [fromLeBytes3, BitVec.toNat_ofNat, Spec.leValue3]
  omega

theorem decodeCoeff_toNat (x : BitVec 128) (j : Nat) :
    (decodeCoeff x j).toNat =
      let v := x.toNat / 2 ^ (12 * j) % 4096
      if v < 3329 then v else v - 3329 := by
  simp only [decodeCoeff, smallReduce_toNat, UInt16.toNat_and, trunc128to16, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, UInt16.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  rw [show (0xFFFF#128).toNat = 2 ^ 16 - 1 from rfl, show mask12.toNat = 2 ^ 12 - 1 from rfl]
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 12 ∣ 2 ^ 16)]

/-- Rust `byte_decode::<U12>` = FIPS 203 `ByteDecode_12` (incl. the `mod q`), on every input. -/
theorem byteDecode12_eq_spec (b0 b1 b2 : UInt8) :
    ((byteDecode12 b0 b1 b2).1.toNat, (byteDecode12 b0 b1 b2).2.toNat) =
      Spec.byteDecode12 b0.toNat b1.toNat b2.toNat := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  simp only [byteDecode12, decodeCoeff_toNat, fromLeBytes3_toNat, Spec.byteDecode12, Spec.raw12,
    Spec.leValue3, Spec.q]
  generalize b0.toNat = x0 at *; generalize b1.toNat = x1 at *; generalize b2.toNat = x2 at *
  simp only [Prod.mk.injEq]
  constructor <;> split <;> omega

theorem leByte_toNat (x : BitVec 128) (i : Nat) : (leByte x i).toNat = x.toNat / 2 ^ (8 * i) % 256 := by
  simp [leByte, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem encodeWord_toNat (v0 v1 : UInt16) (h0 : v0.toNat < 4096) :
    ((0 : BitVec 128) ||| (BitVec.ofNat 128 v0.toNat <<< (12 * 0)) |||
      (BitVec.ofNat 128 v1.toNat <<< (12 * 1))).toNat = v0.toNat + 4096 * v1.toNat := by
  have h1 := v1.toNat_lt
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mul_zero, Nat.mul_one, Nat.shiftLeft_zero]
  have e0 : v0.toNat % 2 ^ 128 = v0.toNat := Nat.mod_eq_of_lt (by omega)
  have e1 : v1.toNat % 2 ^ 128 = v1.toNat := Nat.mod_eq_of_lt (by omega)
  have e2 : v1.toNat <<< 12 % 2 ^ 128 = v1.toNat <<< 12 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  rw [show (0 : BitVec 128).toNat = 0 from rfl, Nat.zero_or]
  simp only [e0, e1, e2]
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : v0.toNat < 2 ^ 12), Nat.shiftLeft_eq]
  omega

/-- Rust `byte_encode::<U12>` = FIPS 203 `ByteEncode_12` on 12-bit inputs. -/
theorem byteEncode12_eq_spec (v0 v1 : UInt16) (h0 : v0.toNat < 4096) :
    ((byteEncode12 v0 v1).1.toNat, (byteEncode12 v0 v1).2.1.toNat, (byteEncode12 v0 v1).2.2.toNat) =
      Spec.byteEncode12 v0.toNat v1.toNat := by
  simp only [byteEncode12, leByte_toNat, encodeWord_toNat v0 v1 h0, Spec.byteEncode12]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]

/-- A 3-byte group is canonical iff both raw 12-bit fields are `< q`. -/
def canonical3 (b0 b1 b2 : UInt8) : Prop :=
  (Spec.raw12 b0.toNat b1.toNat b2.toNat).1 < Spec.q ∧ (Spec.raw12 b0.toNat b1.toNat b2.toNat).2 < Spec.q

theorem u8triple_eq_iff (x y : UInt8 × UInt8 × UInt8) :
    x = y ↔ x.1.toNat = y.1.toNat ∧ x.2.1.toNat = y.2.1.toNat ∧ x.2.2.toNat = y.2.2.toNat := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨d, e, f⟩ := y
  simp [← UInt8.toNat_inj]

theorem u16pair_eq_iff (x y : UInt16 × UInt16) :
    x = y ↔ x.1.toNat = y.1.toNat ∧ x.2.toNat = y.2.toNat := by
  obtain ⟨a, b⟩ := x; obtain ⟨d, e⟩ := y
  simp [← UInt16.toNat_inj]

theorem byteDecode12_lt (b0 b1 b2 : UInt8) :
    (byteDecode12 b0 b1 b2).1.toNat < Spec.q ∧ (byteDecode12 b0 b1 b2).2.toNat < Spec.q := by
  have h := byteDecode12_eq_spec b0 b1 b2
  simp only [Spec.byteDecode12, Prod.mk.injEq] at h
  rw [h.1, h.2]; exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

/-- **Theorem 3a (roundtrip).** `Decode ∘ Encode = id` on canonical pairs. -/
theorem decode_encode (a b : UInt16) (ha : a.toNat < Spec.q) (hb : b.toNat < Spec.q) :
    byteDecode12 (byteEncode12 a b).1 (byteEncode12 a b).2.1 (byteEncode12 a b).2.2 = (a, b) := by
  have he := byteEncode12_eq_spec a b (by unfold Spec.q at ha; omega)
  have hd := byteDecode12_eq_spec (byteEncode12 a b).1 (byteEncode12 a b).2.1 (byteEncode12 a b).2.2
  simp only [Spec.byteEncode12, Prod.mk.injEq] at he
  rw [he.1, he.2.1, he.2.2] at hd
  unfold Spec.q at ha hb
  have hn : ∀ n : Nat, n < 2 ^ 24 → n % 256 + 256 * (n / 256 % 256) + 65536 * (n / 65536 % 256) = n := by
    intro n hn; omega
  simp only [Spec.byteDecode12, Spec.raw12, Spec.leValue3, Spec.q, Prod.mk.injEq,
    hn _ (by omega : a.toNat + 4096 * b.toNat < 2 ^ 24)] at hd
  rw [u16pair_eq_iff, hd.1, hd.2]
  constructor <;> simp <;> omega

/-- **Theorem 3b (modulus check exactness).** The Rust re-encode check on one group passes
iff both 12-bit fields are canonical (`< q`). -/
theorem encode_decode_iff (b0 b1 b2 : UInt8) :
    byteEncode12 (byteDecode12 b0 b1 b2).1 (byteDecode12 b0 b1 b2).2 = (b0, b1, b2) ↔
      canonical3 b0 b1 b2 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  have hd := byteDecode12_eq_spec b0 b1 b2
  have hlt := byteDecode12_lt b0 b1 b2
  have he := byteEncode12_eq_spec (byteDecode12 b0 b1 b2).1 (byteDecode12 b0 b1 b2).2
    (by unfold Spec.q at hlt; omega)
  simp only [Spec.byteDecode12, Prod.mk.injEq] at hd
  simp only [Spec.byteEncode12, Prod.mk.injEq] at he
  rw [u8triple_eq_iff, he.1, he.2.1, he.2.2, hd.1, hd.2]
  simp only [canonical3, Spec.raw12, Spec.leValue3, Spec.q]
  generalize b0.toNat = x0 at *; generalize b1.toNat = x1 at *; generalize b2.toNat = x2 at *
  omega

/-- **Theorem 3c (strict rejection).** Every non-canonical group fails the check. -/
theorem encode_decode_rejects (b0 b1 b2 : UInt8)
    (h : (Spec.raw12 b0.toNat b1.toNat b2.toNat).1 ≥ Spec.q ∨
         (Spec.raw12 b0.toNat b1.toNat b2.toNat).2 ≥ Spec.q) :
    byteEncode12 (byteDecode12 b0 b1 b2).1 (byteDecode12 b0 b1 b2).2 ≠ (b0, b1, b2) := by
  rw [Ne, encode_decode_iff, canonical3]; omega

/-- **Theorem 3d (bijection).** `byteEncode12` is a bijection from canonical pairs onto the
canonical 3-byte groups, with inverse `byteDecode12`. -/
theorem encode_bijection :
    (∀ a b : UInt16, a.toNat < Spec.q → b.toNat < Spec.q →
        canonical3 (byteEncode12 a b).1 (byteEncode12 a b).2.1 (byteEncode12 a b).2.2) ∧
    (∀ a b a' b' : UInt16, a.toNat < Spec.q → b.toNat < Spec.q → a'.toNat < Spec.q →
        b'.toNat < Spec.q → byteEncode12 a b = byteEncode12 a' b' → a = a' ∧ b = b') ∧
    (∀ b0 b1 b2 : UInt8, canonical3 b0 b1 b2 →
        ∃ a b : UInt16, a.toNat < Spec.q ∧ b.toNat < Spec.q ∧ byteEncode12 a b = (b0, b1, b2)) := by
  refine ⟨fun a b ha hb => ?_, fun a b a' b' ha hb ha' hb' h => ?_, fun b0 b1 b2 hc => ?_⟩
  · rw [← encode_decode_iff, decode_encode a b ha hb]
  · have h1 := decode_encode a b ha hb
    have h2 := decode_encode a' b' ha' hb'
    rw [h] at h1; rw [h1] at h2; exact Prod.mk.inj h2
  · exact ⟨_, _, (byteDecode12_lt b0 b1 b2).1, (byteDecode12_lt b0 b1 b2).2,
      (encode_decode_iff b0 b1 b2).mpr hc⟩

theorem map_eq_self_iff {α : Type} (f : α → α) (l : List α) :
    l.map f = l ↔ ∀ x ∈ l, f x = x := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- **Theorem 3e (`EncryptionKey::from_bytes` modulus check, whole `t_hat`).**
The Rust check accepts iff *every* 3-byte group is canonical. -/
theorem ekCheck_iff (groups : List (UInt8 × UInt8 × UInt8)) :
    ekCheck groups = true ↔ ∀ g ∈ groups, canonical3 g.1 g.2.1 g.2.2 := by
  unfold ekCheck
  rw [beq_iff_eq, map_eq_self_iff]
  refine forall_congr' fun g => imp_congr_right fun _ => ?_
  obtain ⟨b0, b1, b2⟩ := g
  exact encode_decode_iff b0 b1 b2

/-- FIPS 203 §7.2 spec-level modulus check is also exactly canonicity, so Rust = spec. -/
theorem spec_modulusCheck_iff (b0 b1 b2 : UInt8) :
    Spec.modulusCheck b0.toNat b1.toNat b2.toNat = true ↔ canonical3 b0 b1 b2 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  simp only [Spec.modulusCheck, Spec.byteDecode12, Spec.byteEncode12, canonical3, Spec.raw12,
    Spec.leValue3, Spec.q, beq_iff_eq, Prod.mk.injEq]
  generalize b0.toNat = x0 at *; generalize b1.toNat = x1 at *; generalize b2.toNat = x2 at *
  omega

/-! ## Theorem 4 — `module-lattice` field arithmetic (algebra.rs:69-163) -/

/-- `small_reduce`'s `u16` subtraction never underflows, for every `u16` input. -/
theorem smallReduce_no_underflow (x : UInt16) : (if x < Q then 0 else Q).toNat ≤ x.toNat := by
  split
  · simp
  · rename_i h; simp [UInt16.lt_iff_toNat_lt] at h; exact h

theorem smallReduce_canonical (x : UInt16) (hx : x.toNat < 2 * Spec.q) :
    (smallReduce x).toNat = x.toNat % Spec.q := by
  rw [smallReduce_toNat]; unfold Spec.q at *; split <;> omega

theorem barrett_consts : BARRETT_SHIFT = 24 ∧ BARRETT_MULTIPLIER = 5039 := by decide

theorem barrettReduce_toNat (x : UInt32) :
    (barrettReduce x).toNat =
      let r := (x.toNat - x.toNat * 5039 / 2 ^ 24 * 3329) % 65536
      if r < 3329 then r else r - 3329 := by
  have hx := x.toNat_lt
  obtain ⟨h1, h2⟩ := barrett_consts
  have hq : x.toNat * 5039 / 2 ^ 24 * 3329 ≤ x.toNat := by omega
  have hprod : (x.toUInt64 * BARRETT_MULTIPLIER).toNat = x.toNat * 5039 := by
    rw [h2, UInt64.toNat_mul, UInt32.toNat_toUInt64]; simp; omega
  have hquo : ((x.toUInt64 * BARRETT_MULTIPLIER) >>> BARRETT_SHIFT.toUInt64).toNat =
      x.toNat * 5039 / 2 ^ 24 := by
    rw [UInt64.toNat_shiftRight, hprod, h1, Nat.shiftRight_eq_div_pow]; rfl
  have hqq : (((x.toUInt64 * BARRETT_MULTIPLIER) >>> BARRETT_SHIFT.toUInt64) * QLL).toNat =
      x.toNat * 5039 / 2 ^ 24 * 3329 := by
    rw [UInt64.toNat_mul, hquo, show QLL.toNat = 3329 from rfl]; omega
  have hle : ((x.toUInt64 * BARRETT_MULTIPLIER) >>> BARRETT_SHIFT.toUInt64) * QLL ≤ x.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, hqq, UInt32.toNat_toUInt64]; exact hq
  simp only [barrettReduce, smallReduce_toNat, trunc64to16, UInt64.toNat_toUInt16, UInt64.toNat_and,
    UInt64.toNat_sub_of_le _ _ hle, hqq, UInt32.toNat_toUInt64]
  rw [show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- Largest input for which module-lattice `barrett_reduce` is exact. -/
def barrettMaxExact : Nat := 23419514

set_option maxRecDepth 8192 in
/-- **Theorem 4a (module-lattice `barrett_reduce`).** Exact `x mod q` for all `x ≤ 23419514`,
which includes every product of two canonical field elements (`≤ 3328² = 11075584`), and the
`u64` intermediate `x * BARRETT_MULTIPLIER` never overflows for *any* `u32` input. -/
theorem barrettReduce_correct (x : UInt32) (hx : x.toNat ≤ barrettMaxExact) :
    (barrettReduce x).toNat = x.toNat % Spec.q := by
  rw [barrettReduce_toNat]; unfold barrettMaxExact at hx; unfold Spec.q
  have hk : x.toNat * 5039 / 2 ^ 24 * 16777216 ≤ x.toNat * 5039 ∧
      x.toNat * 5039 < (x.toNat * 5039 / 2 ^ 24 + 1) * 16777216 := by omega
  generalize x.toNat * 5039 / 2 ^ 24 = k at *
  have key : k * 3329 ≤ x.toNat ∧ x.toNat - k * 3329 < 6658 := by
    rcases Nat.lt_or_ge k 7033 with h | h <;> omega
  rw [Nat.mul_comm k 3329] at key ⊢
  rw [← Nat.sub_mul_mod key.1]
  have hr := key.2
  generalize x.toNat - k * 3329 = r at *
  simp only; split <;> omega

theorem barrettReduce_no_overflow (x : UInt32) :
    x.toNat * 5039 < 2 ^ 64 ∧ x.toNat * 5039 / 2 ^ 24 * 3329 ≤ x.toNat := by
  have := x.toNat_lt; omega

/-- Counterexample (precondition is tight): at `x = 23419515` the remainder is `2q` and
`small_reduce` returns `q` (non-canonical). Not reachable from `ml-kem` (see README). -/
theorem barrettReduce_boundary_counterexample :
    (barrettReduce 23419515).toNat = 3329 ∧ 23419515 % Spec.q = 0 := by decide

/-- `Elem::neg/add/sub/mul` on canonical inputs: canonical, exact, no `u16`/`u32` overflow. -/
theorem elem_ops_correct (a b : UInt16) (ha : a.toNat < Spec.q) (hb : b.toNat < Spec.q) :
    (elemAdd a b).toNat = (a.toNat + b.toNat) % Spec.q ∧
    (elemSub a b).toNat = (a.toNat + Spec.q - b.toNat) % Spec.q ∧
    (elemNeg a).toNat = (Spec.q - a.toNat) % Spec.q ∧
    (elemMul a b).toNat = (a.toNat * b.toNat) % Spec.q ∧
    -- no-overflow side conditions of the Rust `+`, `-`, `*` (debug-mode panics):
    a.toNat + b.toNat < 2 ^ 16 ∧ a.toNat + Spec.q < 2 ^ 16 ∧ b.toNat ≤ a.toNat + Spec.q ∧
    a.toNat ≤ Spec.q ∧ a.toNat * b.toNat < 2 ^ 32 := by
  unfold Spec.q at *
  have hab : a.toNat * b.toNat ≤ 3328 * 3328 := Nat.mul_le_mul (by omega) (by omega)
  have hadd : (a + b).toNat = a.toNat + b.toNat := by rw [UInt16.toNat_add]; omega
  have hsub1 : (a + Q).toNat = a.toNat + 3329 := by rw [UInt16.toNat_add]; simp [Q]; omega
  have hle : b ≤ a + Q := by rw [UInt16.le_iff_toNat_le, hsub1]; omega
  have hneg : a ≤ Q := by rw [UInt16.le_iff_toNat_le]; simp [Q]; omega
  have hmul : (a.toUInt32 * b.toUInt32).toNat = a.toNat * b.toNat := by
    rw [UInt32.toNat_mul, UInt16.toNat_toUInt32, UInt16.toNat_toUInt32]; omega
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega⟩
  · rw [elemAdd, smallReduce_canonical _ (by rw [hadd]; unfold Spec.q; omega), hadd]; rfl
  · rw [elemSub, smallReduce_canonical _ (by rw [UInt16.toNat_sub_of_le _ _ hle, hsub1]; unfold Spec.q; omega),
      UInt16.toNat_sub_of_le _ _ hle, hsub1]; rfl
  · rw [elemNeg, smallReduce_canonical _ (by rw [UInt16.toNat_sub_of_le _ _ hneg]; simp [Q]; unfold Spec.q; omega),
      UInt16.toNat_sub_of_le _ _ hneg]; simp [Q, Spec.q]
  · rw [elemMul, barrettReduce_correct _ (by rw [hmul]; unfold barrettMaxExact; omega), hmul]; rfl

/-! ## Theorem 5 — signed Montgomery / Barrett arithmetic (ml-kem/src/algebra/montgomery.rs) -/

/-- i16 range predicate. -/
def isI16 (v : Int) : Prop := -32768 ≤ v ∧ v < 32768
/-- i32 range predicate. -/
def isI32 (v : Int) : Prop := -2147483648 ≤ v ∧ v < 2147483648

/-- `wrap16` is exactly Lean's two's-complement `BitVec 16` interpretation. -/
theorem wrap16_eq_bitvec (v : Int) : wrap16 v = (BitVec.ofInt 16 v).toInt := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; unfold wrap16
  split <;> omega

theorem wrap16_of_isI16 {v : Int} (h : isI16 v) : wrap16 v = v := by
  unfold wrap16 isI16 at *; omega

theorem wrap16_isI16 (v : Int) : isI16 (wrap16 v) := by unfold wrap16 isI16; omega

theorem wrap16_congr (v : Int) : 65536 ∣ wrap16 v - v := by unfold wrap16; omega

/-- **Theorem 5a (`montgomery_reduce`).** For `|a| < q·2^15`: no `i32` overflow, result in
`(-q, q)`, and `r · 2^16 ≡ a (mod q)` — in fact `a = r·2^16 + t·q` exactly. -/
theorem montgomeryReduce_correct (a : Int) (ha : -(3329 * 2 ^ 15) < a ∧ a < 3329 * 2 ^ 15) :
    let t := wrap16 (wrap16 a * QINV)
    isI32 (t * QI) ∧ isI32 (a - t * QI) ∧
    -3329 < montgomeryReduce a ∧ montgomeryReduce a < 3329 ∧
    a = montgomeryReduce a * 2 ^ 16 + t * QI := by
  intro t
  have ht : isI16 t := wrap16_isI16 _
  have hcong : 65536 ∣ a - t * QI := by
    -- t ≡ a * QINV (mod 2^16) and QINV * q ≡ 1 (mod 2^16)
    have h1 : 65536 ∣ t - wrap16 a * (-3327) := wrap16_congr _
    have h2 := wrap16_congr a
    unfold QI
    generalize wrap16 a = wa at *
    generalize t = t' at *
    omega
  unfold isI16 at ht
  have hdiv : (a - t * QI) / 2 ^ 16 * 2 ^ 16 = a - t * QI := by
    exact Int.ediv_mul_cancel hcong
  have hr : montgomeryReduce a = (a - t * QI) / 2 ^ 16 := by
    show wrap16 ((a - t * QI) / 2 ^ 16) = _
    apply wrap16_of_isI16; unfold isI16 QI at *; omega
  unfold isI32; rw [hr]; unfold QI at *; omega

theorem mulhi_eq {a b : Int} (h : isI32 (a * b)) : mulhi a b = (a * b) / 2 ^ 16 := by
  unfold mulhi; apply wrap16_of_isI16; unfold isI16 isI32 at *; omega

theorem wrap16_mul_wrap16 (a c : Int) : wrap16 (a * wrap16 c) = wrap16 (a * c) := by
  have h : 65536 ∣ wrap16 c - c := wrap16_congr c
  have h2 : 65536 ∣ a * wrap16 c - a * c := by
    rw [← Int.mul_sub]; exact Int.dvd_trans h (Int.dvd_mul_left a _)
  unfold wrap16 at *; omega

theorem abs_mul_le {a b : Int} {A B : Nat} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) :
    (a * b).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

/-- **Theorem 5b (`fqmul_const`).** For any `i16` `a` and any centred constant `b`
(`|b| ≤ (q-1)/2`, which holds for every `ZETAS`, `GAMMAS_R2`, `R2`, `INV_NTT_SCALE` entry since
they are produced by `centered`), `fqmul_const a b (qinv_multiple b) = montgomery_reduce (a*b)`,
hence lies in `(-q, q)` and is `≡ a·b·2^-16 (mod q)`; no `i32`/`i16` overflow. -/
theorem fqmulConst_correct (a b : Int) (ha : isI16 a) (hb : -1664 ≤ b ∧ b ≤ 1664) :
    fqmulConst a b (qinvMultiple b) = montgomeryReduce (a * b) ∧
    -3329 < fqmulConst a b (qinvMultiple b) ∧ fqmulConst a b (qinvMultiple b) < 3329 ∧
    isI32 (a * b) ∧ isI32 (wrap16 (a * qinvMultiple b) * QI) := by
  have hab : (a * b).natAbs ≤ 32768 * 1664 :=
    abs_mul_le (by unfold isI16 at ha; omega) (by omega)
  have hab' : -(32768 * 1664 : Int) ≤ a * b ∧ a * b ≤ 32768 * 1664 := by omega
  -- the i16 product `a.wrapping_mul(b_qinv)` = `t` of montgomery_reduce(a*b)
  have ht : wrap16 (a * qinvMultiple b) = wrap16 (wrap16 (a * b) * QINV) := by
    unfold qinvMultiple
    rw [wrap16_mul_wrap16, Int.mul_comm (wrap16 (a * b)), wrap16_mul_wrap16]
    -- now `wrap16 (a * (b * QINV)) = wrap16 (QINV * (a * b))`
    congr 1; rw [Int.mul_comm QINV, Int.mul_assoc]
  obtain ⟨h1, h2, h3, h4, h5⟩ := montgomeryReduce_correct (a * b) (by omega)
  have htI : isI16 (wrap16 (a * qinvMultiple b)) := wrap16_isI16 _
  have hfq : fqmulConst a b (qinvMultiple b) = montgomeryReduce (a * b) := by
    unfold fqmulConst
    rw [mulhi_eq (by unfold isI32; omega), mulhi_eq (by unfold isI16 isI32 QI at *; omega), ht]
    generalize wrap16 (wrap16 (a * b) * QINV) = t at *
    generalize montgomeryReduce (a * b) = r at *
    generalize a * b = p at *
    unfold QI at *; omega
  refine ⟨hfq, by omega, by omega, by unfold isI32; omega, ?_⟩
  rw [ht]; exact h1

/-- **Theorem 5c (`barrett_reduce`, i16).** For *every* `i16` input: result in
`[-(q-1)/2, (q-1)/2]`, `≡ a (mod q)`, and the non-wrapping `i16` add and `i32` product
inside `mulhi` do not overflow (the explicitly-wrapping ops are exact as well). -/
theorem barrettReduce16_correct (a : Int) (ha : isI16 a) :
    -1664 ≤ barrettReduce16 a ∧ barrettReduce16 a ≤ 1664 ∧
    (barrettReduce16 a - a) % 3329 = 0 ∧
    isI32 (a * V) ∧ isI16 (mulhi a V + 2 ^ 9) := by
  have hV : V = 20159 := by decide
  unfold isI16 at ha
  have hm : mulhi a V = a * 20159 / 2 ^ 16 := by rw [mulhi_eq (by rw [hV]; unfold isI32; omega), hV]
  have key : -1664 ≤ a - (a * 20159 / 2 ^ 16 + 2 ^ 9) / 2 ^ 10 * 3329 ∧
      a - (a * 20159 / 2 ^ 16 + 2 ^ 9) / 2 ^ 10 * 3329 ≤ 1664 := by omega
  have hb : barrettReduce16 a = a - (a * 20159 / 2 ^ 16 + 2 ^ 9) / 2 ^ 10 * 3329 := by
    unfold barrettReduce16; simp only [hm]; unfold QI
    generalize (a * 20159 / 2 ^ 16 + 2 ^ 9) / 2 ^ 10 = t at *
    unfold wrap16 at *; omega
  rw [hb, hm, hV]; unfold isI16 isI32; omega

/-- `(f >> 15) & Q` for the two possible masks. -/
theorem and16_mask : and16 (-1) QI = 3329 ∧ and16 0 QI = 0 := by decide

/-- **Theorem 5d (`canonicalize`).** For `f ∈ [-q, q)`: output in `[0, q)` and `≡ f (mod q)`. -/
theorem canonicalize_correct (f : Int) (hf : -3329 ≤ f ∧ f < 3329) :
    canonicalize f < Spec.q ∧ ((canonicalize f : Int) - f) % 3329 = 0 := by
  unfold canonicalize Spec.q
  obtain ⟨hm1, hm0⟩ := and16_mask
  by_cases hneg : f < 0
  · have : f / 2 ^ 15 = -1 := by omega
    simp only [this, hm1]; omega
  · have : f / 2 ^ 15 = 0 := by omega
    simp only [this, hm0]; omega

theorem signed_of_canonical (x : UInt16) (hx : x.toNat < Spec.q) : signed x = x.toNat := by
  unfold signed; apply wrap16_of_isI16; unfold isI16 Spec.q at *; omega

/-- **Theorem 5e (`add` / `sub` lanes).** Canonical inputs ⇒ exact `(a ± b) mod q`. -/
theorem mAdd_mSub_correct (a b : UInt16) (ha : a.toNat < Spec.q) (hb : b.toNat < Spec.q) :
    mAdd a b = (a.toNat + b.toNat) % Spec.q ∧ mSub a b = (a.toNat + Spec.q - b.toNat) % Spec.q := by
  have h1 := canonicalize_correct (signed a + signed b - QI)
  have h2 := canonicalize_correct (signed a - signed b)
  rw [signed_of_canonical a ha, signed_of_canonical b hb] at h1 h2
  unfold Spec.q QI at *
  obtain ⟨h1a, h1b⟩ := h1 (by omega)
  obtain ⟨h2a, h2b⟩ := h2 (by omega)
  unfold mAdd mSub; rw [signed_of_canonical a ha, signed_of_canonical b hb]; unfold QI
  omega

/-- **Theorem 5f (`multiply_accumulate`, K ≤ 4).** With canonical `a` and `|b| < q`, every
`i32` partial sum stays strictly inside `±q·2^15` (hence no `i32` overflow and the
`montgomery_reduce` precondition holds). -/
theorem accPartials_bound (ts : List (Int × Int × Int × Int)) (hK : ts.length ≤ 4)
    (hts : ∀ t ∈ ts, (0 ≤ t.1 ∧ t.1 < 3329) ∧ (-3329 < t.2.1 ∧ t.2.1 < 3329) ∧
      (0 ≤ t.2.2.1 ∧ t.2.2.1 < 3329) ∧ (-3329 < t.2.2.2 ∧ t.2.2.2 < 3329)) :
    ∀ s ∈ accPartials ts 0, -(3329 * 2 ^ 15) < s ∧ s < 3329 * 2 ^ 15 := by
  suffices H : ∀ (ts : List (Int × Int × Int × Int)) (acc : Int),
      (∀ t ∈ ts, (0 ≤ t.1 ∧ t.1 < 3329) ∧ (-3329 < t.2.1 ∧ t.2.1 < 3329) ∧
        (0 ≤ t.2.2.1 ∧ t.2.2.1 < 3329) ∧ (-3329 < t.2.2.2 ∧ t.2.2.2 < 3329)) →
      ∀ s ∈ accPartials ts acc, acc.natAbs + ts.length * (2 * 3328 * 3328) ≥ s.natAbs by
    intro s hs
    have := H ts 0 hts s hs
    have : ts.length * (2 * 3328 * 3328) ≤ 4 * (2 * 3328 * 3328) := Nat.mul_le_mul_right _ hK
    omega
  intro ts
  induction ts with
  | nil => intro acc _ s hs; simp [accPartials] at hs; subst hs; omega
  | cons t ts ih =>
    intro acc h s hs
    obtain ⟨a0, b0, a1, b1⟩ := t
    have ht := h _ List.mem_cons_self
    simp only at ht
    have p0 : (a0 * b0).natAbs ≤ 3328 * 3328 := abs_mul_le (by omega) (by omega)
    have p1 : (a1 * b1).natAbs ≤ 3328 * 3328 := abs_mul_le (by omega) (by omega)
    simp only [accPartials, List.mem_cons] at hs
    rcases hs with hs | hs
    · subst hs; simp only [List.length_cons]; omega
    · have := ih (acc + (a0 * b0 + a1 * b1)) (fun t ht' => h t (List.mem_cons_of_mem _ ht')) s hs
      simp only [List.length_cons]; rw [Nat.add_mul]; omega

/-- NTT forward butterfly (montgomery.rs:166-178): if both lanes are `< k·q` in magnitude
(`k ≤ 7`) then `a ± fqmul_const(b, ζ)` is `< (k+1)·q`, so after 7 layers values are `< 8q < 2^15`
(no `i16` overflow), matching the comment at montgomery.rs:164. -/
theorem ntt_butterfly_bound (k : Nat) (hk : k ≤ 7) (a b zeta : Int)
    (ha : -(k * 3329 : Int) < a ∧ a < k * 3329) (hb : -(k * 3329 : Int) < b ∧ b < k * 3329)
    (hz : -1664 ≤ zeta ∧ zeta ≤ 1664) :
    let t := fqmulConst b zeta (qinvMultiple zeta)
    (-((k + 1) * 3329 : Int) < a - t ∧ a - t < (k + 1) * 3329) ∧
    (-((k + 1) * 3329 : Int) < a + t ∧ a + t < (k + 1) * 3329) ∧
    isI16 (a - t) ∧ isI16 (a + t) := by
  intro t
  have hk' : (k : Int) ≤ 7 := by omega
  obtain ⟨_, h1, h2, _, _⟩ := fqmulConst_correct b zeta (by unfold isI16; omega) hz
  unfold isI16; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- NTT inverse butterfly (montgomery.rs:201-213): for `|a|, |b| < q`, the `i16` sums don't
overflow, `barrett_reduce(a + b) ∈ [-(q-1)/2, (q-1)/2]` and `fqmul_const(b - a, ζ) ∈ (-q, q)`,
so the invariant "values stay below `q` in absolute value" is preserved. -/
theorem invntt_butterfly_bound (a b zeta : Int)
    (ha : -3329 < a ∧ a < 3329) (hb : -3329 < b ∧ b < 3329) (hz : -1664 ≤ zeta ∧ zeta ≤ 1664) :
    isI16 (a + b) ∧ isI16 (b - a) ∧
    (-3329 < barrettReduce16 (a + b) ∧ barrettReduce16 (a + b) < 3329) ∧
    (-3329 < fqmulConst (b - a) zeta (qinvMultiple zeta) ∧
      fqmulConst (b - a) zeta (qinvMultiple zeta) < 3329) := by
  have hs : isI16 (a + b) := by unfold isI16; omega
  have hd : isI16 (b - a) := by unfold isI16; omega
  obtain ⟨h1, h2, _⟩ := barrettReduce16_correct (a + b) hs
  obtain ⟨_, h3, h4, _⟩ := fqmulConst_correct (b - a) zeta hd hz
  exact ⟨hs, hd, ⟨by omega, by omega⟩, ⟨h3, h4⟩⟩

end Proofs

/-! ## Axiom audit (every main theorem) -/

-- Theorem 1
#print axioms Proofs.compress_eq_spec
#print axioms Proofs.compress_mlkem
#print axioms Proofs.compress_no_overflow
-- Theorem 2
#print axioms Proofs.decompress_eq_spec
#print axioms Proofs.decompress_no_overflow
-- Theorem 3
#print axioms Proofs.byteDecode12_eq_spec
#print axioms Proofs.byteEncode12_eq_spec
#print axioms Proofs.decode_encode
#print axioms Proofs.encode_decode_iff
#print axioms Proofs.encode_decode_rejects
#print axioms Proofs.encode_bijection
#print axioms Proofs.ekCheck_iff
#print axioms Proofs.spec_modulusCheck_iff
-- Theorem 4
#print axioms Proofs.smallReduce_canonical
#print axioms Proofs.smallReduce_no_underflow
#print axioms Proofs.barrettReduce_correct
#print axioms Proofs.barrettReduce_no_overflow
#print axioms Proofs.barrettReduce_boundary_counterexample
#print axioms Proofs.elem_ops_correct
-- Theorem 5
#print axioms Proofs.wrap16_eq_bitvec
#print axioms Proofs.montgomeryReduce_correct
#print axioms Proofs.fqmulConst_correct
#print axioms Proofs.barrettReduce16_correct
#print axioms Proofs.canonicalize_correct
#print axioms Proofs.mAdd_mSub_correct
#print axioms Proofs.accPartials_bound
#print axioms Proofs.ntt_butterfly_bound
#print axioms Proofs.invntt_butterfly_bound
