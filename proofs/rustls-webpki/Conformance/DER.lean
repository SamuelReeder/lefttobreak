import Std

namespace WebPKI.DER

abbrev Byte := Fin 256

-- Number of long-form payload bytes. The inverse is used only below 2^32.
def width (n : Nat) : Nat :=
  if n < 128 then 0 else if n < 256 then 1 else if n < 65536 then 2
  else if n < 16777216 then 3 else 4

def digits : Nat → Nat → List Byte
  | 0, _ => []
  | k+1, n => Fin.ofNat 256 (n / 256^k) :: digits k (n % 256^k)

def encode (n : Nat) : List Byte :=
  if n < 128 then [Fin.ofNat 256 n]
  else Fin.ofNat 256 (128 + width n) :: digits (width n) n

def readDigits : Nat → List Byte → Option (Nat × List Byte)
  | 0, xs => some (0, xs)
  | _+1, [] => none
  | k+1, b :: xs => do
    let (lo, rest) ← readDigits k xs
    return (b.val * 256^k + lo, rest)

def minimum : Nat → Nat
  | 1 => 128
  | k => 256^(k-1)

def decode : List Byte → Option (Nat × List Byte)
  | [] => none
  | b :: xs =>
    if b.val < 128 then some (b.val, xs)
    else if 129 ≤ b.val ∧ b.val ≤ 132 then do
      let k := b.val - 128
      let (n, rest) ← readDigits k xs
      if n < minimum k then none else some (n, rest)
    else none

private theorem digits_roundtrip (k n : Nat) (xs : List Byte) (h : n < 256^k) :
    readDigits k (digits k n ++ xs) = some (n, xs) := by
  induction k generalizing n with
  | zero => simp_all [digits, readDigits]
  | succ k ih =>
    have pos : 0 < 256^k := Nat.pow_pos (by decide)
    have small : n / 256^k < 256 := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [Nat.pow_succ, Nat.mul_comm] using h)
    simp [digits, readDigits, ih _ (Nat.mod_lt _ pos), Fin.ofNat, Nat.mod_eq_of_lt small,
      Nat.mul_comm, Nat.div_add_mod]

private theorem readDigits_sound (k : Nat) (xs rest : List Byte) (n : Nat)
    (h : readDigits k xs = some (n,rest)) : n < 256^k ∧ xs = digits k n ++ rest := by
  induction k generalizing xs n with
  | zero =>
    simp [readDigits] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [digits]
  | succ k ih =>
    cases xs with
    | nil => simp [readDigits] at h
    | cons b xs =>
      cases e : readDigits k xs with
      | none => simp [readDigits, e] at h
      | some pair =>
        obtain ⟨lo,tail⟩ := pair
        simp [readDigits, e] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨lt, eq⟩ := ih _ _ e
        have pos : 0 < 256^k := Nat.pow_pos (by decide)
        constructor
        · calc
            b.val * 256^k + lo < (b.val+1) * 256^k := by rw [Nat.succ_mul]; omega
            _ ≤ 256^(k+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ b.isLt
        · simp [digits, Nat.add_comm (b.val * 256^k), Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, eq]

private theorem longWidth (k n : Nat) (hk : 1 ≤ k ∧ k ≤ 4)
    (hn : minimum k ≤ n) (lt : n < 256^k) :
    128 ≤ n ∧ width n = k ∧ n < 4294967296 := by
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [minimum] at hn lt <;>
    unfold width <;> (repeat' split) <;> omega

theorem decode_encode (n : Nat) (xs : List Byte) (bound : n < 4294967296) :
    decode (encode n ++ xs) = some (n,xs) := by
  by_cases short : n < 128
  · have hb : n < 256 := by omega
    simp [encode, short, decode, Fin.ofNat, Nat.mod_eq_of_lt hb]
  · have facts : 1 ≤ width n ∧ width n ≤ 4 ∧ minimum (width n) ≤ n ∧ n < 256^(width n) := by
      unfold width
      (repeat' split) <;> simp_all [minimum] <;> omega
    obtain ⟨lo,hi,mn,mx⟩ := facts
    have hbyte : 128 + width n < 256 := by omega
    simp [encode, short, decode, Fin.ofNat, Nat.mod_eq_of_lt hbyte,
      show ¬ 128 + width n < 128 by omega, show 129 ≤ 128 + width n by omega,
      show 128 + width n ≤ 132 by omega, digits_roundtrip _ _ _ mx, Nat.not_lt.mpr mn]

theorem encode_decode (xs rest : List Byte) (n : Nat) (h : decode xs = some (n,rest)) :
    n < 4294967296 ∧ xs = encode n ++ rest := by
  cases xs with
  | nil => simp [decode] at h
  | cons b xs =>
    by_cases short : b.val < 128
    · simp [decode, short] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨by omega, by simp [encode, short]⟩
    · by_cases tag : 129 ≤ b.val ∧ b.val ≤ 132
      · cases e : readDigits (b.val - 128) xs with
        | none => simp [decode, short, tag, e] at h
        | some pair =>
          obtain ⟨v,tail⟩ := pair
          by_cases small : v < minimum (b.val - 128)
          · simp [decode, short, tag, e, small] at h
          · simp [decode, short, tag, e, small] at h
            obtain ⟨rfl,rfl⟩ := h
            obtain ⟨lt,eq⟩ := readDigits_sound _ _ _ _ e
            obtain ⟨large,w,bound⟩ := longWidth _ _ (by omega) (by omega) lt
            exact ⟨bound, by simp [encode, Nat.not_lt.mpr large, w, show 128 + (b.val - 128) = b.val by omega, eq]⟩
      · simp [decode, short, tag] at h

theorem nonminimalRejected (b : Byte) (xs rest : List Byte) (n : Nat)
    (tag : 129 ≤ b.val ∧ b.val ≤ 132)
    (data : readDigits (b.val - 128) xs = some (n,rest))
    (small : n < minimum (b.val - 128)) : decode (b :: xs) = none := by
  simp [decode, show ¬ b.val < 128 by omega, tag, data, small]

def readTLV (limit : Nat) : List Byte → Option (Byte × List Byte × List Byte)
  | [] => none
  | tag :: xs => do
    if tag.val % 32 == 31 then none else
      let (n, bytes) ← decode xs
      if n ≥ limit || n > bytes.length then none
      else some (tag, bytes.take n, bytes.drop n)

theorem highTagRejected (tag : Byte) (xs : List Byte) (limit : Nat)
    (h : tag.val % 32 = 31) : readTLV limit (tag :: xs) = none := by simp [readTLV, h]

theorem limitRejected (tag : Byte) (xs bytes : List Byte) (limit n : Nat)
    (h : decode xs = some (n,bytes)) (ge : n ≥ limit) :
    readTLV limit (tag :: xs) = none := by
  simp [readTLV, h, ge]

theorem tlvRoundtrip (tag : Byte) (value tail : List Byte) (limit : Nat)
    (low : tag.val % 32 ≠ 31) (fits : value.length < 4294967296) (lt : value.length < limit) :
    readTLV limit (tag :: (encode value.length ++ (value ++ tail))) = some (tag,value,tail) := by
  simp [readTLV, low, decode_encode _ _ fits, Nat.not_le.mpr lt]

theorem tlvCanonical (input value tail : List Byte) (tag : Byte) (limit : Nat)
    (h : readTLV limit input = some (tag,value,tail)) :
    value.length < limit ∧ value.length < 4294967296 ∧ tag.val % 32 ≠ 31 ∧
    input = tag :: (encode value.length ++ (value ++ tail)) := by
  cases input with
  | nil => simp [readTLV] at h
  | cons t xs =>
    by_cases high : t.val % 32 = 31
    · simp [readTLV, high] at h
    cases e : decode xs with
    | none => simp [readTLV, high, e] at h
    | some data =>
      obtain ⟨n, bytes⟩ := data
      by_cases tooLarge : n ≥ limit ∨ n > bytes.length
      · simp [readTLV, high, e, tooLarge] at h
      · have fits : n ≤ bytes.length := by omega
        obtain ⟨bound, eq⟩ := encode_decode _ _ _ e
        simp [readTLV, high, e, tooLarge] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        simp [List.length_take, Nat.min_eq_left fits, high, bound, eq, show n < limit by omega]

end WebPKI.DER
