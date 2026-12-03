import TypeSystem.Script
/-! Facts about `CastToBool` and `CScriptNum` used by the soundness proofs. -/
namespace TypeSystem

def magLE : List Byte → Nat
  | [] => 0
  | b :: bs => b.val + 256 * magLE bs

private theorem magLE_aux : ∀ fuel n, n ≤ fuel → magLE (magBytesAux fuel n) = n
  | 0, n, h => by simp [magBytesAux, magLE]; omega
  | fuel + 1, n, h => by
    unfold magBytesAux
    by_cases hn : n = 0
    · simp [hn, magLE]
    · simp only [hn, if_false, magLE]
      rw [magLE_aux fuel (n / 256) (by omega)]
      omega

private theorem magLE_magBytes (n : Nat) : magLE (magBytes n) = n := magLE_aux n n (Nat.le_refl n)

private theorem magLE_append (l : List Byte) (t : Byte) :
    magLE (l ++ [t]) = magLE l + 256 ^ l.length * t.val := by
  induction l with
  | nil => simp [magLE]
  | cons b l ih =>
    simp only [List.cons_append, magLE, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ l.length)]

private theorem decSM_append (l : List Byte) (t : Byte) :
    decSM (l ++ [t]) = (decide (128 ≤ t.val), magLE l + 256 ^ l.length * (t.val % 128)) := by
  induction l with
  | nil => simp [decSM, magLE]
  | cons b l ih =>
    cases l with
    | nil => simp [decSM, magLE]
    | cons c l' =>
      simp only [List.cons_append] at ih ⊢
      rw [decSM, ih]
      simp only [Prod.mk.injEq, true_and]
      show b.val + 256 * (magLE (c :: l') + 256 ^ (l'.length + 1) * _) =
        b.val + 256 * magLE (c :: l') + 256 ^ (l'.length + 1 + 1) * _
      rw [show 256 ^ (l'.length + 1 + 1) = 256 ^ (l'.length + 1) * 256 from Nat.pow_succ ..]
      generalize magLE (c :: l') = M
      generalize 256 ^ (l'.length + 1) = Q
      rw [Nat.mul_add]
      ac_rfl

private theorem dropLast_getLast (l : List Byte) (t : Byte) (h : l.getLast? = some t) :
    l = l.dropLast ++ [t] := by
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨ys, rfl⟩ := h
  simp

/-- `CScriptNum` decoding inverts `CScriptNum::serialize` on naturals. -/
theorem decRaw_encodeNat (n : Nat) : decRaw (encodeNum n) = n := by
  have hm := magLE_magBytes n
  simp only [encodeNum, Int.natAbs_natCast]
  have hneg : decide ((n : Int) < 0) = false := by simp
  rw [hneg]
  unfold signPad
  cases hl : (magBytes n).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hl
    rw [hl] at hm
    simp [magLE] at hm
    simp [decRaw, decSM, ← hm]
  | some t =>
    have hsplit := dropLast_getLast _ _ hl
    generalize (magBytes n).dropLast = l at hsplit
    rw [hsplit] at hm ⊢
    rw [magLE_append] at hm
    by_cases ht : 128 ≤ t.val
    · simp only [ht, if_true, Bool.false_eq_true, if_false]
      rw [decRaw, decSM_append]
      have h0 : decide (128 ≤ (0 : Byte).val) = false := by decide
      have h1 : (0 : Byte).val % 128 = 0 := by decide
      rw [h0, h1, magLE_append]
      simp only [Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero]
      exact_mod_cast hm
    · simp only [ht, if_false, Bool.false_eq_true]
      rw [decRaw, decSM_append]
      have : t.val % 128 = t.val := Nat.mod_eq_of_lt (by omega)
      simp only [ht, decide_false, Bool.false_eq_true, if_false, this]
      exact_mod_cast hm

theorem encodeNat_inj {a b : Nat} (h : encodeNum a = encodeNum b) : a = b := by
  have := congrArg decRaw h
  rw [decRaw_encodeNat, decRaw_encodeNat] at this
  exact_mod_cast this

/-- A false (`CastToBool`) element decodes to zero (or fails the size check). -/
private theorem decSM_falsy : ∀ v : Elem, truthy v = false → (decSM v).2 = 0
  | [], _ => rfl
  | [b], h => by
    simp only [truthy, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
    simp only [decSM]
    rcases h with rfl | rfl <;> decide
  | b :: c :: r, h => by
    simp only [truthy, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
    obtain ⟨rfl, h2⟩ := h
    simp [decSM, decSM_falsy (c :: r) h2]

theorem decRaw_falsy {v : Elem} (h : truthy v = false) : decRaw v = 0 := by
  simp [decRaw, decSM_falsy v h]

theorem truthy_of_decRaw_ne {v : Elem} (h : decRaw v ≠ 0) : truthy v = true := by
  cases hv : truthy v
  · exact absurd (decRaw_falsy hv) h
  · rfl

theorem decodeNum_falsy {v : Elem} (h : truthy v = false) {i : Int} (hd : decodeNum v = some i) :
    i = 0 := by
  unfold decodeNum at hd
  split at hd
  · cases hd; exact decRaw_falsy h
  · cases hd

private theorem magBytesAux_len : ∀ j fuel n, n < 256 ^ j → (magBytesAux fuel n).length ≤ j
  | 0, fuel, n, h => by
    have : n = 0 := by simp at h; omega
    cases fuel <;> simp [magBytesAux, this]
  | j + 1, 0, n, _ => by simp [magBytesAux]
  | j + 1, fuel + 1, n, h => by
    unfold magBytesAux
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, if_false, List.length_cons]
      have : n / 256 < 256 ^ j := by rw [Nat.pow_succ] at h; omega
      have := magBytesAux_len j fuel (n / 256) this
      omega

private theorem encodeNat_len {n : Nat} (h : n < 256 ^ 3) : (encodeNum n).length ≤ 4 := by
  have hm : (magBytes n).length ≤ 3 := magBytesAux_len 3 n n h
  simp only [encodeNum, Int.natAbs_natCast]
  unfold signPad
  split
  · simp
  · split
    · simp; omega
    · split <;> simp_all <;> omega

theorem decodeNum_encodeNat {n : Nat} (h : n < 256 ^ 3) : decodeNum (encodeNum n) = some n := by
  simp [decodeNum, encodeNat_len h, decRaw_encodeNat]

theorem encodeNum_zero : encodeNum 0 = [] := by decide
theorem encodeNum_one : encodeNum 1 = [1] := by decide
private theorem truthy_one : truthy [1] = true := by decide
private theorem truthy_nil : truthy [] = false := rfl

private theorem encodeNum_bool (p : Bool) : encodeNum (boolNum p) = if p then [1] else [] := by
  cases p <;> decide

end TypeSystem
