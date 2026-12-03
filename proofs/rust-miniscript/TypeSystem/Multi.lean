import TypeSystem.Leaves
/-! Correctness soundness of `multi` (`CHECKMULTISIG`) and `multi_a` (`CHECKSIGADD`). -/
namespace TypeSystem

variable {E : Env}

private theorem sigCount_cons (A : Elem → Prop) (k : Elem) (ks : List Elem) :
    sigCount E A (k :: ks) =
      sigCount E A ks + @ite _ (∃ s, A s ∧ E.sigOk k s = true) (Classical.propDecidable _) 1 0 := by
  unfold sigCount
  rw [List.countP_cons]
  congr 1
  by_cases h : ∃ s, A s ∧ E.sigOk k s = true <;> simp [h]

private theorem sigCount_mono {A B : Elem → Prop} (hAB : ∀ e, A e → B e) (ks : List Elem) :
    sigCount E A ks ≤ sigCount E B ks :=
  SigAtLeast_mono hAB _ ks (Nat.le_refl _)

private theorem sigCount_reverse (A : Elem → Prop) (ks : List Elem) :
    sigCount E A ks.reverse = sigCount E A ks := by
  unfold sigCount; exact List.countP_reverse

private theorem msMatch_head {s : Elem} {ss : List Elem} :
    ∀ ks, msMatch E (s :: ss) ks = true → s ≠ []
  | [], h => by simp [msMatch] at h
  | k :: ks, h => by
    unfold msMatch at h
    split at h
    · rename_i hc; exact hc.1
    · exact msMatch_head ks h

private theorem msMatch_count : ∀ (ks sigs : List Elem), msMatch E sigs ks = true →
    sigs.length ≤ sigCount E (· ∈ sigs) ks
  | _, [], _ => Nat.zero_le _
  | [], _ :: _, h => by simp [msMatch] at h
  | k :: ks, s :: ss, h => by
    unfold msMatch at h
    rw [sigCount_cons]
    split at h
    · rename_i hc
      have ih := msMatch_count ks ss h
      have hm := sigCount_mono (E := E) (A := (· ∈ ss)) (B := (· ∈ s :: ss))
        (fun e he => List.mem_cons_of_mem _ he) ks
      have : (∃ s', s' ∈ s :: ss ∧ E.sigOk k s' = true) := ⟨s, by simp, hc.2⟩
      simp only [this, if_true, List.length_cons]
      omega
    · have ih := msMatch_count ks (s :: ss) h
      omega

theorem msMatch_replicate (m : Nat) : ∀ ks, msMatch E (List.replicate (m + 1) []) ks = false
  | [] => rfl
  | k :: ks => by
    simp only [List.replicate_succ, msMatch, ne_eq, not_true_eq_false, false_and, if_false]
    exact msMatch_replicate m ks

theorem opCheckMultisig_append {k : Nat} {keys W : List Elem} (hW : W.length = k + 1)
    (r : Stack) :
    opCheckMultisig E k keys (W ++ r) = (multisigCore E k keys W).map (· :: r) := by
  unfold opCheckMultisig
  rw [if_neg (by simp; omega), List.take_left' hW, List.drop_left' hW]

theorem multisigCore_some {k : Nat} {keys W : List Elem} {v : Elem}
    (h : multisigCore E k keys W = some v) :
    v = if msMatch E (W.take k) keys.reverse = true then [1] else [] := by
  dsimp only [multisigCore] at h
  split at h
  · cases h
  split at h
  · cases h
  exact (Option.some.inj h).symm

theorem sound_multi {k : Nat} {keys : List Elem} (hk : 1 ≤ k) :
    Sound E (.multi k keys) Correctness.multi := Sound.ofB rfl {
  run := fun S S' h => by
    simp only [exec] at h
    have hlen : k + 1 ≤ S.length := by
      unfold opCheckMultisig at h
      split at h
      · cases h
      · omega
    let W := S.take (k + 1)
    have hW : W.length = k + 1 := by simp [W]; omega
    have hS : S = W ++ S.drop (k + 1) := (List.take_append_drop _ _).symm
    rw [hS, opCheckMultisig_append hW] at h
    obtain ⟨v, h0, rfl⟩ := Option.map_eq_some_iff.mp h
    have hv := multisigCore_some h0
    have hsig : (W.take k).length = k := by simp; omega
    refine ⟨W, v, S.drop (k + 1), hS, fun r => ?_, ⟨?_, fun hv' => ?_⟩, fun _ hv' => ?_,
      fun _ hv' => ?_, fun hv' => ?_⟩
    · simp [exec, opCheckMultisig_append hW, h0]
    · intro h; rw [h] at hW; simp at hW
    · rw [hv] at hv'
      split at hv'
      · rename_i hok
        obtain ⟨a, t, ht⟩ : ∃ a t, W.take k = a :: t := by
          cases hh : W.take k with
          | nil => rw [hh] at hsig; simp at hsig; omega
          | cons a t => exact ⟨a, t, rfl⟩
        refine ⟨a, W.drop 1, ?_, ?_⟩
        · have : W = W.take 1 ++ W.drop 1 := (List.take_append_drop _ _).symm
          have h1 : W.take 1 = [a] := by
            have : (W.take k).take 1 = [a] := by rw [ht]; simp
            rw [List.take_take] at this; rwa [show min 1 k = 1 by omega] at this
          rw [h1] at this; exact this
        · rw [ht] at hok; exact msMatch_head _ hok
      · simp [truthy] at hv'
    · rw [hv] at hv' ⊢
      by_cases hok : msMatch E (W.take k) keys.reverse = true <;> simp [hok, truthy] at hv' ⊢
    · rw [hv] at hv' ⊢
      by_cases hok : msMatch E (W.take k) keys.reverse = true <;> simp [hok, truthy] at hv' ⊢
    · rw [hv] at hv'
      split at hv'
      · rename_i hok
        have := msMatch_count _ _ hok
        rw [sigCount_reverse, hsig] at this
        refine Nat.le_trans this (sigCount_mono (fun e he => ?_) keys)
        exact List.mem_of_mem_take he
      · simp [truthy] at hv'
  dis := fun _ => by
    refine ⟨List.replicate (k + 1) [], by simp [Pub], fun r => ?_⟩
    have hW : (List.replicate (k + 1) ([] : Elem)).length = k + 1 := by simp
    simp only [exec, opCheckMultisig_append hW]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [multisigCore, msMatch_replicate, List.take_replicate, List.drop_replicate] }

/-! ### `multi_a` -/

/-- Number of positions where a non-empty valid signature sits against its key. -/
def cntA (E : Env) : List Elem → List Elem → Nat
  | k :: ks, s :: ss => (if s ≠ [] ∧ E.sigOk k s = true then 1 else 0) + cntA E ks ss
  | _, _ => 0

theorem decRaw_encodeNum_nonneg {i : Int} (h : 0 ≤ i) : decRaw (encodeNum i) = i := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, i = n := ⟨i.toNat, by omega⟩
  exact decRaw_encodeNat n

theorem opCheckSig_frame {k sig b : Elem} {r : Stack} (h : opCheckSig E (k :: sig :: r) = some (b :: r)) :
    ∀ r', opCheckSig E (k :: sig :: r') = some (b :: r') := by
  intro r'
  simp only [opCheckSig] at h ⊢
  by_cases hs : sig = [] <;> by_cases hk : E.sigOk k sig = true <;>
    cases hn : E.nullFail <;> simp_all

theorem opCheckSigAdd_some {k n sig : Elem} {r S' : Stack}
    (h : opCheckSigAdd E (k :: n :: sig :: r) = some S') :
    ∃ x, decodeNum n = some x ∧
      S' = encodeNum (x + (if sig ≠ [] ∧ E.sigOk k sig = true then 1 else 0)) :: r ∧
      ∀ r', opCheckSigAdd E (k :: n :: sig :: r') =
        some (encodeNum (x + (if sig ≠ [] ∧ E.sigOk k sig = true then 1 else 0)) :: r') := by
  simp only [opCheckSigAdd] at h
  cases hx : decodeNum n with
  | none => simp [hx] at h
  | some x =>
    simp only [hx] at h
    refine ⟨x, rfl, ?_, fun r' => ?_⟩
    · by_cases hs : sig = [] <;> by_cases hk : E.sigOk k sig = true <;>
        cases hn : E.nullFail <;> simp_all
    · simp only [opCheckSigAdd, hx]
      by_cases hs : sig = [] <;> by_cases hk : E.sigOk k sig = true <;>
        cases hn : E.nullFail <;> simp_all

private theorem csa_run : ∀ (ks : List Elem) (acc : Elem) (S S' : Stack),
    checkSigAdds E ks (acc :: S) = some S' → 0 ≤ decRaw acc →
    ∃ sigs rest out, S = sigs ++ rest ∧ sigs.length = ks.length ∧
      (∀ r, checkSigAdds E ks (acc :: (sigs ++ r)) = some (out :: r)) ∧
      decRaw out = decRaw acc + cntA E ks sigs
  | [], acc, S, S', h, _ => by
    simp only [checkSigAdds, Option.some.injEq] at h; subst h
    exact ⟨[], S, acc, rfl, rfl, fun r => rfl, by simp [cntA]⟩
  | k :: ks, acc, S, S', h, hacc => by
    simp only [checkSigAdds, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    cases S with
    | nil => simp [opCheckSigAdd] at h1
    | cons sig S1 =>
      obtain ⟨x, hx, rfl, hfr⟩ := opCheckSigAdd_some h1
      have hxv : decRaw acc = x := decodeNum_some hx
      have hnn : 0 ≤ x + (if sig ≠ [] ∧ E.sigOk k sig = true then 1 else 0) := by
        split <;> omega
      obtain ⟨sigs, rest, out, rfl, hl, hf, hv⟩ :=
        csa_run ks _ S1 S' h2 (by rw [decRaw_encodeNum_nonneg hnn]; exact hnn)
      refine ⟨sig :: sigs, rest, out, rfl, by simp [hl], fun r => ?_, ?_⟩
      · simp only [checkSigAdds, List.cons_append, Option.bind_eq_bind, hfr, Option.bind_some]
        exact hf r
      · rw [hv, decRaw_encodeNum_nonneg hnn, hxv]
        simp only [cntA]
        split <;> omega

theorem csa_nil : ∀ (ks : List Elem) (r : Stack),
    checkSigAdds E ks ([] :: (List.replicate ks.length [] ++ r)) = some ([] :: r)
  | [], r => rfl
  | k :: ks, r => by
    simp only [checkSigAdds, List.length_cons, List.replicate_succ, List.cons_append,
      Option.bind_eq_bind]
    have : opCheckSigAdd E (k :: [] :: [] :: (List.replicate ks.length [] ++ r)) =
        some ([] :: (List.replicate ks.length [] ++ r)) := by
      simp [opCheckSigAdd, decodeNum_nil, encodeNum_zero]
    rw [this, Option.bind_some]
    exact csa_nil ks r

private theorem cntA_le : ∀ (ks sigs : List Elem), cntA E ks sigs ≤ sigCount E (· ∈ sigs) ks
  | k :: ks, s :: ss => by
    simp only [cntA]
    rw [sigCount_cons]
    have ih := cntA_le ks ss
    have hm := sigCount_mono (E := E) (A := (· ∈ ss)) (B := (· ∈ s :: ss))
      (fun e he => List.mem_cons_of_mem _ he) ks
    split
    · rename_i hc
      have : (∃ s', s' ∈ s :: ss ∧ E.sigOk k s' = true) := ⟨s, by simp, hc.2⟩
      simp only [this, if_true]
      omega
    · omega
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _

theorem sound_multiA {k : Nat} {keys : List Elem} (hk : 1 ≤ k) (hkn : k ≤ keys.length)
    (hn : keys.length ≤ 999) :
    Sound E (.multiA k keys) Correctness.multiA := Sound.ofB rfl {
  run := fun S S' h => by
    cases keys with
    | nil => simp [exec] at h
    | cons k1 ks =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨R1, ⟨R0, h0, h1⟩, h2⟩ := h
      cases S with
      | nil => simp [opCheckSig] at h0
      | cons s1 S1 =>
        have hb := opCheckSig_some h0
        subst hb
        have hfr0 := opCheckSig_frame h0
        let b1 : Elem := if s1 ≠ [] ∧ E.sigOk k1 s1 = true then [1] else []
        have hb1 : decRaw b1 = if s1 ≠ [] ∧ E.sigOk k1 s1 = true then 1 else 0 := by
          simp only [b1]; split <;> rfl
        obtain ⟨sigs, rest, out, rfl, _, hf, hv⟩ :=
          csa_run ks b1 S1 R1 h1 (by rw [hb1]; split <;> omega)
        have hR1 : R1 = out :: rest := by
          have := hf rest; rw [h1] at this; exact (Option.some.inj this)
        subst hR1
        obtain ⟨x, y, hx, hy, rfl⟩ := opNum2_some h2
        refine ⟨s1 :: sigs, encodeNum (boolNum (x == y)), rest, rfl, fun r => ?_, trivial,
          fun _ hv' => encodeNum_bool_unit _ hv', fun _ hv' => encodeNum_bool_zero _ hv',
          fun hv' => ?_⟩
        · simp only [exec, Option.bind_eq_bind, List.cons_append, hfr0, Option.bind_some]
          change (checkSigAdds E ks (b1 :: (sigs ++ r))).bind (fun s => opNumEqual (encodeNum k :: s)) = _
          rw [hf r]
          simp [opNumEqual, opNum2, hx, hy]
        · rw [encodeNum_bool_truthy] at hv'
          have hxy : x = y := by simpa using hv'
          have hxo : decRaw out = x := decodeNum_some hx
          have hyk : decRaw (encodeNum k) = y := decodeNum_some hy
          rw [decRaw_encodeNat] at hyk
          have hcnt : cntA E (k1 :: ks) (s1 :: sigs) = k := by
            simp only [cntA]
            rw [hb1] at hv
            by_cases hc : s1 ≠ [] ∧ E.sigOk k1 s1 = true <;> simp [hc] at hv ⊢ <;> omega
          show k ≤ sigCount E (· ∈ s1 :: sigs) (k1 :: ks)
          rw [← hcnt]; exact cntA_le _ _
  dis := fun _ => by
    cases keys with
    | nil => simp at hkn; omega
    | cons k1 ks =>
      refine ⟨[] :: List.replicate ks.length [], by simp [Pub], fun r => ?_⟩
      simp only [exec, Option.bind_eq_bind, List.cons_append, opCheckSig_nil, Option.bind_some,
        csa_nil]
      have hk' : k < 256 ^ 3 := by omega
      simp [opNumEqual, opNum2, decodeNum_nil, decodeNum_encodeNat hk', boolNum,
        show (0 : Int) ≠ k by omega, encodeNum_zero] }

end TypeSystem
