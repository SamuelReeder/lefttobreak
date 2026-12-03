import TypeSystem.Malleability
/-!
# Operational non-malleability of leaves and wrappers

Proves:
1. `bw_len_le_4`: under `MINIMALIF`, every well-typed `B`/`W` fragment pushes a 4-byte
   `CScriptNum`-decodable element (`v.length ≤ 4`), so `OP_BOOLAND`/`OP_BOOLOR`/`OP_ADD`
   never fail on `Sat`/`Dis` outputs.
2. `MallSound` for all leaves (`tru`, `fls`, `pkK`, `pkH`, `after`, `older`, `hash`,
   `multi`, `multiA`) and all 7 wrappers (`alt`, `swap`, `check`, `dupIf`, `verify`,
   `nonZero`, `zeroNotEqual`).
-/
namespace TypeSystem

/-! ### 4-byte `CScriptNum` bound for `n < 2^31` and all `B`/`W` outputs -/

private theorem magBytesAux_len_le : ∀ j fuel n, n < 256 ^ j → (magBytesAux fuel n).length ≤ j
  | 0, fuel, n, h => by
    have : n = 0 := by simp at h; omega
    cases fuel <;> simp [magBytesAux, this]
  | j + 1, 0, _, _ => by simp [magBytesAux]
  | j + 1, fuel + 1, n, h => by
    unfold magBytesAux
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, if_false, List.length_cons]
      have h1 : n / 256 < 256 ^ j := by rw [Nat.pow_succ] at h; omega
      have := magBytesAux_len_le j fuel (n / 256) h1
      omega

private theorem magBytesAux_getLast_lt : ∀ fuel n (t : Byte),
    (magBytesAux fuel n).length = 4 → (magBytesAux fuel n).getLast? = some t →
    n < 2 ^ 31 → t.val < 128
  | 0, _, _, hl, _, _ => by simp [magBytesAux] at hl
  | fuel + 1, n, t, hl, hlast, hn => by
    unfold magBytesAux at hl hlast
    by_cases h0 : n = 0
    · simp [h0] at hl
    · simp only [h0, if_false, List.length_cons] at hl
      simp only [h0, if_false] at hlast
      have hlen3 : (magBytesAux fuel (n / 256)).length = 3 := by omega
      cases h1 : magBytesAux fuel (n / 256) with
      | nil => rw [h1] at hlen3; simp at hlen3
      | cons b1 r1 =>
        rw [h1] at hlast hlen3
        simp only [List.getLast?_cons_cons] at hlast
        have h1' : magBytesAux fuel (n / 256) = b1 :: r1 := h1
        cases fuel with
        | zero => simp [magBytesAux] at h1'
        | succ f1 =>
          unfold magBytesAux at h1'
          by_cases h01 : n / 256 = 0
          · simp [h01] at h1'
          · simp only [h01, if_false, List.cons.injEq] at h1'
            obtain ⟨_, hr1⟩ := h1'
            cases r1 with
            | nil => simp at hlen3
            | cons b2 r2 =>
              cases f1 with
              | zero => simp [magBytesAux] at hr1
              | succ f2 =>
                unfold magBytesAux at hr1
                by_cases h02 : n / 256 / 256 = 0
                · simp [h02] at hr1
                · simp only [h02, if_false, List.cons.injEq] at hr1
                  obtain ⟨_, hr2⟩ := hr1
                  cases r2 with
                  | nil => simp at hlen3
                  | cons b3 r3 =>
                    cases r3 with
                    | cons _ _ => simp at hlen3
                    | nil =>
                      simp only [List.getLast?_cons_cons, List.getLast?_singleton,
                        Option.some.injEq] at hlast
                      subst hlast
                      cases f2 with
                      | zero => simp [magBytesAux] at hr2
                      | succ f3 =>
                        unfold magBytesAux at hr2
                        by_cases h03 : n / 256 / 256 / 256 = 0
                        · simp [h03] at hr2
                        · simp only [h03, if_false, List.cons.injEq] at hr2
                          obtain ⟨hb3, _⟩ := hr2
                          rw [← hb3]
                          change (n / 256 / 256 / 256) % 256 < 128
                          omega

private theorem encodeNat_len_31 {n : Nat} (h : n < 2 ^ 31) : (encodeNum n).length ≤ 4 := by
  have hm : (magBytes n).length ≤ 4 := magBytesAux_len_le 4 n n (by omega)
  simp only [encodeNum, Int.natAbs_natCast]
  have hneg : decide ((n : Int) < 0) = false := by simp
  rw [hneg]
  unfold signPad
  cases hl : (magBytes n).getLast? with
  | none => simp
  | some t =>
    by_cases ht : 128 ≤ t.val
    · have hlt4 : (magBytes n).length < 4 :=
        Classical.byContradiction fun hge => by
          have heq4 : (magBytes n).length = 4 := by omega
          have := magBytesAux_getLast_lt n n t heq4 hl h
          omega
      simp only [ht, ↓reduceIte, Bool.false_eq_true, List.length_append, List.length_singleton]
      omega
    · simp only [ht, ↓reduceIte, Bool.false_eq_true]
      exact hm

theorem decodeNum_of_len4 {v : Elem} (h : v.length ≤ 4) : decodeNum v = some (decRaw v) := by
  simp [decodeNum, h]

private theorem decodeNum_encodeNat_31 {n : Nat} (h : n < 2 ^ 31) : decodeNum (encodeNum n) = some n := by
  simp [decodeNum, encodeNat_len_31 h, decRaw_encodeNat]

/-- Under `MINIMALIF`, every well-typed `B` or `W` fragment pushes a ≤4-byte element. -/
theorem bw_len_le_4 {E : Env} (hE : EnvM E) :
    ∀ (φ : Ms) (t : Ty), typeOf φ = some t →
      (t.corr.base = .B → ∀ W v, Frame E φ W [v] → v.length ≤ 4) ∧
      (t.corr.base = .W → ∀ W side v, FrameW E φ W side v → v.length ≤ 4)
  | .tru, t, ht => by
    simp [typeOf] at ht; subst ht
    refine ⟨fun _ W v hfr => ?_, fun h => by simp [Ty.TRUE, Correctness.TRUE] at h⟩
    have h0 := hfr []; simp only [exec, List.append_nil, Option.some.injEq] at h0
    have := congrArg List.head? h0; simp at this; subst this; decide
  | .fls, t, ht => by
    simp [typeOf] at ht; subst ht
    refine ⟨fun _ W v hfr => ?_, fun h => by simp [Ty.FALSE, Correctness.FALSE] at h⟩
    have h0 := hfr []; simp only [exec, List.append_nil, Option.some.injEq] at h0
    have := congrArg List.head? h0; simp at this; subst this; decide
  | .pkK _, t, ht => by
    simp [typeOf] at ht; subst ht
    exact ⟨fun h => by simp [Ty.pkK, Correctness.pkK] at h,
      fun h => by simp [Ty.pkK, Correctness.pkK] at h⟩
  | .pkH _, t, ht => by
    simp [typeOf] at ht; subst ht
    exact ⟨fun h => by simp [Ty.pkH, Correctness.pkH] at h,
      fun h => by simp [Ty.pkH, Correctness.pkH] at h⟩
  | .after n, t, ht => by
    simp only [typeOf] at ht; split at ht
    · rename_i hn; simp at ht; subst ht
      refine ⟨fun _ W v hfr => ?_, fun h => by simp [Ty.time, Correctness.time] at h⟩
      have h0 := hfr []; simp only [exec, opCLTV, List.append_nil] at h0
      split at h0
      · simp only [Option.some.injEq] at h0
        have := congrArg List.head? h0; simp at this; subst this
        exact encodeNat_len_31 hn.2
      · cases h0
    · cases ht
  | .older n, t, ht => by
    simp only [typeOf] at ht; split at ht
    · rename_i hn; simp at ht; subst ht
      refine ⟨fun _ W v hfr => ?_, fun h => by simp [Ty.time, Correctness.time] at h⟩
      have h0 := hfr []; simp only [exec, opCSV, List.append_nil] at h0
      split at h0
      · simp only [Option.some.injEq] at h0
        have := congrArg List.head? h0; simp at this; subst this
        exact encodeNat_len_31 hn.2
      · cases h0
    · cases ht
  | .hash kind h, t, ht => by
    simp [typeOf] at ht; subst ht
    refine ⟨fun _ W v hfr => ?_, fun h => by simp [Ty.hash, Correctness.hash] at h⟩
    have h0 := hfr []; rw [List.append_nil] at h0
    cases W with
    | nil => simp [exec, opSize] at h0
    | cons e r =>
      rw [exec_hash] at h0; split at h0
      · simp only [Option.some.injEq] at h0
        have := congrArg List.head? h0; simp at this; subst this
        split <;> decide
      · cases h0
  | .multi k keys, t, ht => by
    simp only [typeOf] at ht; split at ht
    · rename_i hk; simp at ht; subst ht
      refine ⟨fun _ W v hfr => ?_, fun h => by simp [Ty.multi, Correctness.multi] at h⟩
      have h0 := hfr []; rw [List.append_nil] at h0
      have sb := (sound_multi (E := E) (keys := keys) hk.1).toB rfl
      obtain ⟨W', v', rest, hW, hok⟩ := sb.run W [v] h0
      have hout := hok.frame.out (by rw [← hW]; exact h0)
      have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
      subst hr; simp at hout; subst hout
      cases hv : truthy v with
      | true => rw [hok.unit rfl hv]; decide
      | false => rw [hok.zero hE.minIf hv]; decide
    · cases ht
  | .multiA k keys, t, ht => by
    simp only [typeOf] at ht; split at ht
    · rename_i hk; simp at ht; subst ht
      refine ⟨fun _ W v hfr => ?_, fun h => by simp [Ty.multiA, Correctness.multiA] at h⟩
      have h0 := hfr []; rw [List.append_nil] at h0
      have sb := (sound_multiA (E := E) hk.1 hk.2.1 hk.2.2).toB rfl
      obtain ⟨W', v', rest, hW, hok⟩ := sb.run W [v] h0
      have hout := hok.frame.out (by rw [← hW]; exact h0)
      have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
      subst hr; simp at hout; subst hout
      cases hv : truthy v with
      | true => rw [hok.unit rfl hv]; decide
      | false => rw [hok.zero hE.minIf hv]; decide
    · cases ht
  | .alt x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have ⟨ihB, _⟩ := bw_len_le_4 hE x tx htx
    unfold Ty.castAlt Ty.lift1 Correctness.castAlt at hc
    cases hbx : tx.corr.base <;> simp [hbx] at hc; subst hc
    refine ⟨fun h => by simp at h, fun _ W side v hfr => ?_⟩
    have h0 := hfr [] []
    simp only [exec, List.append_nil, Option.map_eq_some_iff] at h0
    obtain ⟨R, h1, h2⟩ := h0
    have sb := (correctness_sound hE.toEnvC x tx htx).toB hbx
    obtain ⟨W', v', rest, hW, hok⟩ := sb.run W R h1
    have hR := hok.frame.out (by rw [← hW]; exact h1)
    subst hR
    cases side <;> simp [wOut] at h2
    · obtain ⟨rfl, _, _⟩ := h2; decide
    · obtain ⟨rfl, _⟩ := h2; exact ihB hbx W' v' hok.frame
  | .swap x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have ⟨ihB, _⟩ := bw_len_le_4 hE x tx htx
    unfold Ty.castSwap Ty.lift1 Correctness.castSwap at hc
    cases hbx : tx.corr.base <;> simp [hbx] at hc
    have hin : tx.corr.input = .one ∨ tx.corr.input = .oneNonZero := by
      cases hi : tx.corr.input <;> simp [hi] at hc ⊢
    have hct : t.corr = ⟨.W, .any, tx.corr.dissatisfiable, tx.corr.unit⟩ := by
      rcases hin with hi | hi <;> simp [hi] at hc <;> rw [← hc]
    refine ⟨fun h => by rw [hct] at h; simp at h, fun _ W side v hfr => ?_⟩
    have h0 := hfr [] []
    simp only [exec, List.append_nil] at h0
    cases W with
    | nil => simp [opSwap] at h0
    | cons b r =>
      simp only [opSwap, Option.bind_eq_bind, Option.bind_some] at h0
      have sb := (correctness_sound hE.toEnvC x tx htx).toB hbx
      obtain ⟨W', v', rest, hEq, hok⟩ := sb.run (b :: [] :: r) (wOut side [] v) h0
      have hout := hok.frame.out (by rw [← hEq]; exact h0)
      have hv : v' = v := by
        have hW1 := hok.inp.len_eq_one hin
        cases W' with
        | nil => simp at hW1
        | cons w W'' =>
          cases W'' with
          | cons _ _ => simp at hW1
          | nil =>
            simp only [List.singleton_append, List.cons.injEq] at hEq
            obtain ⟨rfl, rfl⟩ := hEq
            cases side <;> simp [wOut] at hout
            · exact hout.1.symm
            · exact hout.1.trans hout.2.1.symm
      subst hv; exact ihB hbx W' v' hok.frame
  | .check x, t, ht => by
    have hbu : t.corr.base = .B ∧ t.corr.unit = true := by
      simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
      obtain ⟨tx, _, hc⟩ := ht
      unfold Ty.castCheck Ty.lift1 Correctness.castCheck at hc
      cases hbk : tx.corr.base <;> simp [hbk] at hc; subst hc; exact ⟨rfl, rfl⟩
    refine ⟨fun _ W v hfr => ?_, fun h => by rw [hbu.1] at h; cases h⟩
    have sb := (correctness_sound hE.toEnvC (.check x) t ht).toB hbu.1
    have h0 := hfr []; rw [List.append_nil] at h0
    obtain ⟨W', v', rest, hW, hok⟩ := sb.run W [v] h0
    have hout := hok.frame.out (by rw [← hW]; exact h0)
    have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
    subst hr; simp at hout; subst hout
    cases hv : truthy v with
    | true => rw [hok.unit hbu.2 hv]; decide
    | false => rw [hok.zero hE.minIf hv]; decide
  | .dupIf x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    unfold Ty.castDupIf Ty.lift1 Correctness.castDupIf at hc
    cases hbv : tx.corr.base <;> simp [hbv] at hc
    cases hi : tx.corr.input <;> simp [hi] at hc; subst hc
    refine ⟨fun _ W v hfr => ?_, fun h => by simp at h⟩
    have h0 := hfr []; rw [List.append_nil] at h0
    cases W with
    | nil => simp [exec, opDup] at h0
    | cons a r =>
      simp only [exec, opDup, Option.bind_eq_bind, Option.bind_some] at h0
      obtain ⟨c0, s', hEq, hmi, hbr⟩ := branch_some h0
      simp only [List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have ha : a = [] ∨ a = [1] := hmi hE.minIf
      cases ht' : truthy a with
      | true =>
        simp only [ht', if_true] at hbr
        have sv := (correctness_sound hE.toEnvC x tx htx).toV hbv
        obtain ⟨Wx, rest', hEq2, hox⟩ := sv.run (a :: r) [v] hbr
        have hWx : Wx = [] := by have h' := hox.inp; rw [hi] at h'; exact h'
        subst hWx; simp only [List.nil_append] at hEq2; subst hEq2
        have hout := hox.frame.out hbr
        simp only [List.nil_append] at hout
        have hv : v = a := by simpa using congrArg List.head? hout
        subst hv
        rcases ha with rfl | rfl <;> decide
      | false =>
        rw [ht'] at hbr; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbr
        have hv : a = v := by simpa using congrArg List.head? hbr
        subst hv
        rcases ha with rfl | rfl <;> decide
  | .verify x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    unfold Ty.castVerify Ty.lift1 Correctness.castVerify at hc
    cases hbb : tx.corr.base <;> simp [hbb] at hc; subst hc
    exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  | .nonZero x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have ⟨ihB, _⟩ := bw_len_le_4 hE x tx htx
    unfold Ty.castNonZero Ty.lift1 Correctness.castNonZero at hc
    by_cases hni : tx.corr.input ≠ .oneNonZero ∧ tx.corr.input ≠ .anyNonZero
    · simp [hni] at hc
    · simp only [hni, ↓reduceIte] at hc
      cases hbb : tx.corr.base <;> simp [hbb] at hc; subst hc
      refine ⟨fun _ W v hfr => ?_, fun h => by simp at h⟩
      have h0 := hfr []; rw [List.append_nil] at h0
      cases W with
      | nil => simp [exec, opSize] at h0
      | cons a r =>
        simp only [exec, opSize, op0NotEqual, opNum1, Option.bind_eq_bind, Option.bind_some,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at h0
        obtain ⟨R1, ⟨len, hdec, rfl⟩, hbr⟩ := h0
        cases hnz : (len != 0) with
        | false =>
          have h0e : encodeNum (boolNum (len != 0)) = [] := by rw [hnz]; exact encodeNum_zero
          rw [h0e, branch_false] at hbr
          simp only [Option.some.injEq] at hbr
          have hlen : len = a.length := by
            have := decodeNum_some hdec; rw [decRaw_encodeNat] at this; exact this.symm
          have ha0 : a = [] := by
            have : a.length = 0 := by
              rw [hlen] at hnz; simp only [bne_eq_false_iff_eq, Int.natCast_eq_zero] at hnz; exact hnz
            exact List.eq_nil_of_length_eq_zero this
          have hv : a = v := by simpa using congrArg List.head? hbr
          subst hv; subst ha0; decide
        | true =>
          have h1e : encodeNum (boolNum (len != 0)) = [1] := by rw [hnz]; exact encodeNum_one
          rw [h1e, branch_true] at hbr
          have sb := (correctness_sound hE.toEnvC x tx htx).toB hbb
          obtain ⟨W', v', rest, hW, hok⟩ := sb.run (a :: r) [v] hbr
          have hout := hok.frame.out (by rw [← hW]; exact hbr)
          have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
          subst hr; simp at hout; subst hout
          exact ihB hbb W' v hok.frame
  | .zeroNotEqual x, t, ht => by
    have hbb : t.corr.base = .B ∧ t.corr.unit = true := by
      simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
      obtain ⟨tx, _, hc⟩ := ht
      unfold Ty.castZeroNotEqual Ty.lift1 Correctness.castZeroNotEqual at hc
      cases h : tx.corr.base <;> simp [h] at hc; subst hc; exact ⟨rfl, rfl⟩
    refine ⟨fun _ W v hfr => ?_, fun h => by rw [hbb.1] at h; cases h⟩
    have sb := (correctness_sound hE.toEnvC (.zeroNotEqual x) t ht).toB hbb.1
    have h0 := hfr []; rw [List.append_nil] at h0
    obtain ⟨W', v', rest, hW, hok⟩ := sb.run W [v] h0
    have hout := hok.frame.out (by rw [← hW]; exact h0)
    have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
    subst hr; simp at hout; subst hout
    cases hv : truthy v with
    | true => rw [hok.unit hbb.2 hv]; decide
    | false => rw [hok.zero hE.minIf hv]; decide
  | .andV x y, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, ty, hty, hc⟩ := ht
    have ⟨ihyB, _⟩ := bw_len_le_4 hE y ty hty
    unfold Ty.andV Ty.lift2 Correctness.andV at hc
    cases hbx : tx.corr.base <;> cases hby : ty.corr.base <;> simp [hbx, hby] at hc
    · subst hc
      refine ⟨fun _ W v hfr => ?_, fun h => by simp at h⟩
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R, _, h2⟩ := h0
      have sy := (correctness_sound hE.toEnvC y ty hty).toB hby
      obtain ⟨Wy, vy, rest, hR, hoy⟩ := sy.run R [v] h2
      have hout := hoy.frame.out (by rw [← hR]; exact h2)
      have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
      subst hr; simp at hout; subst hout
      exact ihyB hby Wy v hoy.frame
    · subst hc; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    · subst hc; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  | .andB x y, t, ht => by
    have hbu : t.corr.base = .B ∧ t.corr.unit = true := by
      simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
      obtain ⟨tx, _, ty, _, hc⟩ := ht
      unfold Ty.andB Ty.lift2 Correctness.andB at hc
      cases h1 : tx.corr.base <;> cases h2 : ty.corr.base <;> simp [h1, h2] at hc; subst hc; exact ⟨rfl, rfl⟩
    refine ⟨fun _ W v hfr => ?_, fun h => by rw [hbu.1] at h; cases h⟩
    have sb := (correctness_sound hE.toEnvC (.andB x y) t ht).toB hbu.1
    have h0 := hfr []; rw [List.append_nil] at h0
    obtain ⟨W', v', rest, hW, hok⟩ := sb.run W [v] h0
    have hout := hok.frame.out (by rw [← hW]; exact h0)
    have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
    subst hr; simp at hout; subst hout
    cases hv : truthy v with
    | true => rw [hok.unit hbu.2 hv]; decide
    | false => rw [hok.zero hE.minIf hv]; decide
  | .orB x z, t, ht => by
    have hbu : t.corr.base = .B ∧ t.corr.unit = true := by
      simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
      obtain ⟨tx, _, tz, _, hc⟩ := ht
      unfold Ty.orB Ty.lift2 Correctness.orB at hc
      split at hc; · cases hc
      split at hc; · cases hc
      cases h1 : tx.corr.base <;> cases h2 : tz.corr.base <;> simp [h1, h2] at hc; subst hc; exact ⟨rfl, rfl⟩
    refine ⟨fun _ W v hfr => ?_, fun h => by rw [hbu.1] at h; cases h⟩
    have sb := (correctness_sound hE.toEnvC (.orB x z) t ht).toB hbu.1
    have h0 := hfr []; rw [List.append_nil] at h0
    obtain ⟨W', v', rest, hW, hok⟩ := sb.run W [v] h0
    have hout := hok.frame.out (by rw [← hW]; exact h0)
    have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
    subst hr; simp at hout; subst hout
    cases hv : truthy v with
    | true => rw [hok.unit hbu.2 hv]; decide
    | false => rw [hok.zero hE.minIf hv]; decide
  | .orD x z, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, tz, htz, hc⟩ := ht
    have ⟨ihzB, _⟩ := bw_len_le_4 hE z tz htz
    unfold Ty.orD Ty.lift2 Correctness.orD at hc
    split at hc; · cases hc
    split at hc; · cases hc
    cases hbx : tx.corr.base <;> cases hbz : tz.corr.base <;> simp [hbx, hbz] at hc
    subst hc
    refine ⟨fun _ W v hfr => ?_, fun h => by simp at h⟩
    have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h0
    obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h0
    have sx := (correctness_sound hE.toEnvC x tx htx).toB hbx
    obtain ⟨Wx, vx, rest1, _, hox⟩ := sx.run W R1 h1
    have hR1 : R1 = vx :: rest1 := hox.frame.out (by rw [← ‹W = Wx ++ rest1›]; exact h1)
    subst hR1
    simp only [opIfDup, Option.some.injEq] at h2; subst h2
    cases hvx : truthy vx with
    | true =>
      have hu1 : vx = [1] := hox.unit (by simp_all) hvx
      subst hu1; simp only [hvx, if_true, branch_true, Option.some.injEq] at h3
      have hv : [1] = v := by simpa using congrArg List.head? h3
      subst hv; decide
    | false =>
      rw [hvx] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
      obtain ⟨c0, s', hEq, _, hbr⟩ := branch_some h3
      simp only [List.cons.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
      rw [hvx] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      have sz := (correctness_sound hE.toEnvC z tz htz).toB hbz
      obtain ⟨Wz, vz, rest, hR, hoz⟩ := sz.run rest1 [v] hbr
      have hout := hoz.frame.out (by rw [← hR]; exact hbr)
      have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
      subst hr; simp at hout; subst hout
      exact ihzB hbz Wz v hoz.frame
  | .orC x z, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, _, tz, _, hc⟩ := ht
    unfold Ty.orC Ty.lift2 Correctness.orC at hc
    split at hc; · cases hc
    split at hc; · cases hc
    cases hbx : tx.corr.base <;> cases hbz : tz.corr.base <;> simp [hbx, hbz] at hc
    subst hc; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  | .orI x z, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, tz, htz, hc⟩ := ht
    have ⟨ihxB, _⟩ := bw_len_le_4 hE x tx htx
    have ⟨ihzB, _⟩ := bw_len_le_4 hE z tz htz
    unfold Ty.orI Ty.lift2 Correctness.orI at hc
    cases hbx : tx.corr.base <;> cases hbz : tz.corr.base <;> simp [hbx, hbz] at hc
    · subst hc
      refine ⟨fun _ W v hfr => ?_, fun h => by simp at h⟩
      have h0 := hfr []; rw [List.append_nil] at h0
      obtain ⟨a, s', _, _, hbr⟩ := branch_some h0
      cases ha : truthy a with
      | true =>
        simp only [ha, if_true] at hbr
        have sx := (correctness_sound hE.toEnvC x tx htx).toB hbx
        obtain ⟨Wx, vx, rest, hS, hox⟩ := sx.run s' [v] hbr
        have hout := hox.frame.out (by rw [← hS]; exact hbr)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp at hout; subst hout
        exact ihxB hbx Wx v hox.frame
      | false =>
        rw [ha] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        have sz := (correctness_sound hE.toEnvC z tz htz).toB hbz
        obtain ⟨Wz, vz, rest, hS, hoz⟩ := sz.run s' [v] hbr
        have hout := hoz.frame.out (by rw [← hS]; exact hbr)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp at hout; subst hout
        exact ihzB hbz Wz v hoz.frame
    · subst hc; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    · subst hc; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  | .andOr x y z, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, ty, hty, tz, htz, hc⟩ := ht
    have ⟨ihyB, _⟩ := bw_len_le_4 hE y ty hty
    have ⟨ihzB, _⟩ := bw_len_le_4 hE z tz htz
    unfold Ty.andOr Correctness.andOr at hc
    split at hc; · simp at hc
    split at hc; · simp at hc
    cases hbx : tx.corr.base <;> cases hby : ty.corr.base <;> cases hbz : tz.corr.base <;>
      simp [hbx, hby, hbz] at hc
    · subst hc
      refine ⟨fun _ W v hfr => ?_, fun h => by simp at h⟩
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R, _, hbr0⟩ := h0
      obtain ⟨a, s', _, _, hbr⟩ := branch_some hbr0
      cases ha : truthy a with
      | true =>
        simp only [ha, if_true] at hbr
        have sy := (correctness_sound hE.toEnvC y ty hty).toB hby
        obtain ⟨Wy, vy, rest, hS, hoy⟩ := sy.run s' [v] hbr
        have hout := hoy.frame.out (by rw [← hS]; exact hbr)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp at hout; subst hout
        exact ihyB hby Wy v hoy.frame
      | false =>
        rw [ha] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        have sz := (correctness_sound hE.toEnvC z tz htz).toB hbz
        obtain ⟨Wz, vz, rest, hS, hoz⟩ := sz.run s' [v] hbr
        have hout := hoz.frame.out (by rw [← hS]; exact hbr)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp at hout; subst hout
        exact ihzB hbz Wz v hoz.frame
    · subst hc; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    · subst hc; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  | .thresh k xs, t, ht => by
    have hbu : t.corr.base = .B ∧ t.corr.unit = true := by
      simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
      obtain ⟨ts, _, hth⟩ := ht; split at hth
      · unfold Ty.threshold Correctness.threshold at hth
        dsimp only at hth; split at hth
        · simp at hth
        · simp at hth; subst hth; exact ⟨rfl, rfl⟩
      · cases hth
    refine ⟨fun _ W v hfr => ?_, fun h => by rw [hbu.1] at h; cases h⟩
    have sb := (correctness_sound hE.toEnvC (.thresh k xs) t ht).toB hbu.1
    have h0 := hfr []; rw [List.append_nil] at h0
    obtain ⟨W', v', rest, hW, hok⟩ := sb.run W [v] h0
    have hout := hok.frame.out (by rw [← hW]; exact h0)
    have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
    subst hr; simp at hout; subst hout
    cases hv : truthy v with
    | true => rw [hok.unit hbu.2 hv]; decide
    | false => rw [hok.zero hE.minIf hv]; decide

/-! ### Helper lemmas for `Sat` / `Dis` -/

private theorem frame_eq_nil_of_zero {E : Env} {φ : Ms} {out : List Elem}
    (h1 : Frame E φ [] out) {W : List Elem} {out' : List Elem}
    (h2 : Frame E φ W out') (hl : out'.length = out.length) : W = [] := by
  have he : exec E φ (W ++ []) = some (out' ++ []) := h2 []
  rw [List.append_nil, List.append_nil] at he
  have h1' := h1 W; rw [List.nil_append] at h1'
  rw [h1'] at he
  have heq := Option.some.inj he
  have hlen := congrArg List.length heq
  simp only [List.length_append] at hlen
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem not_sat_and_dis {E : Env} {φ : Ms} {b : Base} {W : List Elem}
    (hs : Sat E φ b W) (hd : Dis E φ b W) : False := by
  cases b with
  | B =>
    obtain ⟨v, hfr, hv⟩ := hs
    have he := hfr []; rw [hd []] at he
    simp only [Option.some.injEq, List.append_nil, List.cons.injEq, and_true] at he
    rw [← he] at hv; simp [truthy] at hv
  | V => exact hd
  | K =>
    obtain ⟨Wk, sig, v, h1, hfr1, hne, _⟩ := hs
    obtain ⟨Wk', v', h2, hfr2⟩ := hd
    have heq : Wk ++ [sig] = Wk' ++ [[]] := h1.symm.trans h2
    have hlast := congrArg List.getLast? heq
    simp at hlast; exact hne hlast
  | W =>
    obtain ⟨s1, v, hfr1, hv⟩ := hs
    obtain ⟨s2, hfr2⟩ := hd
    have he := hfr1 [] []; rw [hfr2 [] []] at he
    simp only [Option.some.injEq, List.append_nil] at he
    cases s1 <;> cases s2 <;> simp [wOut] at he <;> subst he <;> cases hv

/-! ### Malleability soundness of leaf fragments -/

theorem mall_tru {E : Env} : MallSound E .tru .B .none false where
  signed := fun h => by simp at h
  forced := fun _ ⟨W, hfr⟩ => by
    have h0 := hfr []; simp [exec] at h0
  unique := fun h => by simp at h
  nonMall := fun _ _ =>
    ⟨fun _ => False, [], fun _ h => False.elim h, ⟨[1], fun _ => rfl, by decide⟩,
      fun W' ⟨v', hfr', _⟩ => frame_eq_nil_of_zero (out := [[1]]) (fun _ => rfl) hfr' rfl⟩

theorem mall_fls {E : Env} : MallSound E .fls .B .unique true where
  signed := fun _ ⟨W, v, hfr, hv⟩ => by
    have h0 := hfr []; simp only [exec, List.append_nil, Option.some.injEq] at h0
    have := congrArg List.head? h0; simp at this; subst this; simp [truthy] at hv
  forced := fun h => by simp at h
  unique := fun _ => ⟨[], fun _ => rfl, fun W' hfr' =>
    frame_eq_nil_of_zero (out := [[]]) (fun _ => rfl) hfr' rfl⟩
  nonMall := fun A ⟨W, v, hfr, hv⟩ => by
    have h0 := hfr []; simp only [exec, List.append_nil, Option.some.injEq] at h0
    have := congrArg List.head? h0; simp at this; subst this; simp [truthy] at hv

theorem mall_pkK {E : Env} (hE : EnvM E) (k : Elem) : MallSound E (.pkK k) .K .unique true where
  signed := fun _ ⟨_, _, _, _, _, _, hsig⟩ => by simp [zeroEnv_sigOk] at hsig
  forced := fun h => by simp at h
  unique := fun _ =>
    ⟨[[]], ⟨[], k, rfl, fun _ => rfl⟩, fun W' ⟨Wk', v', hW', hfr'⟩ => by
      subst hW'
      have hW : Wk' = [] := frame_eq_nil_of_zero (E := zeroEnv E) (out := [k]) (fun _ => rfl) hfr' rfl
      subst hW; rfl⟩
  nonMall := fun A ⟨W, Wk, sig, v, hW, hfr, hne, hsig⟩ => by
    have hWk : Wk = [] := frame_eq_nil_of_zero (E := restrictEnv E A) (out := [k]) (fun _ => rfl) hfr rfl
    subst hWk
    have hv : v = k := by have h0 := hfr []; simp [exec] at h0; exact h0.symm
    rw [hv] at hsig
    obtain ⟨hA, hEok⟩ := restrictEnv_sigOk_true hsig
    refine ⟨(· = k), [sig], fun k' hk' => by subst hk'; exact ⟨hA, by simp [keysOf]⟩,
      ⟨[], sig, k, rfl, fun _ => rfl, hne, restrictEnv_sigOk_of rfl hEok⟩, ?_⟩
    rintro W' ⟨Wk', sig', v', rfl, hfr', _, hsig'⟩
    have hWk' : Wk' = [] := frame_eq_nil_of_zero (E := restrictEnv E (· = k)) (out := [k]) (fun _ => rfl) hfr' rfl
    subst hWk'
    have hv' : v' = k := by have h0 := hfr' []; simp [exec] at h0; exact h0.symm
    rw [hv'] at hsig'
    obtain ⟨_, hEok'⟩ := restrictEnv_sigOk_true hsig'
    rw [hE.sig_unique k sig' sig hEok' hEok]; rfl

private theorem pkH_frame_eq {E : Env} (hE : EnvM E) {k : Elem} {W : List Elem} {v : Elem}
    (hfr : Frame E (.pkH k) W [v]) : W = [k] ∧ v = k := by
  have h0 := hfr []; rw [List.append_nil] at h0
  cases W with
  | nil => simp [exec, opDup] at h0
  | cons a r =>
    rw [exec_pkH] at h0; split at h0
    · rename_i hh
      have ha : a = k := (hE.hash160_inj k a hh).symm
      simp only [Option.some.injEq] at h0
      have ⟨h1, h2⟩ : a = v ∧ r = [] := by simpa using h0
      subst h1; subst h2; exact ⟨by rw [ha], ha⟩
    · cases h0

theorem mall_pkH {E : Env} (hE : EnvM E) (k : Elem) : MallSound E (.pkH k) .K .unique true where
  signed := fun _ ⟨_, _, _, _, _, _, hsig⟩ => by simp [zeroEnv_sigOk] at hsig
  forced := fun h => by simp at h
  unique := fun _ =>
    ⟨[k, []], ⟨[k], k, rfl, fun r => by simp [exec_pkH]⟩, fun W' ⟨Wk', v', hW', hfr'⟩ => by
      subst hW'
      obtain ⟨hWk', _⟩ := pkH_frame_eq hE.zero hfr'; rw [hWk']; rfl⟩
  nonMall := fun A ⟨W, Wk, sig, v, hW, hfr, hne, hsig⟩ => by
    obtain ⟨hWk, hv⟩ := pkH_frame_eq (hE.restrict A) hfr
    rw [hv] at hsig
    obtain ⟨hA, hEok⟩ := restrictEnv_sigOk_true hsig
    refine ⟨(· = k), [k, sig], fun k' hk' => by subst hk'; exact ⟨hA, by simp [keysOf]⟩,
      ⟨[k], sig, k, rfl, fun r => by simp [exec_pkH], hne, restrictEnv_sigOk_of rfl hEok⟩, ?_⟩
    rintro W' ⟨Wk', sig', v', rfl, hfr', _, hsig'⟩
    obtain ⟨hWk', hv'⟩ := pkH_frame_eq (hE.restrict _) hfr'
    rw [hv'] at hsig'; rw [hWk']
    obtain ⟨_, hEok'⟩ := restrictEnv_sigOk_true hsig'
    rw [hE.sig_unique k sig' sig hEok' hEok]; rfl

theorem mall_after {E : Env} {n : Nat} (hn : 1 ≤ n) : MallSound E (.after n) .B .none false where
  signed := fun h => by simp at h
  forced := fun _ ⟨W, hfr⟩ => by
    have h0 := hfr []; simp only [exec, opCLTV, List.append_nil] at h0
    split at h0
    · simp only [Option.some.injEq] at h0
      have := congrArg List.head? h0; simp at this
      have ht := truthy_encodeNat hn; rw [this] at ht; simp [truthy] at ht
    · cases h0
  unique := fun h => by simp at h
  nonMall := fun A ⟨W, v, hfr, _⟩ => by
    have ha : E.afterOk (encodeNum n) = true := by
      have h0 := hfr []; simp only [exec, opCLTV, restrictEnv, List.append_nil] at h0
      split at h0
      · assumption
      · cases h0
    refine ⟨fun _ => False, [], fun _ h => False.elim h,
      ⟨encodeNum n, fun r => by simp [exec, opCLTV, restrictEnv, ha], truthy_encodeNat hn⟩, ?_⟩
    rintro W' ⟨v', hfr', _⟩
    exact frame_eq_nil_of_zero (out := [encodeNum n])
      (fun r => by simp [exec, opCLTV, restrictEnv, ha]) hfr' rfl

theorem mall_older {E : Env} {n : Nat} (hn : 1 ≤ n) : MallSound E (.older n) .B .none false where
  signed := fun h => by simp at h
  forced := fun _ ⟨W, hfr⟩ => by
    have h0 := hfr []; simp only [exec, opCSV, List.append_nil] at h0
    split at h0
    · simp only [Option.some.injEq] at h0
      have := congrArg List.head? h0; simp at this
      have ht := truthy_encodeNat hn; rw [this] at ht; simp [truthy] at ht
    · cases h0
  unique := fun h => by simp at h
  nonMall := fun A ⟨W, v, hfr, _⟩ => by
    have ha : E.olderOk (encodeNum n) = true := by
      have h0 := hfr []; simp only [exec, opCSV, restrictEnv, List.append_nil] at h0
      split at h0
      · assumption
      · cases h0
    refine ⟨fun _ => False, [], fun _ h => False.elim h,
      ⟨encodeNum n, fun r => by simp [exec, opCSV, restrictEnv, ha], truthy_encodeNat hn⟩, ?_⟩
    rintro W' ⟨v', hfr', _⟩
    exact frame_eq_nil_of_zero (out := [encodeNum n])
      (fun r => by simp [exec, opCSV, restrictEnv, ha]) hfr' rfl

theorem mall_hash {E : Env} (hE : EnvM E) (kind : HashKind) (h : Elem) :
    MallSound E (.hash kind h) .B .unknown false where
  signed := fun h => by simp at h
  forced := fun h => by simp at h
  unique := fun h => by simp at h
  nonMall := fun A ⟨W, v, hfr, hv⟩ => by
    have h0 := hfr []; rw [List.append_nil] at h0
    cases W with
    | nil => simp [exec, opSize] at h0
    | cons e r =>
      rw [exec_hash] at h0; split at h0
      · rename_i hl
        simp only [Option.some.injEq] at h0
        have ⟨hve, hr0⟩ : (if h = E.hashFn kind e then [1] else []) = v ∧ r = [] := by
          simpa [restrictEnv] using h0
        have heq : h = E.hashFn kind e := by
          rw [← hve] at hv; split at hv
          · assumption
          · simp [truthy] at hv
        refine ⟨fun _ => False, [e], fun _ hf => False.elim hf,
          ⟨[1], fun r => by simp [exec_hash, restrictEnv, hl, heq], by decide⟩, ?_⟩
        rintro W' ⟨v', hfr', hv'⟩
        have h0' := hfr' []; rw [List.append_nil] at h0'
        cases W' with
        | nil => simp [exec, opSize] at h0'
        | cons e' r' =>
          rw [exec_hash] at h0'; split at h0'
          · rename_i hl'
            simp only [Option.some.injEq] at h0'
            have ⟨hve', hr0'⟩ : (if h = E.hashFn kind e' then [1] else []) = v' ∧ r' = [] := by
              simpa [restrictEnv] using h0'
            subst hr0'
            have heq' : h = E.hashFn kind e' := by
              rw [← hve'] at hv'; split at hv'
              · assumption
              · simp [truthy] at hv'
            have := hE.hash_inj kind e' e hl' hl (heq'.symm.trans heq)
            rw [this]
          · cases h0'
      · cases h0

/-! ### `multi` and `multi_a` non-malleability -/

private theorem msMatch_zeroEnv {E : Env} {s : Elem} {ss : List Elem} :
    ∀ ks, msMatch (zeroEnv E) (s :: ss) ks = false
  | [] => rfl
  | k :: ks => by simp [msMatch, zeroEnv_sigOk, msMatch_zeroEnv ks]

private theorem msMatch_le_filter {E : Env} {P : Elem → Bool}
    (hP : ∀ k s, P k = false → E.sigOk k s = false) :
    ∀ ks sigs, msMatch E sigs ks = true → sigs.length ≤ (ks.filter P).length
  | _, [], _ => Nat.zero_le _
  | [], _ :: _, h => by simp [msMatch] at h
  | k :: ks, s :: ss, h => by
    unfold msMatch at h
    cases hPk : P k with
    | false =>
      have hs0 := hP k s hPk
      simp only [hs0, Bool.false_eq_true, and_false, ↓reduceIte] at h
      simpa [List.filter_cons, hPk] using msMatch_le_filter hP ks (s :: ss) h
    | true =>
      simp only [List.filter_cons, hPk, List.length_cons]
      split at h
      · have ih := msMatch_le_filter hP ks ss h; simp; omega
      · have ih := msMatch_le_filter hP ks (s :: ss) h; simp at ih ⊢; omega

private theorem msMatch_of_map {E : Env} {P : Elem → Bool} {f : Elem → Elem}
    (hP : ∀ k s, P k = false → E.sigOk k s = false)
    (hf : ∀ k, P k = true → f k ≠ [] ∧ E.sigOk k (f k) = true) :
    ∀ ks, msMatch E ((ks.filter P).map f) ks = true
  | [] => rfl
  | k :: ks => by
    cases hPk : P k with
    | false =>
      simp only [List.filter_cons, hPk, Bool.false_eq_true, ↓reduceIte]
      cases hm : (ks.filter P).map f with
      | nil => rfl
      | cons s ss =>
        simp only [msMatch, hP k s hPk, Bool.false_eq_true, and_false, ↓reduceIte]
        rw [← hm]; exact msMatch_of_map hP hf ks
    | true =>
      simp only [List.filter_cons, hPk, ↓reduceIte, List.map_cons, msMatch]
      have ⟨h1, h2⟩ := hf k hPk
      simp [h1, h2, msMatch_of_map hP hf ks]

private theorem msMatch_unique {E : Env} (hE : EnvM E) {P : Elem → Bool} {f : Elem → Elem}
    (hP : ∀ k s, P k = false → E.sigOk k s = false)
    (hf : ∀ k, P k = true → E.sigOk k (f k) = true) :
    ∀ ks sigs, sigs.length = (ks.filter P).length → msMatch E sigs ks = true →
      sigs = (ks.filter P).map f
  | [], sigs, hl, _ => by
    simp only [List.filter_nil, List.length_nil] at hl
    exact List.eq_nil_of_length_eq_zero hl
  | k :: ks, sigs, hl, hm => by
    cases hPk : P k with
    | false =>
      simp only [List.filter_cons, hPk, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      cases sigs with
      | nil =>
        simp only [List.length_nil] at hl
        have := List.eq_nil_of_length_eq_zero hl.symm
        rw [this]; rfl
      | cons s ss =>
        simp only [msMatch, hP k s hPk, Bool.false_eq_true, and_false, ↓reduceIte] at hm
        exact msMatch_unique hE hP hf ks (s :: ss) hl hm
    | true =>
      simp only [List.filter_cons, hPk, ↓reduceIte, List.length_cons, List.map_cons] at hl ⊢
      cases sigs with
      | nil => simp at hl
      | cons s ss =>
        unfold msMatch at hm
        split at hm
        · rename_i hc
          have hs : s = f k := hE.sig_unique k s (f k) hc.2 (hf k hPk)
          rw [hs, msMatch_unique hE hP hf ks ss (by simp at hl; omega) hm]
        · have hle := msMatch_le_filter hP ks (s :: ss) hm
          simp at hl hle; omega

private theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α}, xs.Nodup → x ∉ xs.erase x
  | [], _, _ => by simp
  | a :: xs, x, hnd => by
    have ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hax : a = x
    · subst hax; simp [List.erase_cons_head, hanot]
    · simp only [List.erase_cons, beq_iff_eq, hax, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hax, not_mem_erase_of_nodup hnd'⟩

private theorem nodup_reverse_of {α : Type} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hnd => by
    have ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.reverse_cons]
    exact List.nodup_append.mpr ⟨nodup_reverse_of hnd', List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
      fun y hy z hz => by simp at hz; subst hz; intro h; subst h; exact hanot (List.mem_reverse.mp hy)⟩

private theorem filter_mem_len_of_sublist_nodup {α : Type} [DecidableEq α] :
    ∀ {xs chosen : List α}, chosen.Nodup → (∀ a ∈ chosen, a ∈ xs) → xs.Nodup →
      (xs.filter (· ∈ chosen)).length = chosen.length := by
  intro xs chosen hcn hsub hxn
  induction xs generalizing chosen with
  | nil =>
    cases chosen with
    | nil => rfl
    | cons a _ => exact absurd (hsub a (by simp)) (by simp)
  | cons x xs ih =>
    have ⟨hxnot, hxnd⟩ := List.nodup_cons.mp hxn
    by_cases hxc : x ∈ chosen
    · simp only [List.filter_cons, hxc, decide_true, ↓reduceIte, List.length_cons]
      let chosen' := chosen.erase x
      have hnd' : chosen'.Nodup := hcn.erase x
      have hlen' : chosen'.length + 1 = chosen.length := by
        have h1 : chosen'.length = chosen.length - 1 := List.length_erase_of_mem hxc
        have h2 : 0 < chosen.length := List.length_pos_of_mem hxc
        omega
      have hsub' : ∀ a ∈ chosen', a ∈ xs := by
        intro a ha
        have hne : a ≠ x := fun h => not_mem_erase_of_nodup hcn (h ▸ ha)
        have hmem : a ∈ chosen := List.mem_of_mem_erase ha
        rcases List.mem_cons.mp (hsub a hmem) with rfl | hxs
        · exact absurd rfl hne
        · exact hxs
      have hfeq : xs.filter (fun y => decide (y ∈ chosen)) = xs.filter (fun y => decide (y ∈ chosen')) := by
        apply List.filter_congr
        intro y hy
        have hne : y ≠ x := fun h => hxnot (h ▸ hy)
        simp [chosen', List.mem_erase_of_ne hne]
      rw [hfeq, ih hnd' hsub' hxnd]; omega
    · simp only [List.filter_cons, hxc, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ih hcn (fun a ha => ?_) hxnd
      rcases List.mem_cons.mp (hsub a ha) with rfl | hxs
      · exact absurd ha hxc
      · exact hxs

private theorem filter_pred_len_of_sublist_nodup {α : Type} [DecidableEq α]
    {xs chosen : List α} {P : α → Bool} (hP : ∀ x, P x = true ↔ x ∈ chosen)
    (hcn : chosen.Nodup) (hsub : ∀ a ∈ chosen, a ∈ xs) (hxn : xs.Nodup) :
    (xs.filter P).length = chosen.length := by
  have hfeq : xs.filter P = xs.filter (· ∈ chosen) := by
    apply List.filter_congr; intro x _
    cases h : P x with
    | true => simp [(hP x).mp h]
    | false =>
      have hnot : x ∉ chosen := fun hm => by rw [(hP x).mpr hm] at h; cases h
      simp [hnot]
  rw [hfeq]
  exact filter_mem_len_of_sublist_nodup hcn hsub hxn

private theorem list_all_nil_of_any_false {xs : List Elem} (h : xs.any (· ≠ []) = false) :
    xs = List.replicate xs.length [] := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    have ha : a = [] := Classical.byContradiction h.1
    rw [ha, List.length_cons, List.replicate_succ, ← ih h.2]

theorem mall_multi {E : Env} (hE : EnvM E) {k : Nat} {keys : List Elem}
    (hk : 1 ≤ k) (hnd : keys.Nodup) :
    MallSound E (.multi k keys) .B .unique true where
  signed := fun _ ⟨W, v, hfr, hv⟩ => by
    have h0 := hfr []; rw [List.append_nil] at h0
    have sb := (sound_multi (E := zeroEnv E) (keys := keys) hk).toB rfl
    obtain ⟨W', v', rest, hW, hok⟩ := sb.run W [v] h0
    have hout := hok.frame.out (by rw [← hW]; exact h0)
    have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
    subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hout
    subst hW; subst hout
    have hsc : k ≤ sigCount (zeroEnv E) (· ∈ W) keys := hok.sem hv
    have h0c : sigCount (zeroEnv E) (· ∈ W) keys = 0 := by
      unfold sigCount; simp [zeroEnv_sigOk]
    omega
  forced := fun h => by simp at h
  unique := fun _ => by
    refine ⟨List.replicate (k + 1) [], ?_, fun W' hfr' => ?_⟩
    · have ⟨W0, _, hfr0⟩ := (sound_multi (E := zeroEnv E) (keys := keys) hk).dis rfl
      have hW : (List.replicate (k + 1) ([] : Elem)).length = k + 1 := by simp
      intro r
      simp only [exec, opCheckMultisig_append hW]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp [multisigCore, msMatch_replicate, List.take_replicate, List.drop_replicate]
    · have h0 := hfr' []; rw [List.append_nil] at h0
      simp only [exec, opCheckMultisig] at h0
      split at h0
      · cases h0
      · rename_i hge
        have hle : k + 1 ≤ W'.length := by omega
        obtain ⟨v, hcore, hEq⟩ := Option.map_eq_some_iff.mp h0
        have hdrop : W'.drop (k + 1) = [] := by
          have hl := congrArg List.length hEq; simp only [List.length_cons, List.length_append,
            List.length_nil] at hl
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hlen : W'.length = k + 1 := by
          have : (W'.drop (k + 1)).length = W'.length - (k + 1) := List.length_drop
          rw [hdrop] at this; simp at this; omega
        have htake_k : (W'.take k).length = k := by simp; omega
        have hms : msMatch (zeroEnv E) (W'.take k) keys.reverse = false := by
          cases ht : W'.take k with
          | nil => rw [ht] at htake_k; simp at htake_k; omega
          | cons s ss => exact msMatch_zeroEnv keys.reverse
        have hWtake : W'.take (k + 1) = W' := List.take_of_length_le (by omega)
        rw [hWtake] at hcore
        unfold multisigCore at hcore
        simp only [hms, hE.zero.nDummy, hE.zero.nFail, true_and, Bool.not_false] at hcore
        split at hcore
        · cases hcore
        · rename_i hdum
          split at hcore
          · cases hcore
          · rename_i hsigs
            have hdummy : (W'.drop k).headD [] = [] := Classical.byContradiction hdum
            have hdroplen : (W'.drop k).length = 1 := by simp; omega
            have hdrop1 : W'.drop k = [[]] := by
              cases hdk : W'.drop k with
              | nil => rw [hdk] at hdroplen; simp at hdroplen
              | cons d dr =>
                cases dr with
                | cons _ _ => rw [hdk] at hdroplen; simp at hdroplen
                | nil => rw [hdk] at hdummy; simp at hdummy; subst hdummy; rfl
            have hany : (W'.take k).any (· ≠ []) = false := by
              cases ha : (W'.take k).any (· ≠ [])
              · rfl
              · exact absurd ha hsigs
            have htk : W'.take k = List.replicate k [] := by
              have := list_all_nil_of_any_false hany; rwa [htake_k] at this
            rw [← List.take_append_drop k W', htk, hdrop1, ← List.replicate_succ']
  nonMall := fun A ⟨W0, v0, hfr0, hv0⟩ => by
    have h0 := hfr0 []; rw [List.append_nil] at h0
    have sb := (sound_multi (E := restrictEnv E A) (keys := keys) hk).toB rfl
    obtain ⟨W1, v1, rest, hW0, hok⟩ := sb.run W0 [v0] h0
    have hout := hok.frame.out (by rw [← hW0]; exact h0)
    have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
    subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW0 hout
    subst hW0; subst hout
    have hsigc : k ≤ sigCount (restrictEnv E A) (· ∈ W0) keys := hok.sem hv0
    let goodP : Elem → Bool := fun key =>
      @decide (∃ s, s ∈ W0 ∧ (restrictEnv E A).sigOk key s = true) (Classical.propDecidable _)
    have hgoodlen : k ≤ (keys.filter goodP).length := by
      rw [← List.countP_eq_length_filter]; exact hsigc
    let chosen := (keys.filter goodP).take k
    have hclen : chosen.length = k := by simp [chosen]; omega
    have hcnd : chosen.Nodup := (hnd.filter goodP).take
    have hcsub : ∀ key ∈ chosen, key ∈ keys := fun key h =>
      (List.mem_filter.mp (List.mem_of_mem_take h)).1
    have hcsig : ∀ key ∈ chosen, A key ∧ ∃ s, s ≠ [] ∧ E.sigOk key s = true := by
      intro key h
      have hgp : goodP key = true := (List.mem_filter.mp (List.mem_of_mem_take h)).2
      simp only [goodP, decide_eq_true_eq] at hgp
      obtain ⟨s, _, hok'⟩ := hgp
      obtain ⟨hA, hEok⟩ := restrictEnv_sigOk_true hok'
      exact ⟨hA, s, truthy_ne_nil (hE.sig_truthy key s hEok).1, hEok⟩
    let B : Elem → Prop := (· ∈ chosen)
    let P : Elem → Bool := fun key => decide (key ∈ chosen)
    let f : Elem → Elem := fun key =>
      if h : key ∈ chosen then Classical.choose (hcsig key h).2 else []
    have hPfalse : ∀ key s, P key = false → (restrictEnv E B).sigOk key s = false := by
      intro key s hPf
      have : ¬ B key := by simpa [P, B] using hPf
      exact restrictEnv_sigOk_false this
    have hfok : ∀ key, P key = true → f key ≠ [] ∧ (restrictEnv E B).sigOk key (f key) = true := by
      intro key hPt
      have hk' : key ∈ chosen := by simpa [P] using hPt
      have hspec := Classical.choose_spec (hcsig key hk').2
      simp only [f, hk', ↓reduceDIte]
      exact ⟨hspec.1, restrictEnv_sigOk_of hk' hspec.2⟩
    have hflen : (keys.reverse.filter P).length = k := by
      have h1 := filter_pred_len_of_sublist_nodup (P := P) (fun x => by simp [P]) hcnd
        (fun a ha => List.mem_reverse.mpr (hcsub a ha)) (nodup_reverse_of hnd)
      rw [h1, hclen]
    let sigs := (keys.reverse.filter P).map f
    let W := sigs ++ [[]]
    have hsigs_len : sigs.length = k := by rw [List.length_map, hflen]
    have hWlen : W.length = k + 1 := by simp [W, hsigs_len]
    refine ⟨B, W, fun key hB => ⟨(hcsig key hB).1, hcsub key hB⟩, ⟨[1], fun r => ?_, by decide⟩, ?_⟩
    · simp only [exec, opCheckMultisig_append hWlen]
      have htk : W.take k = sigs := by
        simp [W, List.take_append_of_le_length (show k ≤ sigs.length by omega),
          List.take_of_length_le (show sigs.length ≤ k by omega)]
      have hdp : W.drop k = [[]] := by
        simp [W, hsigs_len]
      have hmatch : msMatch (restrictEnv E B) sigs keys.reverse = true :=
        msMatch_of_map hPfalse hfok keys.reverse
      simp [multisigCore, htk, hdp, hmatch]
    · rintro W' ⟨v', hfr', hv'⟩
      have h0' := hfr' []; rw [List.append_nil] at h0'
      simp only [exec, opCheckMultisig] at h0'
      split at h0'
      · cases h0'
      · rename_i hge
        obtain ⟨v1', hcore, hEq⟩ := Option.map_eq_some_iff.mp h0'
        have hdrop : W'.drop (k + 1) = [] := by
          have hl := congrArg List.length hEq; simp only [List.length_cons, List.length_append,
            List.length_nil] at hl
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hlen' : W'.length = k + 1 := by
          have : (W'.drop (k + 1)).length = W'.length - (k + 1) := List.length_drop
          rw [hdrop] at this; simp at this; omega
        have hv1' : v1' = v' := by simp at hEq; exact hEq.1
        subst hv1'
        have hWtake : W'.take (k + 1) = W' := List.take_of_length_le (by omega)
        rw [hWtake] at hcore
        unfold multisigCore at hcore
        simp only [(hE.restrict B).nDummy, true_and] at hcore
        split at hcore
        · cases hcore
        · rename_i hdum
          split at hcore
          · cases hcore
          · simp only [Option.some.injEq] at hcore
            have hok' : msMatch (restrictEnv E B) (W'.take k) keys.reverse = true := by
              rw [← hcore] at hv'
              split at hv'
              · assumption
              · simp [truthy] at hv'
            have hdummy : (W'.drop k).headD [] = [] := Classical.byContradiction hdum
            have hdroplen : (W'.drop k).length = 1 := by simp; omega
            have hdrop1 : W'.drop k = [[]] := by
              cases hdk : W'.drop k with
              | nil => rw [hdk] at hdroplen; simp at hdroplen
              | cons d dr =>
                cases dr with
                | cons _ _ => rw [hdk] at hdroplen; simp at hdroplen
                | nil => rw [hdk] at hdummy; simp at hdummy; subst hdummy; rfl
            have hsig_eq : W'.take k = sigs :=
              msMatch_unique (hE.restrict B) hPfalse (fun key hPt => (hfok key hPt).2)
                keys.reverse (W'.take k) (by rw [List.length_take, hlen', hflen]; omega) hok'
            rw [← List.take_append_drop k W', hsig_eq, hdrop1]

/-! ### `multi_a` non-malleability -/

private theorem csa_nullFail_zero {E : Env} (hE : EnvM E) :
    ∀ (ks : List Elem) (acc : Elem) (S S' : Stack),
      checkSigAdds (zeroEnv E) ks (acc :: S) = some S' → 0 ≤ decRaw acc →
      ∃ sigs rest out, S = sigs ++ rest ∧ sigs = List.replicate ks.length [] ∧
        decRaw out = decRaw acc ∧ S' = out :: rest
  | [], acc, S, S', h, _ => by
    simp only [checkSigAdds, Option.some.injEq] at h; subst h
    exact ⟨[], S, acc, rfl, rfl, rfl, rfl⟩
  | k :: ks, acc, S, S', h, hacc => by
    simp only [checkSigAdds, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    cases S with
    | nil => simp [opCheckSigAdd] at h1
    | cons sig S1 =>
      have hsig0 : sig = [] := by
        simp only [opCheckSigAdd, zeroEnv_sigOk, hE.zero.nFail] at h1
        cases hx : decodeNum acc with
        | none => simp [hx] at h1
        | some x =>
          simp only [hx] at h1
          by_cases hs : sig = []
          · exact hs
          · simp [hs] at h1
      subst hsig0
      obtain ⟨x, hx, rfl, _⟩ := opCheckSigAdd_some h1
      have hxv : decRaw acc = x := decodeNum_some hx
      have hnn : 0 ≤ x + (if ([] : Elem) ≠ [] ∧ (zeroEnv E).sigOk k [] = true then 1 else 0) := by
        simp; omega
      obtain ⟨sigs, rest, out, rfl, hrep, hdout, rfl⟩ :=
        csa_nullFail_zero hE ks _ S1 S' h2 (by rw [decRaw_encodeNum_nonneg hnn]; exact hnn)
      refine ⟨[] :: sigs, rest, out, rfl, by simp [hrep, List.replicate_succ], ?_, rfl⟩
      rw [hdout, decRaw_encodeNum_nonneg hnn, hxv]; simp

private theorem csa_of_map {E : Env} {P : Elem → Bool} {f : Elem → Elem}
    (hf : ∀ k, P k = true → f k ≠ [] ∧ E.sigOk k (f k) = true) :
    ∀ (ks : List Elem) (acc : Nat) (r : Stack), acc + ks.length < 256 ^ 3 →
      checkSigAdds E ks (encodeNum acc :: (ks.map (fun k => if P k then f k else []) ++ r)) =
        some (encodeNum (acc + (ks.filter P).length) :: r)
  | [], acc, r, _ => by simp [checkSigAdds]
  | k :: ks, acc, r, hlt => by
    simp only [checkSigAdds, List.map_cons, List.cons_append, Option.bind_eq_bind]
    have hdec : decodeNum (encodeNum acc) = some (acc : Int) := decodeNum_encodeNat (by omega)
    cases hPk : P k with
    | false =>
      simp only [hPk, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      have hstep : opCheckSigAdd E (k :: encodeNum acc :: [] ::
          (ks.map (fun k => if P k then f k else []) ++ r)) =
          some (encodeNum acc :: (ks.map (fun k => if P k then f k else []) ++ r)) := by
        simp [opCheckSigAdd, hdec]
      rw [hstep, Option.bind_some]
      exact csa_of_map hf ks acc r (by simp at hlt; omega)
    | true =>
      simp only [hPk, ↓reduceIte, List.filter_cons, List.length_cons]
      have ⟨h1, h2⟩ := hf k hPk
      have hstep : opCheckSigAdd E (k :: encodeNum acc :: f k ::
          (ks.map (fun k => if P k then f k else []) ++ r)) =
          some (encodeNum (acc + 1 : Nat) :: (ks.map (fun k => if P k then f k else []) ++ r)) := by
        simp only [opCheckSigAdd, hdec, h1, ↓reduceIte, h2, show ((acc : Int) + 1) = ((acc + 1 : Nat) : Int) by omega]
      rw [hstep, Option.bind_some]
      have ih := csa_of_map hf ks (acc + 1) r (by simp at hlt; omega)
      rw [ih]; congr 3; omega

private theorem csa_nullFail_step {E : Env} (hE : EnvM E) {P : Elem → Bool}
    (hP : ∀ k s, P k = false → E.sigOk k s = false) :
    ∀ (ks : List Elem) (acc : Elem) (S S' : Stack),
      checkSigAdds E ks (acc :: S) = some S' → 0 ≤ decRaw acc →
      ∃ sigs rest out, S = sigs ++ rest ∧ ∃ (hl : sigs.length = ks.length),
        S' = out :: rest ∧ decRaw out = decRaw acc + cntA E ks sigs ∧
        (∀ i (hi : i < ks.length),
          let sig := sigs[i]'(hl.symm ▸ hi)
          sig = [] ∨ (P ks[i] = true ∧ E.sigOk ks[i] sig = true))
  | [], acc, S, S', h, _ => by
    simp only [checkSigAdds, Option.some.injEq] at h; subst h
    exact ⟨[], S, acc, rfl, rfl, rfl, by simp [cntA], fun _ hi => by simp at hi⟩
  | k :: ks, acc, S, S', h, hacc => by
    simp only [checkSigAdds, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    cases S with
    | nil => simp [opCheckSigAdd] at h1
    | cons sig S1 =>
      have hsig_ok : sig = [] ∨ (P k = true ∧ E.sigOk k sig = true) := by
        simp only [opCheckSigAdd, hE.nFail] at h1
        cases hx : decodeNum acc with
        | none => simp [hx] at h1
        | some x =>
          simp only [hx] at h1
          by_cases hs : sig = []
          · exact Or.inl hs
          · simp only [hs, ↓reduceIte] at h1
            cases hok : E.sigOk k sig with
            | false => simp [hok] at h1
            | true =>
              cases hPk : P k with
              | false => rw [hP k sig hPk] at hok; cases hok
              | true => exact Or.inr ⟨rfl, rfl⟩
      obtain ⟨x, hx, rfl, _⟩ := opCheckSigAdd_some h1
      have hxv : decRaw acc = x := decodeNum_some hx
      have hnn : 0 ≤ x + (if sig ≠ [] ∧ E.sigOk k sig = true then 1 else 0) := by split <;> omega
      obtain ⟨sigs, rest, out, rfl, hl, rfl, hdout, hall⟩ :=
        csa_nullFail_step hE hP ks _ S1 S' h2 (by rw [decRaw_encodeNum_nonneg hnn]; exact hnn)
      refine ⟨sig :: sigs, rest, out, rfl, by simp [hl], rfl, ?_, fun i hi => ?_⟩
      · rw [hdout, decRaw_encodeNum_nonneg hnn, hxv]; simp only [cntA]; split <;> omega
      · cases i with
        | zero => simpa using hsig_ok
        | succ j => simpa using hall j (by simp at hi; omega)

private theorem cntA_le_filter {E : Env} {P : Elem → Bool}
    (hP : ∀ k s, P k = false → E.sigOk k s = false) :
    ∀ ks sigs, cntA E ks sigs ≤ (ks.filter P).length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | k :: ks, s :: ss => by
    simp only [cntA, List.filter_cons]
    have ih := cntA_le_filter hP ks ss
    cases hPk : P k with
    | false => simp [hP k s hPk]; exact ih
    | true => simp; split <;> omega

private theorem cntA_eq_filter_unique {E : Env} (hE : EnvM E) {P : Elem → Bool} {f : Elem → Elem}
    (hP : ∀ k s, P k = false → E.sigOk k s = false)
    (hf : ∀ k, P k = true → E.sigOk k (f k) = true) :
    ∀ ks sigs (hl : sigs.length = ks.length), cntA E ks sigs = (ks.filter P).length →
      (∀ i (hi : i < ks.length),
        sigs[i]'(by omega) = [] ∨ (P ks[i] = true ∧ E.sigOk ks[i] (sigs[i]'(by omega)) = true)) →
      sigs = ks.map (fun k => if P k then f k else [])
  | [], [], _, _, _ => rfl
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | k :: ks, s :: ss, hl, hcnt, hall => by
    have hl' : ss.length = ks.length := by simp at hl; omega
    have ih_all : ∀ i (hi : i < ks.length), ss[i]'(by omega) = [] ∨
        (P ks[i] = true ∧ E.sigOk ks[i] (ss[i]'(by omega)) = true) := fun i hi => by
      have h := hall (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      exact h
    have h0 := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    simp only [cntA, List.filter_cons, List.map_cons] at hcnt ⊢
    cases hPk : P k with
    | false =>
      have hs0 : s = [] := by
        rcases h0 with rfl | ⟨h1, _⟩
        · rfl
        · rw [hPk] at h1; cases h1
      subst hs0
      simp only [hPk, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and,
        Nat.zero_add] at hcnt ⊢
      congr 1; exact cntA_eq_filter_unique hE hP hf ks ss hl' hcnt ih_all
    | true =>
      have hle := cntA_le_filter hP ks ss
      simp only [hPk, ↓reduceIte, List.length_cons] at hcnt ⊢
      split at hcnt
      · rename_i hc
        have hs : s = f k := hE.sig_unique k s (f k) hc.2 (hf k hPk)
        rw [hs, cntA_eq_filter_unique hE hP hf ks ss hl' (by omega) ih_all]
      · omega

theorem mall_multiA {E : Env} (hE : EnvM E) {k : Nat} {keys : List Elem}
    (hk : 1 ≤ k) (hkn : k ≤ keys.length) (hn : keys.length ≤ 999) (hnd : keys.Nodup) :
    MallSound E (.multiA k keys) .B .unique true where
  signed := fun _ ⟨W, v, hfr, hv⟩ => by
    have h0 := hfr []; rw [List.append_nil] at h0
    have sb := (sound_multiA (E := zeroEnv E) hk hkn hn).toB rfl
    obtain ⟨W', v', rest, hW, hok⟩ := sb.run W [v] h0
    have hout := hok.frame.out (by rw [← hW]; exact h0)
    have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
    subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hout
    subst hW; subst hout
    have hsc : k ≤ sigCount (zeroEnv E) (· ∈ W) keys := hok.sem hv
    have h0c : sigCount (zeroEnv E) (· ∈ W) keys = 0 := by
      unfold sigCount; simp [zeroEnv_sigOk]
    omega
  forced := fun h => by simp at h
  unique := fun _ => by
    cases keys with
    | nil => simp at hkn; omega
    | cons k1 ks =>
      refine ⟨[] :: List.replicate ks.length [], fun r => ?_, fun W' hfr' => ?_⟩
      · simp only [exec, Option.bind_eq_bind, List.cons_append, opCheckSig_nil, Option.bind_some,
          csa_nil]
        have hk' : k < 256 ^ 3 := by omega
        simp [opNumEqual, opNum2, decodeNum_nil, decodeNum_encodeNat hk', boolNum,
          show (0 : Int) ≠ k by omega, encodeNum_zero]
      · have h0 := hfr' []; rw [List.append_nil] at h0
        simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h0
        obtain ⟨R1, ⟨R0, h1, h2⟩, h3⟩ := h0
        cases W' with
        | nil => simp [opCheckSig] at h1
        | cons s1 S1 =>
          have hs1 : s1 = [] := by
            simp only [opCheckSig, zeroEnv_sigOk, hE.zero.nFail] at h1
            by_cases hs : s1 = []
            · exact hs
            · simp [hs] at h1
          subst hs1
          have hR0 : R0 = [] :: S1 := by simp [opCheckSig] at h1; exact h1.symm
          subst hR0
          obtain ⟨sigs, rest, out, rfl, hrep, _, rfl⟩ :=
            csa_nullFail_zero hE ks [] S1 R1 h2 (by decide)
          obtain ⟨_, _, _, _, hEq⟩ := opNum2_some h3
          have hr : rest = [] := by have := congrArg List.length hEq; simp at this; exact this
          subst hr; simp [hrep]
  nonMall := fun A ⟨W0, v0, hfr0, hv0⟩ => by
    have h0 := hfr0 []; rw [List.append_nil] at h0
    have sb := (sound_multiA (E := restrictEnv E A) hk hkn hn).toB rfl
    obtain ⟨W1, v1, rest, hW0, hok⟩ := sb.run W0 [v0] h0
    have hout := hok.frame.out (by rw [← hW0]; exact h0)
    have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
    subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW0 hout
    subst hW0; subst hout
    have hsigc : k ≤ sigCount (restrictEnv E A) (· ∈ W0) keys := hok.sem hv0
    let goodP : Elem → Bool := fun key =>
      @decide (∃ s, s ∈ W0 ∧ (restrictEnv E A).sigOk key s = true) (Classical.propDecidable _)
    have hgoodlen : k ≤ (keys.filter goodP).length := by
      rw [← List.countP_eq_length_filter]; exact hsigc
    let chosen := (keys.filter goodP).take k
    have hclen : chosen.length = k := by simp [chosen]; omega
    have hcnd : chosen.Nodup := (hnd.filter goodP).take
    have hcsub : ∀ key ∈ chosen, key ∈ keys := fun key h =>
      (List.mem_filter.mp (List.mem_of_mem_take h)).1
    have hcsig : ∀ key ∈ chosen, A key ∧ ∃ s, s ≠ [] ∧ E.sigOk key s = true := by
      intro key h
      have hgp : goodP key = true := (List.mem_filter.mp (List.mem_of_mem_take h)).2
      simp only [goodP, decide_eq_true_eq] at hgp
      obtain ⟨s, _, hok'⟩ := hgp
      obtain ⟨hA, hEok⟩ := restrictEnv_sigOk_true hok'
      exact ⟨hA, s, truthy_ne_nil (hE.sig_truthy key s hEok).1, hEok⟩
    let B : Elem → Prop := (· ∈ chosen)
    let P : Elem → Bool := fun key => decide (key ∈ chosen)
    let f : Elem → Elem := fun key =>
      if h : key ∈ chosen then Classical.choose (hcsig key h).2 else []
    have hPfalse : ∀ key s, P key = false → (restrictEnv E B).sigOk key s = false := fun key s hPf =>
      restrictEnv_sigOk_false (by simpa [P, B] using hPf)
    have hfok : ∀ key, P key = true → f key ≠ [] ∧ (restrictEnv E B).sigOk key (f key) = true := by
      intro key hPt
      have hk' : key ∈ chosen := by simpa [P] using hPt
      have hspec := Classical.choose_spec (hcsig key hk').2
      simp only [f, hk', ↓reduceDIte]
      exact ⟨hspec.1, restrictEnv_sigOk_of hk' hspec.2⟩
    have hflen : (keys.filter P).length = k := by
      have h1 := filter_pred_len_of_sublist_nodup (P := P) (fun x => by simp [P]) hcnd hcsub hnd
      rw [h1, hclen]
    cases keys with
    | nil => simp at hkn; omega
    | cons k1 ks =>
      let W := (k1 :: ks).map (fun key => if P key then f key else [])
      refine ⟨B, W, fun key hB => ⟨(hcsig key hB).1, hcsub key hB⟩, ⟨[1], fun r => ?_, by decide⟩, ?_⟩
      · simp only [W, List.map_cons, List.cons_append, exec, Option.bind_eq_bind]
        cases hP1 : P k1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, opCheckSig_nil, Option.bind_some]
          have hcsa := csa_of_map hfok ks 0 r (by simp at hn; omega)
          rw [show encodeNum (0 : Nat) = [] from encodeNum_zero] at hcsa
          rw [hcsa, Option.bind_some]
          have hfl : (ks.filter P).length = k := by
            simp only [List.filter_cons, hP1, Bool.false_eq_true, ↓reduceIte] at hflen; exact hflen
          simp [hfl, opNumEqual, opNum2, decodeNum_encodeNat (show k < 256 ^ 3 by omega),
            boolNum, encodeNum_one]
        | true =>
          have ⟨hf1, hok1⟩ := hfok k1 hP1
          simp only [↓reduceIte, opCheckSig, hf1, hok1, Option.bind_some]
          have hcsa := csa_of_map hfok ks 1 r (by simp at hn; omega)
          rw [show encodeNum (1 : Nat) = [1] from encodeNum_one] at hcsa
          rw [hcsa, Option.bind_some]
          have hfl : (1 : Int) + ((ks.filter P).length : Int) = (k : Int) := by
            simp only [List.filter_cons, hP1, ↓reduceIte, List.length_cons] at hflen; omega
          simp only [Int.natCast_one, hfl]
          simp [opNumEqual, opNum2, decodeNum_encodeNat (show k < 256 ^ 3 by omega),
            boolNum, encodeNum_one]
      · rintro W' ⟨v', hfr', hv'⟩
        have h0' := hfr' []; rw [List.append_nil] at h0'
        simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h0'
        obtain ⟨R1, ⟨R0, h1, h2⟩, h3⟩ := h0'
        cases W' with
        | nil => simp [opCheckSig] at h1
        | cons s1 S1 =>
          have hs1_ok : s1 = [] ∨ (P k1 = true ∧ (restrictEnv E B).sigOk k1 s1 = true) := by
            simp only [opCheckSig, (hE.restrict B).nFail] at h1
            by_cases hs : s1 = []
            · exact Or.inl hs
            · simp only [hs, ↓reduceIte] at h1
              cases hok1 : (restrictEnv E B).sigOk k1 s1 with
              | false => simp [hok1] at h1
              | true =>
                cases hP1 : P k1 with
                | false => rw [hPfalse k1 s1 hP1] at hok1; cases hok1
                | true => exact Or.inr ⟨rfl, rfl⟩
          have hR0 := opCheckSig_some h1; subst hR0
          let b1 : Elem := if s1 ≠ [] ∧ (restrictEnv E B).sigOk k1 s1 = true then [1] else []
          have hb1 : decRaw b1 = if s1 ≠ [] ∧ (restrictEnv E B).sigOk k1 s1 = true then 1 else 0 := by
            simp only [b1]; split <;> rfl
          obtain ⟨sigs, rest, out, rfl, hlen', rfl, hdout, hall⟩ :=
            csa_nullFail_step (hE.restrict B) hPfalse ks b1 S1 R1 h2 (by rw [hb1]; split <;> omega)
          obtain ⟨x, y, hx, hy, hEq⟩ := opNum2_some h3
          have hr : rest = [] := by have := congrArg List.length hEq; simp at this; exact this
          subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hEq
          rw [hEq] at hv'
          rw [encodeNum_bool_truthy] at hv'
          have hxy : x = y := by simpa using hv'
          have hxo : decRaw out = x := decodeNum_some hx
          have hyk : decRaw (encodeNum k) = y := decodeNum_some hy
          rw [decRaw_encodeNat] at hyk
          have hcnt : cntA (restrictEnv E B) (k1 :: ks) (s1 :: sigs) = ((k1 :: ks).filter P).length := by
            rw [hflen]; simp only [cntA]; rw [hb1] at hdout
            by_cases hc : s1 ≠ [] ∧ (restrictEnv E B).sigOk k1 s1 = true <;> simp [hc] at hdout ⊢ <;> omega
          rw [List.append_nil]
          refine cntA_eq_filter_unique (hE.restrict B) hPfalse (fun key hPt => (hfok key hPt).2)
            (k1 :: ks) (s1 :: sigs) (by simp [hlen']) hcnt (fun i hi => ?_)
          cases i with
          | zero => simpa using hs1_ok
          | succ j => simpa using hall j (by simp at hi; omega)

/-! ### Wrappers -/

theorem mall_alt {E : Env} (hE : EnvM E) {x : Ms} {tx : Ty} (htx : typeOf x = some tx)
    (hbx : tx.corr.base = .B) {d : Dissat} {s : Bool} (mx : MallSound E x .B d s) :
    MallSound E (.alt x) .W d s := by
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.alt x) .W W ↔ Sat (restrictEnv E A) x .B W := fun A W => by
    constructor
    · rintro ⟨side, v, hfr, hv⟩
      have h0 := hfr [] []; simp only [exec, List.append_nil, Option.map_eq_some_iff] at h0
      obtain ⟨R, h1, h2⟩ := h0
      have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbx
      obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run W R h1
      have hR := hok.frame.out (by rw [← hW]; exact h1); subst hR
      cases side <;> simp [wOut] at h2
      · obtain ⟨hEq, hvx, rfl⟩ := h2
        rw [hEq] at hv; simp [truthy] at hv
      · obtain ⟨rfl, rfl⟩ := h2
        rw [List.append_nil] at hW; subst hW
        exact ⟨vx, hok.frame, hv⟩
    · rintro ⟨v, hfr, hv⟩
      exact ⟨true, v, fun a r => by simp [exec, hfr r, wOut], hv⟩
  have dis_iff : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.alt x) .W W ↔ Dis (restrictEnv E A) x .B W := fun A W => by
    constructor
    · rintro ⟨side, hfr⟩
      have h0 := hfr [1] []; simp only [exec, List.append_nil, Option.map_eq_some_iff] at h0
      obtain ⟨R, h1, h2⟩ := h0
      have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbx
      obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run W R h1
      have hR := hok.frame.out (by rw [← hW]; exact h1); subst hR
      cases side <;> simp [wOut] at h2
      · obtain ⟨rfl, rfl⟩ := h2
        rw [List.append_nil] at hW; subst hW; exact hok.frame
    · intro hfr
      exact ⟨true, fun a r => by simp [exec, hfr r, wOut]⟩
  exact {
    signed := fun hs ⟨W, hW⟩ => mx.signed hs ⟨W, (sat_iff _ W).mp hW⟩
    forced := fun hf ⟨W, hW⟩ => mx.forced hf ⟨W, (dis_iff _ W).mp hW⟩
    unique := fun hu => by
      obtain ⟨W, hW, huniq⟩ := mx.unique hu
      exact ⟨W, (dis_iff _ W).mpr hW, fun W' hW' => huniq W' ((dis_iff _ W').mp hW')⟩
    nonMall := fun A ⟨W, hW⟩ => by
      obtain ⟨B, W0, hB, hsat, huniq⟩ := mx.nonMall A ⟨W, (sat_iff A W).mp hW⟩
      exact ⟨B, W0, hB, (sat_iff B W0).mpr hsat, fun W' hW' => huniq W' ((sat_iff B W').mp hW')⟩ }

theorem mall_swap {E : Env} (hE : EnvM E) {x : Ms} {tx : Ty} (htx : typeOf x = some tx)
    (hbx : tx.corr.base = .B) (hin : tx.corr.input = .one ∨ tx.corr.input = .oneNonZero)
    {d : Dissat} {s : Bool} (mx : MallSound E x .B d s) :
    MallSound E (.swap x) .W d s := by
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.swap x) .W W ↔ Sat (restrictEnv E A) x .B W := fun A W => by
    constructor
    · rintro ⟨side, v, hfr, hv⟩
      have h0 := hfr [1] []; simp only [exec, List.append_nil] at h0
      cases W with
      | nil => simp [opSwap] at h0
      | cons b r =>
        simp only [opSwap, Option.bind_eq_bind, Option.bind_some] at h0
        have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbx
        obtain ⟨Wx, vx, rest, hEq, hok⟩ := sb.run (b :: [1] :: r) (wOut side [1] v) h0
        have hW1 := hok.inp.len_eq_one hin
        cases Wx with
        | nil => simp at hW1
        | cons w W' =>
          cases W' with
          | cons _ _ => simp at hW1
          | nil =>
            simp only [List.singleton_append, List.cons.injEq] at hEq
            obtain ⟨rfl, rfl⟩ := hEq
            have hout := hok.frame.out h0
            cases side <;> simp [wOut] at hout
            · obtain ⟨rfl, rfl⟩ := hout; exact ⟨v, hok.frame, hv⟩
            · obtain ⟨rfl, hv', rfl⟩ := hout; exact ⟨[1], hok.frame, by decide⟩
    · rintro ⟨v, hfr, hv⟩
      have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbx
      have h0 := hfr []; rw [List.append_nil] at h0
      obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run W [v] h0
      have hout := hok.frame.out (by rw [← hW]; exact h0)
      have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
      subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hout
      subst hW; subst hout
      have hW1 := hok.inp.len_eq_one hin
      cases W with
      | nil => simp at hW1
      | cons b W' =>
        cases W' with
        | cons _ _ => simp at hW1
        | nil =>
          exact ⟨false, v, fun a r => by simpa [exec, opSwap, wOut] using hfr (a :: r), hv⟩
  have dis_iff : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.swap x) .W W ↔ Dis (restrictEnv E A) x .B W := fun A W => by
    constructor
    · rintro ⟨side, hfr⟩
      have h0 := hfr [1] []; simp only [exec, List.append_nil] at h0
      cases W with
      | nil => simp [opSwap] at h0
      | cons b r =>
        simp only [opSwap, Option.bind_eq_bind, Option.bind_some] at h0
        have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbx
        obtain ⟨Wx, vx, rest, hEq, hok⟩ := sb.run (b :: [1] :: r) (wOut side [1] []) h0
        have hW1 := hok.inp.len_eq_one hin
        cases Wx with
        | nil => simp at hW1
        | cons w W' =>
          cases W' with
          | cons _ _ => simp at hW1
          | nil =>
            simp only [List.singleton_append, List.cons.injEq] at hEq
            obtain ⟨rfl, rfl⟩ := hEq
            have hout := hok.frame.out h0
            cases side <;> simp [wOut] at hout
            · obtain ⟨rfl, rfl⟩ := hout; exact hok.frame
    · intro hfr
      have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbx
      have hok := sb.dis_ok hfr
      have hW1 := hok.inp.len_eq_one hin
      cases W with
      | nil => simp at hW1
      | cons b W' =>
        cases W' with
        | cons _ _ => simp at hW1
        | nil =>
          exact ⟨false, fun a r => by simpa [exec, opSwap, wOut] using hfr (a :: r)⟩
  exact {
    signed := fun hs ⟨W, hW⟩ => mx.signed hs ⟨W, (sat_iff _ W).mp hW⟩
    forced := fun hf ⟨W, hW⟩ => mx.forced hf ⟨W, (dis_iff _ W).mp hW⟩
    unique := fun hu => by
      obtain ⟨W, hW, huniq⟩ := mx.unique hu
      exact ⟨W, (dis_iff _ W).mpr hW, fun W' hW' => huniq W' ((dis_iff _ W').mp hW')⟩
    nonMall := fun A ⟨W, hW⟩ => by
      obtain ⟨B, W0, hB, hsat, huniq⟩ := mx.nonMall A ⟨W, (sat_iff A W).mp hW⟩
      exact ⟨B, W0, hB, (sat_iff B W0).mpr hsat, fun W' hW' => huniq W' ((sat_iff B W').mp hW')⟩ }

theorem mall_check {E : Env} (hE : EnvM E) {x : Ms} {tx : Ty} (htx : typeOf x = some tx)
    (hbk : tx.corr.base = .K) {d : Dissat} {s : Bool} (mx : MallSound E x .K d s) :
    MallSound E (.check x) .B d s := by
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.check x) .B W ↔ Sat (restrictEnv E A) x .K W := fun A W => by
    constructor
    · rintro ⟨v, hfr, hv⟩
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R, h1, h2⟩ := h0
      have sk := (correctness_sound (hE.restrict A).toEnvC x tx htx).toK hbk
      obtain ⟨Wk, vk, rest, hW, hok⟩ := sk.run W R h1
      have hR := hok.frame.out (by rw [← hW]; exact h1); subst hR
      cases rest with
      | nil => simp [opCheckSig] at h2
      | cons sig rest' =>
        have hEq := opCheckSig_some h2
        have hr : rest' = [] := by have := congrArg List.length hEq; simp at this; exact this
        subst hr; simp only [List.cons.injEq, and_true] at hEq
        subst hEq
        split at hv
        · rename_i hc; exact ⟨Wk, sig, vk, hW, hok.frame, hc.1, hc.2⟩
        · simp [truthy] at hv
    · rintro ⟨Wk, sig, vk, rfl, hfr, hne, hsig⟩
      refine ⟨[1], fun r => ?_, by decide⟩
      simp [exec, List.append_assoc, hfr (sig :: r), opCheckSig, hne, hsig]
  have dis_iff : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.check x) .B W ↔ Dis (restrictEnv E A) x .K W := fun A W => by
    constructor
    · intro hfr
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R, h1, h2⟩ := h0
      have sk := (correctness_sound (hE.restrict A).toEnvC x tx htx).toK hbk
      obtain ⟨Wk, vk, rest, hW, hok⟩ := sk.run W R h1
      have hR := hok.frame.out (by rw [← hW]; exact h1); subst hR
      cases rest with
      | nil => simp [opCheckSig] at h2
      | cons sig rest' =>
        have hsig0 : sig = [] := by
          simp only [opCheckSig, (hE.restrict A).nFail] at h2
          by_cases hs : sig = []
          · exact hs
          · simp only [↓reduceIte] at h2
            cases hok' : (restrictEnv E A).sigOk vk sig with
            | false => simp [hok', hs] at h2
            | true => simp [hok', hs] at h2
        subst hsig0
        simp only [List.singleton_append, opCheckSig, ↓reduceIte, Option.some.injEq,
          List.cons.injEq, true_and] at h2
        subst h2; exact ⟨Wk, vk, hW, hok.frame⟩
    · rintro ⟨Wk, vk, rfl, hfr⟩ r
      simp [exec, List.append_assoc, hfr ([] :: r), opCheckSig_nil]
  exact {
    signed := fun hs ⟨W, hW⟩ => mx.signed hs ⟨W, (sat_iff _ W).mp hW⟩
    forced := fun hf ⟨W, hW⟩ => mx.forced hf ⟨W, (dis_iff _ W).mp hW⟩
    unique := fun hu => by
      obtain ⟨W, hW, huniq⟩ := mx.unique hu
      exact ⟨W, (dis_iff _ W).mpr hW, fun W' hW' => huniq W' ((dis_iff _ W').mp hW')⟩
    nonMall := fun A ⟨W, hW⟩ => by
      obtain ⟨B, W0, hB, hsat, huniq⟩ := mx.nonMall A ⟨W, (sat_iff A W).mp hW⟩
      exact ⟨B, W0, hB, (sat_iff B W0).mpr hsat, fun W' hW' => huniq W' ((sat_iff B W').mp hW')⟩ }

theorem mall_dupIf {E : Env} (hE : EnvM E) {x : Ms} {tx : Ty} (htx : typeOf x = some tx)
    (hbv : tx.corr.base = .V) (hi : tx.corr.input = .zero)
    {d : Dissat} {s : Bool} (mx : MallSound E x .V d s) :
    MallSound E (.dupIf x) .B (if d = .none then .unique else .unknown) s := by
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.dupIf x) .B W ↔ W = [[1]] ∧ Sat (restrictEnv E A) x .V [] := fun A W => by
    constructor
    · rintro ⟨v, hfr, hv⟩
      have h0 := hfr []; rw [List.append_nil] at h0
      cases W with
      | nil => simp [exec, opDup] at h0
      | cons a r =>
        simp only [exec, opDup, Option.bind_eq_bind, Option.bind_some] at h0
        obtain ⟨c0, s', hEq, hmi, hbr⟩ := branch_some h0
        simp only [List.cons.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
        cases ha : truthy a with
        | false =>
          rw [ha] at hbr; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbr
          have hve : a = v := by simpa using congrArg List.head? hbr
          rw [← hve, ha] at hv; cases hv
        | true =>
          have ha1 : a = [1] := minimal_truthy hmi (hE.restrict A).minIf ha
          subst ha1
          simp only [ha, if_true] at hbr
          have sv := (correctness_sound (hE.restrict A).toEnvC x tx htx).toV hbv
          obtain ⟨Wx, rest', hEq2, hox⟩ := sv.run ([1] :: r) [v] hbr
          have hWx : Wx = [] := by have h' := hox.inp; rw [hi] at h'; exact h'
          subst hWx; simp only [List.nil_append] at hEq2; subst hEq2
          have hout := hox.frame.out hbr
          simp only [List.nil_append] at hout
          have hr : r = [] := by have := congrArg List.length hout; simp at this; exact this
          subst hr
          exact ⟨rfl, hox.frame⟩
    · rintro ⟨rfl, hfr⟩
      exact ⟨[1], fun r => by simpa [exec, opDup, branch_true] using hfr ([1] :: r), by decide⟩
  have dis_eq : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.dupIf x) .B W ↔ W = [[]] := fun A W => by
    constructor
    · intro hfr
      have h0 := hfr []; rw [List.append_nil] at h0
      cases W with
      | nil => simp [exec, opDup] at h0
      | cons a r =>
        simp only [exec, opDup, Option.bind_eq_bind, Option.bind_some] at h0
        obtain ⟨c0, s', hEq, hmi, hbr⟩ := branch_some h0
        simp only [List.cons.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
        cases ha : truthy a with
        | true =>
          have ha1 : a = [1] := minimal_truthy hmi (hE.restrict A).minIf ha
          subst ha1; simp only [ha, if_true] at hbr
          have sv := (correctness_sound (hE.restrict A).toEnvC x tx htx).toV hbv
          obtain ⟨Wx, rest', hEq2, hox⟩ := sv.run ([1] :: r) [[]] hbr
          have hWx : Wx = [] := by have h' := hox.inp; rw [hi] at h'; exact h'
          subst hWx; simp only [List.nil_append] at hEq2; subst hEq2
          have hout := hox.frame.out hbr; simp at hout
        | false =>
          have ha0 : a = [] := minimal_falsy hmi (hE.restrict A).minIf ha
          subst ha0
          rw [ha] at hbr; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbr
          have hr : r = [] := by have := congrArg List.length hbr; simp at this; exact this
          subst hr; rfl
    · rintro rfl r; simp [exec, opDup, branch_false]
  exact {
    signed := fun hs ⟨W, hW⟩ => mx.signed hs ⟨[], ((sat_iff _ W).mp hW).2⟩
    forced := fun hf => by split at hf <;> simp at hf
    unique := fun _ => ⟨[[]], (dis_eq _ _).mpr rfl, fun W' hW' => (dis_eq _ W').mp hW'⟩
    nonMall := fun A ⟨W, hW⟩ => by
      obtain ⟨rfl, hx⟩ := (sat_iff A W).mp hW
      obtain ⟨B, W0, hB, hsat, _⟩ := mx.nonMall A ⟨[], hx⟩
      have hW0 : W0 = [] := by
        have sv := (correctness_sound (hE.restrict B).toEnvC x tx htx).toV hbv
        have h0 := hsat []; rw [List.append_nil] at h0
        obtain ⟨Wx, rest, hEq, hox⟩ := sv.run W0 [] h0
        have hWx : Wx = [] := by have h' := hox.inp; rw [hi] at h'; exact h'
        subst hWx; simp only [List.nil_append] at hEq; subst hEq
        have hout := hox.frame.out h0; simpa using hout.symm
      subst hW0
      exact ⟨B, [[1]], hB, (sat_iff B [[1]]).mpr ⟨rfl, hsat⟩, fun W' hW' => ((sat_iff B W').mp hW').1⟩ }

theorem mall_verify {E : Env} (hE : EnvM E) {x : Ms} {tx : Ty} (htx : typeOf x = some tx)
    (hbb : tx.corr.base = .B) {d : Dissat} {s : Bool} (mx : MallSound E x .B d s) :
    MallSound E (.verify x) .V .none s := by
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.verify x) .V W ↔ Sat (restrictEnv E A) x .B W := fun A W => by
    constructor
    · intro hfr
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R, h1, h2⟩ := h0
      have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbb
      obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run W R h1
      have hR : R = vx :: rest := hok.frame.out (by rw [← hW]; exact h1); subst hR
      simp only [opVerify] at h2; split at h2
      · rename_i hv
        simp only [Option.some.injEq] at h2; subst h2
        rw [List.append_nil] at hW; subst hW
        exact ⟨vx, hok.frame, hv⟩
      · cases h2
    · rintro ⟨v, hfr, hv⟩ r
      simp [exec, hfr r, opVerify, hv]
  exact {
    signed := fun hs ⟨W, hW⟩ => mx.signed hs ⟨W, (sat_iff _ W).mp hW⟩
    forced := fun _ ⟨_, hd⟩ => hd
    unique := fun h => by simp at h
    nonMall := fun A ⟨W, hW⟩ => by
      obtain ⟨B, W0, hB, hsat, huniq⟩ := mx.nonMall A ⟨W, (sat_iff A W).mp hW⟩
      exact ⟨B, W0, hB, (sat_iff B W0).mpr hsat, fun W' hW' => huniq W' ((sat_iff B W').mp hW')⟩ }

private theorem msMatch_head_sig {E : Env} {s : Elem} {ss : List Elem} :
    ∀ ks, msMatch E (s :: ss) ks = true → ∃ k, E.sigOk k s = true
  | [], h => by simp [msMatch] at h
  | k :: ks, h => by
    unfold msMatch at h; split at h
    · rename_i hc; exact ⟨k, hc.2⟩
    · exact msMatch_head_sig ks h

/-- Every satisfying witness of a `oneNonZero` or `anyNonZero` fragment has a ≤520-byte head
(hence `OP_SIZE OP_0NOTEQUAL` succeeds with 4-byte `CScriptNum`). -/
private theorem sat_head_len_le {E : Env} (hE : EnvM E) :
    ∀ (φ : Ms) (t : Ty), typeOf φ = some t →
      (t.corr.input = .oneNonZero ∨ t.corr.input = .anyNonZero) →
      ∀ a W', Sat E φ t.corr.base (a :: W') → a.length ≤ 520
  | .tru, t, ht, hin, _, _, _ => by
    simp [typeOf] at ht; subst ht; rcases hin with h | h <;> simp [Ty.TRUE, Correctness.TRUE] at h
  | .fls, t, ht, hin, _, _, _ => by
    simp [typeOf] at ht; subst ht; rcases hin with h | h <;> simp [Ty.FALSE, Correctness.FALSE] at h
  | .pkK k, t, ht, _, a, W', hsat => by
    simp [typeOf] at ht; subst ht
    obtain ⟨Wk, sig, v, hEq, hfr, _, hsig⟩ := hsat
    have hWk : Wk = [] := frame_eq_nil_of_zero (E := E) (out := [k]) (fun _ => rfl) hfr rfl
    subst hWk; simp only [List.nil_append, List.cons.injEq] at hEq
    obtain ⟨rfl, _⟩ := hEq
    exact (hE.sig_len v a hsig).1
  | .pkH k, t, ht, _, a, W', hsat => by
    simp [typeOf] at ht; subst ht
    obtain ⟨Wk, sig, v, hEq, hfr, _, hsig⟩ := hsat
    obtain ⟨rfl, rfl⟩ := pkH_frame_eq hE hfr
    simp only [List.singleton_append, List.cons.injEq] at hEq
    obtain ⟨rfl, _⟩ := hEq
    exact (hE.sig_len a sig hsig).2
  | .after _, t, ht, hin, _, _, _ | .older _, t, ht, hin, _, _, _ => by
    simp only [typeOf] at ht; split at ht
    · simp at ht; subst ht; rcases hin with h | h <;> simp [Ty.time, Correctness.time] at h
    · cases ht
  | .hash kind h, t, ht, _, a, W', hsat => by
    simp [typeOf] at ht; subst ht
    obtain ⟨v, hfr, _⟩ := hsat
    have h0 := hfr []; rw [List.append_nil] at h0
    rw [exec_hash] at h0; split at h0
    · omega
    · cases h0
  | .multi k keys, t, ht, _, a, W', hsat => by
    simp only [typeOf] at ht; split at ht
    · rename_i hk; simp at ht; subst ht
      obtain ⟨v, hfr, hv⟩ := hsat
      have h0 := hfr []; rw [List.append_nil] at h0
      simp only [exec, opCheckMultisig] at h0; split at h0
      · cases h0
      · rename_i hge
        obtain ⟨v1, hcore, hEq⟩ := Option.map_eq_some_iff.mp h0
        have hdrop : (a :: W').drop (k + 1) = [] := by
          have hl := congrArg List.length hEq; simp only [List.length_cons, List.length_append,
            List.length_nil] at hl
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hlen : (a :: W').length = k + 1 := by
          have : ((a :: W').drop (k + 1)).length = (a :: W').length - (k + 1) := List.length_drop
          rw [hdrop] at this; simp at this hge ⊢; omega
        have hv1 : v1 = v := by simp at hEq; exact hEq.1
        subst hv1
        have htake : (a :: W').take (k + 1) = a :: W' := List.take_of_length_le (by omega)
        rw [htake] at hcore
        have hok : msMatch E ((a :: W').take k) keys.reverse = true := by
          have := multisigCore_some hcore; rw [this] at hv
          split at hv
          · assumption
          · simp [truthy] at hv
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        simp only [List.take_succ_cons] at hok
        obtain ⟨key, hsig⟩ := msMatch_head_sig keys.reverse hok
        exact (hE.sig_len key a hsig).1
    · cases ht
  | .multiA _ _, t, ht, hin, _, _, _ => by
    simp only [typeOf] at ht; split at ht
    · simp at ht; subst ht; rcases hin with h | h <;> simp [Ty.multiA, Correctness.multiA] at h
    · cases ht
  | .alt x, t, ht, hin, _, _, _ => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, _, hc⟩ := ht
    have hcc := lift1_c hc; unfold Correctness.castAlt at hcc
    cases h : tx.corr.base <;> simp [h] at hcc
    rcases hin with h1 | h1 <;> rw [← hcc] at h1 <;> simp at h1
  | .swap x, t, ht, hin, _, _, _ => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, _, hc⟩ := ht
    have hcc := lift1_c hc; unfold Correctness.castSwap at hcc
    cases h : tx.corr.base <;> simp [h] at hcc
    cases hi : tx.corr.input <;> simp [hi] at hcc <;>
      (rcases hin with h1 | h1 <;> rw [← hcc] at h1 <;> simp at h1)
  | .check x, t, ht, hin, a, W', hsat => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have hcc := lift1_c hc; unfold Correctness.castCheck at hcc
    cases hbk : tx.corr.base <;> simp [hbk] at hcc
    have hin' : tx.corr.input = .oneNonZero ∨ tx.corr.input = .anyNonZero := by
      rcases hin with h1 | h1 <;> rw [← hcc] at h1 <;> simp at h1 <;> simp [h1]
    have hbb : t.corr.base = .B := by rw [← hcc]
    rw [hbb] at hsat
    obtain ⟨v, hfr, hv⟩ := hsat
    have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h0
    obtain ⟨R, h1, h2⟩ := h0
    have sk := (correctness_sound hE.toEnvC x tx htx).toK hbk
    obtain ⟨Wk, vk, rest, hW, hok⟩ := sk.run (a :: W') R h1
    have hR := hok.frame.out (by rw [← hW]; exact h1); subst hR
    cases rest with
    | nil => simp [opCheckSig] at h2
    | cons sig rest' =>
      have hEq := opCheckSig_some h2
      have hr : rest' = [] := by have := congrArg List.length hEq; simp at this; exact this
      subst hr; simp only [List.cons.injEq, and_true] at hEq; subst hEq
      split at hv
      · rename_i hsig
        exact sat_head_len_le hE x tx htx hin' a W' (by rw [hbk]; exact ⟨Wk, sig, vk, hW, hok.frame, hsig.1, hsig.2⟩)
      · simp [truthy] at hv
  | .dupIf x, t, ht, _, a, W', hsat => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have hcc := lift1_c hc; unfold Correctness.castDupIf at hcc
    cases hbv : tx.corr.base <;> simp [hbv] at hcc
    cases hi : tx.corr.input <;> simp [hi] at hcc
    have hbb : t.corr.base = .B := by rw [← hcc]
    rw [hbb] at hsat
    obtain ⟨v, hfr, hv⟩ := hsat
    have h0 := hfr []; rw [List.append_nil] at h0
    simp only [exec, opDup, Option.bind_eq_bind, Option.bind_some] at h0
    obtain ⟨c0, s', hEq, hmi, _⟩ := branch_some h0
    simp only [List.cons.injEq] at hEq; obtain ⟨rfl, _⟩ := hEq
    rcases hmi hE.minIf with rfl | rfl <;> decide
  | .verify x, t, ht, hin, a, W', hsat => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have hcc := lift1_c hc; unfold Correctness.castVerify at hcc
    cases hbb : tx.corr.base <;> simp [hbb] at hcc
    have hin' : tx.corr.input = .oneNonZero ∨ tx.corr.input = .anyNonZero := by
      rcases hin with h1 | h1 <;> rw [← hcc] at h1 <;> simp at h1 <;> simp [h1]
    have hbv : t.corr.base = .V := by rw [← hcc]
    rw [hbv] at hsat
    have h0 := hsat []; simp only [exec, List.append_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h0
    obtain ⟨R, h1, h2⟩ := h0
    have sb := (correctness_sound hE.toEnvC x tx htx).toB hbb
    obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run (a :: W') R h1
    have hR : R = vx :: rest := hok.frame.out (by rw [← hW]; exact h1); subst hR
    simp only [opVerify] at h2; split at h2
    · rename_i hv
      simp only [Option.some.injEq] at h2; subst h2
      rw [List.append_nil] at hW; subst hW
      exact sat_head_len_le hE x tx htx hin' a W' (by rw [hbb]; exact ⟨vx, hok.frame, hv⟩)
    · cases h2
  | .nonZero x, t, ht, hin, a, W', hsat => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have hcc := lift1_c hc; unfold Correctness.castNonZero at hcc
    split at hcc; · cases hcc
    · cases hbb : tx.corr.base <;> simp [hbb] at hcc
      have hin' : tx.corr.input = .oneNonZero ∨ tx.corr.input = .anyNonZero := by
        rcases hin with h1 | h1 <;> rw [← hcc] at h1 <;> simp at h1 <;> simp [h1]
      have htb : t.corr.base = .B := by rw [← hcc]
      rw [htb] at hsat
      obtain ⟨v, hfr, hv⟩ := hsat
      have h0 := hfr []; rw [List.append_nil] at h0
      simp only [exec, opSize, op0NotEqual, opNum1, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.map_eq_some_iff] at h0
      obtain ⟨R1, ⟨len, hdec, rfl⟩, hbr⟩ := h0
      cases hnz : (len != 0) with
      | false =>
        have h0e : encodeNum (boolNum (len != 0)) = [] := by rw [hnz]; exact encodeNum_zero
        rw [h0e, branch_false] at hbr
        simp only [Option.some.injEq] at hbr
        have hlen : len = a.length := by
          have := decodeNum_some hdec; rw [decRaw_encodeNat] at this; exact this.symm
        have ha0 : a = [] := by
          have : a.length = 0 := by
            rw [hlen] at hnz; simp only [bne_eq_false_iff_eq, Int.natCast_eq_zero] at hnz; exact hnz
          exact List.eq_nil_of_length_eq_zero this
        have hve : a = v := by simpa using congrArg List.head? hbr
        rw [← hve, ha0] at hv; simp [truthy] at hv
      | true =>
        have h1e : encodeNum (boolNum (len != 0)) = [1] := by rw [hnz]; exact encodeNum_one
        rw [h1e, branch_true] at hbr
        have sb := (correctness_sound hE.toEnvC x tx htx).toB hbb
        obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run (a :: W') [v] hbr
        have hout := hok.frame.out (by rw [← hW]; exact hbr)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hout
        subst hW; subst hout
        exact sat_head_len_le hE x tx htx hin' a W' (by rw [hbb]; exact ⟨v, hok.frame, hv⟩)
  | .zeroNotEqual x, t, ht, hin, a, W', hsat => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have hcc := lift1_c hc; unfold Correctness.castZeroNotEqual at hcc
    cases hbb : tx.corr.base <;> simp [hbb] at hcc
    have hin' : tx.corr.input = .oneNonZero ∨ tx.corr.input = .anyNonZero := by
      rcases hin with h1 | h1 <;> rw [← hcc] at h1 <;> simp at h1 <;> simp [h1]
    have htb : t.corr.base = .B := by rw [← hcc]
    rw [htb] at hsat
    obtain ⟨v, hfr, hv⟩ := hsat
    have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h0
    obtain ⟨R, h1, h2⟩ := h0
    have sb := (correctness_sound hE.toEnvC x tx htx).toB hbb
    obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run (a :: W') R h1
    have hR : R = vx :: rest := hok.frame.out (by rw [← hW]; exact h1); subst hR
    simp only [op0NotEqual, opNum1, Option.map_eq_some_iff] at h2
    obtain ⟨i, hi, hEq⟩ := h2
    have hr : rest = [] := by have := congrArg List.length hEq; simp at this; exact this
    subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hEq
    subst hW; subst hEq
    rw [encodeNum_bool_truthy] at hv
    exact sat_head_len_le hE x tx htx hin' a W'
      (by rw [hbb]; exact ⟨vx, hok.frame, truthy_of_decode hi (by simpa using hv)⟩)
  | .andV x y, t, ht, hin, a, W', hsat => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, ty, hty, hc⟩ := ht
    have hcc := lift2_c hc; unfold Correctness.andV at hcc
    have hcase : (tx.corr.input = .zero ∧ (ty.corr.input = .oneNonZero ∨ ty.corr.input = .anyNonZero)) ∨
        (tx.corr.input = .oneNonZero ∨ tx.corr.input = .anyNonZero) := by
      have hin0 : Correctness.andInput tx.corr.input ty.corr.input = .oneNonZero ∨
          Correctness.andInput tx.corr.input ty.corr.input = .anyNonZero := by
        cases h1 : tx.corr.base <;> cases h2 : ty.corr.base <;> simp [h1, h2] at hcc <;>
          (rcases hin with h | h <;> rw [← hcc] at h <;> simp at h <;> simp [h])
      cases h1 : tx.corr.input <;> cases h2 : ty.corr.input <;>
        simp [h1, h2, Correctness.andInput] at hin0 ⊢
    have hsplit : ∃ Wx Wy, a :: W' = Wx ++ Wy ∧ Sat E x tx.corr.base Wx ∧ Sat E y ty.corr.base Wy := by
      cases hbx : tx.corr.base with
      | V =>
        have sx := (correctness_sound hE.toEnvC x tx htx).toV hbx
        cases hby : ty.corr.base with
        | B =>
          simp only [hbx, hby, Option.map_some, Option.some.injEq] at hcc
          have htb : t.corr.base = .B := by rw [← hcc]
          rw [htb] at hsat; obtain ⟨v, hfr, hv⟩ := hsat
          have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
            Option.bind_eq_some_iff] at h0
          obtain ⟨R, h1, h2⟩ := h0
          obtain ⟨Wx, rest1, hW, hox⟩ := sx.run (a :: W') R h1
          have hR : R = rest1 := by simpa using hox.frame.out (by rw [← hW]; exact h1)
          subst hR
          have sy := (correctness_sound hE.toEnvC y ty hty).toB hby
          obtain ⟨Wy, vy, rest, hR2, hoy⟩ := sy.run R [v] h2
          have hout := hoy.frame.out (by rw [← hR2]; exact h2)
          have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
          subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hR2 hout
          subst hR2; subst hout
          exact ⟨Wx, R, hW, hox.frame, ⟨v, hoy.frame, hv⟩⟩
        | K =>
          simp only [hbx, hby, Option.map_some, Option.some.injEq] at hcc
          have htb : t.corr.base = .K := by rw [← hcc]
          rw [htb] at hsat; obtain ⟨Wk, sig, v, hEq, hfr, hne, hsig⟩ := hsat
          have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
            Option.bind_eq_some_iff] at h0
          obtain ⟨R, h1, h2⟩ := h0
          obtain ⟨Wx, rest1, hW, hox⟩ := sx.run Wk R h1
          have hR : R = rest1 := by simpa using hox.frame.out (by rw [← hW]; exact h1)
          subst hR
          have sy := (correctness_sound hE.toEnvC y ty hty).toK hby
          obtain ⟨Wy, vy, rest, hR2, hoy⟩ := sy.run R [v] h2
          have hout := hoy.frame.out (by rw [← hR2]; exact h2)
          have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
          subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hR2 hout
          subst hR2; subst hout
          exact ⟨Wx, R ++ [sig], by rw [hEq, hW, List.append_assoc],
            hox.frame, ⟨R, sig, v, rfl, hoy.frame, hne, hsig⟩⟩
        | V =>
          simp only [hbx, hby, Option.map_some, Option.some.injEq] at hcc
          have htb : t.corr.base = .V := by rw [← hcc]
          rw [htb] at hsat
          have h0 := hsat []; simp only [exec, List.append_nil, Option.bind_eq_bind,
            Option.bind_eq_some_iff] at h0
          obtain ⟨R, h1, h2⟩ := h0
          obtain ⟨Wx, rest1, hW, hox⟩ := sx.run (a :: W') R h1
          have hR : R = rest1 := by simpa using hox.frame.out (by rw [← hW]; exact h1)
          subst hR
          have sy := (correctness_sound hE.toEnvC y ty hty).toV hby
          obtain ⟨Wy, rest, hR2, hoy⟩ := sy.run R [] h2
          have hout := hoy.frame.out (by rw [← hR2]; exact h2)
          have hr : rest = [] := by simpa using hout.symm
          subst hr; simp only [List.append_nil] at hR2; subst hR2
          exact ⟨Wx, R, hW, hox.frame, hoy.frame⟩
        | W => simp [hbx, hby] at hcc
      | B | K | W => simp [hbx] at hcc
    obtain ⟨Wx, Wy, hEq, hsx, hsy⟩ := hsplit
    have hbx : tx.corr.base = .V := by
      cases h : tx.corr.base <;> simp [h] at hcc; rfl
    rcases hcase with ⟨hzx, hiny⟩ | hinx
    · have hWx : Wx = [] := by
        rw [hbx] at hsx
        have sx := (correctness_sound hE.toEnvC x tx htx).toV hbx
        have h0 := hsx []; rw [List.append_nil] at h0
        obtain ⟨Wx', rest, hW, hox⟩ := sx.run Wx [] h0
        have h1 : Wx' = [] := by have h' := hox.inp; rw [hzx] at h'; exact h'
        subst h1; simp only [List.nil_append] at hW; subst hW
        have hout := hox.frame.out h0; simpa using hout.symm
      subst hWx; simp only [List.nil_append] at hEq; subst hEq
      exact sat_head_len_le hE y ty hty hiny a W' hsy
    · have hWne : Wx ≠ [] := by
        rw [hbx] at hsx
        have sx := (correctness_sound hE.toEnvC x tx htx).toV hbx
        have h0 := hsx []; rw [List.append_nil] at h0
        obtain ⟨Wx', rest, hW, hox⟩ := sx.run Wx [] h0
        have hout := hox.frame.out (by rw [← hW]; exact h0)
        have hr : rest = [] := by simpa using hout.symm
        subst hr; rw [List.append_nil] at hW; subst hW
        exact hox.inp.ne_nil hinx
      cases Wx with
      | nil => exact absurd rfl hWne
      | cons w Wx' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        obtain ⟨rfl, _⟩ := hEq
        exact sat_head_len_le hE x tx htx hinx a Wx' hsx
  | .andB x y, t, ht, hin, a, W', hsat => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, ty, hty, hc⟩ := ht
    have hcc := lift2_c hc; unfold Correctness.andB at hcc
    cases hbx : tx.corr.base <;> cases hby : ty.corr.base <;> simp [hbx, hby] at hcc
    have htb : t.corr.base = .B := by rw [← hcc]
    rw [htb] at hsat
    have hynnz : ty.corr.input ≠ .oneNonZero ∧ ty.corr.input ≠ .anyNonZero :=
      (type_sanity hty).2.2.1 hby
    have hinx : tx.corr.input = .oneNonZero ∨ tx.corr.input = .anyNonZero := by
      have hin0 : Correctness.andInput tx.corr.input ty.corr.input = .oneNonZero ∨
          Correctness.andInput tx.corr.input ty.corr.input = .anyNonZero := by
        rcases hin with h | h <;> rw [← hcc] at h <;> simp at h <;> simp [h]
      cases h1 : tx.corr.input <;> cases h2 : ty.corr.input <;>
        simp [h1, h2, Correctness.andInput] at hin0 hynnz ⊢
    obtain ⟨v, hfr, hv⟩ := hsat
    have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h0
    obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h0
    have sx := (correctness_sound hE.toEnvC x tx htx).toB hbx
    obtain ⟨Wx, vx, rest1, hW, hox⟩ := sx.run (a :: W') R1 h1
    have hR1 := hox.frame.out (by rw [← hW]; exact h1); subst hR1
    have sy := (correctness_sound hE.toEnvC y ty hty).toW hby
    obtain ⟨Wy, side, vy, rest, hR2, hoy⟩ := sy.run vx rest1 R2 h2
    have hR2' := hoy.frame.out (by rw [← hR2]; exact h2); subst hR2'
    have hcomm : ∀ a b : Int, boolNum (a != 0 && b != 0) = boolNum (b != 0 && a != 0) := by
      intro x1 x2; simp [Bool.and_comm]
    rw [opBoolAnd, opNum2_wOut hcomm] at h3
    obtain ⟨ix, iy, hdx, _, hEq⟩ := opNum2_some h3
    have hv' : v = encodeNum (boolNum (ix != 0 && iy != 0)) := by simp at hEq; exact hEq.1
    subst hv'
    rw [encodeNum_bool_truthy, Bool.and_eq_true] at hv
    have hvx : truthy vx = true := truthy_of_decode hdx (by simpa using hv.1)
    have hWne : Wx ≠ [] := hox.inp.ne_nil hinx
    cases Wx with
    | nil => exact absurd rfl hWne
    | cons w Wx' =>
      simp only [List.cons_append, List.cons.injEq] at hW
      obtain ⟨rfl, _⟩ := hW
      exact sat_head_len_le hE x tx htx hinx a Wx' (by rw [hbx]; exact ⟨vx, hox.frame, hvx⟩)
  | .orB x z, t, ht, hin, _, _, _ => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, _, tz, _, hc⟩ := ht
    have hcc := lift2_c hc; unfold Correctness.orB at hcc
    split at hcc; · cases hcc
    split at hcc; · cases hcc
    cases h1 : tx.corr.base <;> cases h2 : tz.corr.base <;> simp [h1, h2] at hcc
    cases hx : tx.corr.input <;> cases hz : tz.corr.input <;>
      (rcases hin with h | h <;> rw [← hcc] at h <;> simp [Correctness.orBInput, hx, hz] at h)
  | .orD x z, t, ht, hin, _, _, _ => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, _, tz, _, hc⟩ := ht
    have hcc := lift2_c hc; unfold Correctness.orD at hcc
    split at hcc; · cases hcc
    split at hcc; · cases hcc
    cases h1 : tx.corr.base <;> cases h2 : tz.corr.base <;> simp [h1, h2] at hcc
    cases hx : tx.corr.input <;> cases hz : tz.corr.input <;>
      (rcases hin with h | h <;> rw [← hcc] at h <;> simp [Correctness.orDInput, hx, hz] at h)
  | .orC x z, t, ht, hin, _, _, _ => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, _, tz, _, hc⟩ := ht
    have hcc := lift2_c hc; unfold Correctness.orC at hcc
    split at hcc; · cases hcc
    split at hcc; · cases hcc
    cases h1 : tx.corr.base <;> cases h2 : tz.corr.base <;> simp [h1, h2] at hcc
    cases hx : tx.corr.input <;> cases hz : tz.corr.input <;>
      (rcases hin with h | h <;> rw [← hcc] at h <;> simp [Correctness.orDInput, hx, hz] at h)
  | .orI x z, t, ht, hin, _, _, _ => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, _, tz, _, hc⟩ := ht
    have hcc := lift2_c hc; unfold Correctness.orI at hcc
    cases h1 : tx.corr.base <;> cases h2 : tz.corr.base <;> simp [h1, h2] at hcc <;>
      (cases hx : tx.corr.input <;> cases hz : tz.corr.input <;>
        (rcases hin with h | h <;> rw [← hcc] at h <;> simp [hx, hz] at h))
  | .andOr x y z, t, ht, hin, _, _, _ => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, _, ty, _, tz, _, hc⟩ := ht
    have hcc : Correctness.andOr tx.corr ty.corr tz.corr = some t.corr := by
      unfold Ty.andOr at hc; cases h0 : Correctness.andOr tx.corr ty.corr tz.corr with
      | none => simp [h0] at hc | some c' => simp [h0] at hc; subst hc; rfl
    unfold Correctness.andOr at hcc
    split at hcc; · cases hcc
    split at hcc; · cases hcc
    cases h1 : tx.corr.base <;> cases h2 : ty.corr.base <;> cases h3 : tz.corr.base <;>
      simp [h1, h2, h3] at hcc <;>
      (cases hx : tx.corr.input <;> cases hy : ty.corr.input <;> cases hz : tz.corr.input <;>
        (rcases hin with h | h <;> rw [← hcc] at h <;> simp [Correctness.andOrInput, hx, hy, hz] at h))
  | .thresh k xs, t, ht, hin, _, _, _ => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨ts, _, hth⟩ := ht; split at hth
    · unfold Ty.threshold Correctness.threshold at hth
      dsimp only at hth; split at hth
      · simp at hth
      · simp at hth; subst hth
        dsimp only at hin
        rcases hin with h | h <;> split at h <;> cases h
    · cases hth

theorem mall_nonZero {E : Env} (hE : EnvM E) {x : Ms} {tx : Ty} (htx : typeOf x = some tx)
    (hbb : tx.corr.base = .B) (hin : tx.corr.input = .oneNonZero ∨ tx.corr.input = .anyNonZero)
    {d : Dissat} {s : Bool} (mx : MallSound E x .B d s) :
    MallSound E (.nonZero x) .B (if d = .none then .unique else .unknown) s := by
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.nonZero x) .B W ↔ Sat (restrictEnv E A) x .B W := fun A W => by
    constructor
    · rintro ⟨v, hfr, hv⟩
      have h0 := hfr []; rw [List.append_nil] at h0
      cases W with
      | nil => simp [exec, opSize] at h0
      | cons a r =>
        simp only [exec, opSize, op0NotEqual, opNum1, Option.bind_eq_bind, Option.bind_some,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at h0
        obtain ⟨R1, ⟨len, hdec, rfl⟩, hbr⟩ := h0
        cases hnz : (len != 0) with
        | false =>
          have h0e : encodeNum (boolNum (len != 0)) = [] := by rw [hnz]; exact encodeNum_zero
          rw [h0e, branch_false] at hbr
          simp only [Option.some.injEq] at hbr
          have hlen : len = a.length := by
            have := decodeNum_some hdec; rw [decRaw_encodeNat] at this; exact this.symm
          have ha0 : a = [] := by
            have : a.length = 0 := by
              rw [hlen] at hnz; simp only [bne_eq_false_iff_eq, Int.natCast_eq_zero] at hnz; exact hnz
            exact List.eq_nil_of_length_eq_zero this
          have hve : a = v := by simpa using congrArg List.head? hbr
          rw [← hve, ha0] at hv; simp [truthy] at hv
        | true =>
          have h1e : encodeNum (boolNum (len != 0)) = [1] := by rw [hnz]; exact encodeNum_one
          rw [h1e, branch_true] at hbr
          have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbb
          obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run (a :: r) [v] hbr
          have hout := hok.frame.out (by rw [← hW]; exact hbr)
          have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
          subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hout
          subst hW; subst hout
          exact ⟨v, hok.frame, hv⟩
    · rintro ⟨v, hfr, hv⟩
      have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbb
      have h0 := hfr []; rw [List.append_nil] at h0
      obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run W [v] h0
      have hout := hok.frame.out (by rw [← hW]; exact h0)
      have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
      subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hout
      subst hW; subst hout
      have ⟨a, t, hWcons, hane⟩ : ∃ a t, W = a :: t ∧ a ≠ [] := by
        rcases hin with hi | hi <;> have h' := hok.inp <;> rw [hi] at h' <;> exact h'.2 hv
      subst hWcons
      have hlen : a.length ≤ 520 := sat_head_len_le (hE.restrict A) x tx htx hin a t (by rw [hbb]; exact ⟨v, hfr, hv⟩)
      have hdec : decodeNum (encodeNum a.length) = some a.length := decodeNum_encodeNat (by omega)
      have hne0 : ((a.length : Int) != 0) = true := by
        simp only [bne_iff_ne, ne_eq, Int.natCast_eq_zero]
        intro h0'; exact hane (List.eq_nil_of_length_eq_zero h0')
      refine ⟨v, fun r => ?_, hv⟩
      simp only [exec, List.cons_append, opSize, op0NotEqual, opNum1, Option.bind_eq_bind,
        Option.bind_some, hdec, Option.pure_def, Option.map_some, hne0, boolNum, ↓reduceIte,
        encodeNum_one, branch_true]
      exact hfr r
  exact {
    signed := fun hs ⟨W, hW⟩ => mx.signed hs ⟨W, (sat_iff _ W).mp hW⟩
    forced := fun hf => by split at hf <;> simp at hf
    unique := fun hu => by
      have hd : d = .none := by
        split at hu
        · assumption
        · cases hu
      refine ⟨[[]], fun r => by
        simp [exec, opSize, op0NotEqual, opNum1, encodeNum_zero, decodeNum_nil, boolNum, branch_false],
        fun W' hfr' => ?_⟩
      have h0 := hfr' []; rw [List.append_nil] at h0
      cases W' with
      | nil => simp [exec, opSize] at h0
      | cons a r =>
        simp only [exec, opSize, op0NotEqual, opNum1, Option.bind_eq_bind, Option.bind_some,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at h0
        obtain ⟨R1, ⟨len, hdec, rfl⟩, hbr⟩ := h0
        cases hnz : (len != 0) with
        | false =>
          have h0e : encodeNum (boolNum (len != 0)) = [] := by rw [hnz]; exact encodeNum_zero
          rw [h0e, branch_false] at hbr
          simp only [Option.some.injEq] at hbr
          have hEq : a = [] ∧ r = [] := by simpa using hbr
          rw [hEq.1, hEq.2]
        | true =>
          have h1e : encodeNum (boolNum (len != 0)) = [1] := by rw [hnz]; exact encodeNum_one
          rw [h1e, branch_true] at hbr
          have sb := (correctness_sound hE.zero.toEnvC x tx htx).toB hbb
          obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run (a :: r) [[]] hbr
          have hout := hok.frame.out (by rw [← hW]; exact hbr)
          have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
          subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hout
          subst hW; subst hout
          exact False.elim (mx.forced hd ⟨a :: r, hok.frame⟩)
    nonMall := fun A ⟨W, hW⟩ => by
      obtain ⟨B, W0, hB, hsat, huniq⟩ := mx.nonMall A ⟨W, (sat_iff A W).mp hW⟩
      exact ⟨B, W0, hB, (sat_iff B W0).mpr hsat, fun W' hW' => huniq W' ((sat_iff B W').mp hW')⟩ }

private theorem decSM_ne_zero_of_truthy : ∀ v : Elem, truthy v = true → (decSM v).2 ≠ 0
  | [], h => by simp [truthy] at h
  | [b], h => by
    simp only [truthy, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [decSM]
    have h1 : b.val ≠ 0 := fun h0 => h.1 (Fin.ext h0)
    have h2 : b.val ≠ 128 := fun h0 => h.2 (Fin.ext h0)
    omega
  | b :: c :: r, h => by
    simp only [truthy, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    simp only [decSM]
    rcases h with h1 | h2
    · have : b.val ≠ 0 := fun h0 => h1 (Fin.ext h0); omega
    · have := decSM_ne_zero_of_truthy (c :: r) h2; omega

theorem decRaw_ne_zero_of_truthy {v : Elem} (h : truthy v = true) : decRaw v ≠ 0 := by
  have hm := decSM_ne_zero_of_truthy v h
  unfold decRaw; split <;> omega

theorem mall_zeroNotEqual {E : Env} (hE : EnvM E) {x : Ms} {tx : Ty} (htx : typeOf x = some tx)
    (hbb : tx.corr.base = .B) {d : Dissat} {s : Bool} (mx : MallSound E x .B d s) :
    MallSound E (.zeroNotEqual x) .B d s := by
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.zeroNotEqual x) .B W ↔ Sat (restrictEnv E A) x .B W := fun A W => by
    constructor
    · rintro ⟨v, hfr, hv⟩
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R, h1, h2⟩ := h0
      have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbb
      obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run W R h1
      have hR : R = vx :: rest := hok.frame.out (by rw [← hW]; exact h1); subst hR
      simp only [op0NotEqual, opNum1, Option.map_eq_some_iff] at h2
      obtain ⟨i, hi, hEq⟩ := h2
      have hr : rest = [] := by have := congrArg List.length hEq; simp at this; exact this
      subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hEq
      subst hW; subst hEq
      rw [encodeNum_bool_truthy] at hv
      exact ⟨vx, hok.frame, truthy_of_decode hi (by simpa using hv)⟩
    · rintro ⟨v, hfr, hv⟩
      have hlen : v.length ≤ 4 := (bw_len_le_4 (hE.restrict A) x tx htx).1 hbb W v hfr
      have hdec : decodeNum v = some (decRaw v) := decodeNum_of_len4 hlen
      have hne : (decRaw v != 0) = true := by
        simp [bne_iff_ne, decRaw_ne_zero_of_truthy hv]
      refine ⟨[1], fun r => ?_, by decide⟩
      simp only [exec, Option.bind_eq_bind, hfr r, Option.bind_some, List.singleton_append,
        op0NotEqual, opNum1, hdec, Option.map_some, hne, boolNum, ↓reduceIte, encodeNum_one]
  have dis_iff : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.zeroNotEqual x) .B W ↔ Dis (restrictEnv E A) x .B W := fun A W => by
    constructor
    · intro hfr
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R, h1, h2⟩ := h0
      have sb := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbb
      obtain ⟨Wx, vx, rest, hW, hok⟩ := sb.run W R h1
      have hR : R = vx :: rest := hok.frame.out (by rw [← hW]; exact h1); subst hR
      simp only [op0NotEqual, opNum1, Option.map_eq_some_iff] at h2
      obtain ⟨i, hi, hEq⟩ := h2
      have hr : rest = [] := by have := congrArg List.length hEq; simp at this; exact this
      subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hEq
      subst hW
      have hi0 : i = 0 := by
        have := encodeNum_bool_truthy (i != 0); rw [hEq] at this
        simp [truthy] at this; exact this
      have hvf : truthy vx = false := by
        cases htv : truthy vx with
        | false => rfl
        | true =>
          have h1 := decRaw_ne_zero_of_truthy htv
          rw [decodeNum_some hi, hi0] at h1; exact absurd rfl h1
      rw [hok.zero (hE.restrict A).minIf hvf] at hok
      exact hok.frame
    · intro hfr r
      simp [exec, hfr r, op0NotEqual, opNum1, decodeNum_nil, boolNum, encodeNum_zero]
  exact {
    signed := fun hs ⟨W, hW⟩ => mx.signed hs ⟨W, (sat_iff _ W).mp hW⟩
    forced := fun hf ⟨W, hW⟩ => mx.forced hf ⟨W, (dis_iff _ W).mp hW⟩
    unique := fun hu => by
      obtain ⟨W, hW, huniq⟩ := mx.unique hu
      exact ⟨W, (dis_iff _ W).mpr hW, fun W' hW' => huniq W' ((dis_iff _ W').mp hW')⟩
    nonMall := fun A ⟨W, hW⟩ => by
      obtain ⟨B, W0, hB, hsat, huniq⟩ := mx.nonMall A ⟨W, (sat_iff A W).mp hW⟩
      exact ⟨B, W0, hB, (sat_iff B W0).mpr hsat, fun W' hW' => huniq W' ((sat_iff B W').mp hW')⟩ }

end TypeSystem

