import TypeSystem.Multi
/-!
# Correctness soundness for wrappers, combinators, `thresh`, and `typeOf`

Proves `Sound E φ t.corr` for every wrapper and combinator, the main inductive
soundness theorem `correctness_sound`, the top-level Bitcoin Script soundness
corollary `miniscript_sound`, and all upstream `Type::sanity_checks` invariants.
-/
namespace TypeSystem

/-! ### Leaf fragments -/

section Leaves
variable {E : Env}

private theorem sound_tru : Sound E .tru Correctness.TRUE := Sound.ofB rfl {
  run := fun S S' h => by
    simp only [exec, Option.some.injEq] at h; subst h
    exact ⟨[], [1], S, rfl, fun r => rfl, rfl, fun _ _ => rfl,
      fun _ h => absurd h (by decide), fun _ => trivial⟩
  dis := fun h => absurd h (by decide) }

private theorem sound_fls : Sound E .fls Correctness.FALSE := Sound.ofB rfl {
  run := fun S S' h => by
    simp only [exec, Option.some.injEq] at h; subst h
    exact ⟨[], [], S, rfl, fun r => rfl, rfl, fun _ h => absurd h (by decide),
      fun _ _ => rfl, fun h => absurd h (by decide)⟩
  dis := fun _ => ⟨[], by simp, fun r => rfl⟩ }

private theorem sound_pkK (hE : EnvC E) (k : Elem) : Sound E (.pkK k) Correctness.pkK := Sound.ofK rfl {
  run := fun S S' h => by
    simp only [exec, Option.some.injEq] at h; subst h
    refine ⟨[], k, S, rfl, fun r => rfl, fun sig => ⟨rfl, fun hs => ?_⟩, fun sig hs => ?_⟩
    · exact ⟨sig, [], rfl, truthy_ne_nil (hE.sig_truthy _ _ hs).1⟩
    · exact ⟨sig, by simp, hs⟩
  dis := fun _ => ⟨[], k, by simp, fun r => rfl⟩ }

private theorem sound_pkH (hE : EnvC E) (k : Elem) : Sound E (.pkH k) Correctness.pkH := Sound.ofK rfl {
  run := fun S S' h => by
    cases S with
    | nil => simp [exec, opDup] at h
    | cons a r =>
      rw [exec_pkH] at h
      split at h
      · rename_i hk
        refine ⟨[a], a, r, rfl, fun r' => ?_, fun sig => ⟨by simp, fun hs => ?_⟩,
          fun sig hs => ?_⟩
        · simp [exec_pkH, hk]
        · exact ⟨a, [sig], rfl, truthy_ne_nil (hE.sig_truthy _ _ hs).2⟩
        · exact ⟨a, sig, by simp, hk.symm, hs⟩
      · cases h
  dis := fun _ => ⟨[k], k, by simp [Pub, keysOf], fun r => by simp [exec_pkH]⟩ }

private theorem sound_after {n : Nat} (hn : 1 ≤ n) : Sound E (.after n) Correctness.time := Sound.ofB rfl {
  run := fun S S' h => by
    simp only [exec, opCLTV] at h
    split at h
    · rename_i ha
      cases h
      exact ⟨[], encodeNum n, S, rfl, fun r => by simp [exec, opCLTV, ha], rfl,
        fun h => absurd h (by decide), fun _ h => (by rw [truthy_encodeNat hn] at h; cases h),
        fun _ => ha⟩
    · cases h
  dis := fun h => absurd h (by decide) }

private theorem sound_older {n : Nat} (hn : 1 ≤ n) : Sound E (.older n) Correctness.time := Sound.ofB rfl {
  run := fun S S' h => by
    simp only [exec, opCSV] at h
    split at h
    · rename_i ha
      cases h
      exact ⟨[], encodeNum n, S, rfl, fun r => by simp [exec, opCSV, ha], rfl,
        fun h => absurd h (by decide), fun _ h => (by rw [truthy_encodeNat hn] at h; cases h),
        fun _ => ha⟩
    · cases h
  dis := fun h => absurd h (by decide) }

private theorem sound_hash (hE : EnvC E) (kind : HashKind) (h : Elem) :
    Sound E (.hash kind h) Correctness.hash := Sound.ofB rfl {
  run := fun S S' hx => by
    cases S with
    | nil => simp [exec, opSize] at hx
    | cons e r =>
      rw [exec_hash] at hx
      split at hx
      · rename_i hl
        cases hx
        refine ⟨[e], (if h = E.hashFn kind e then [1] else []), r, rfl, fun r' => by simp [exec_hash, hl],
          ⟨rfl, fun _ => ⟨e, [], rfl, fun he => by simp [he] at hl⟩⟩, fun _ hv => ?_,
          fun _ hv => ?_, fun hv => ?_⟩
        · split at hv <;> simp_all [truthy]
        · split at hv <;> simp_all [truthy]
        · split at hv
          · rename_i he; exact ⟨e, by simp, hl, he.symm⟩
          · simp [truthy] at hv
      · cases hx
  dis := fun _ => by
    obtain ⟨e, hl, hne⟩ := hE.nonpre kind h
    refine ⟨[e], ?_, fun r => ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      exact Or.inr (Or.inr (Or.inr ⟨hl, (kind, h), by simp [hashesOf], hne⟩))
    · simp [exec_hash, hl, Ne.symm hne] }

end Leaves

variable {E : Env}

/-! ### Helper lemmas for `InputOK` and dissatisfaction witnesses -/

theorem InputOK.mono {i : Input} {W : List Elem} {p q : Prop} (hpq : q → p)
    (h : InputOK i W p) : InputOK i W q := by
  cases i with
  | zero | one | any => exact h
  | oneNonZero | anyNonZero => exact ⟨h.1, fun hq => h.2 (hpq hq)⟩

theorem InputOK.len_eq_one {i : Input} {W : List Elem} {p : Prop}
    (hi : i = .one ∨ i = .oneNonZero) (h : InputOK i W p) : W.length = 1 := by
  rcases hi with rfl | rfl
  · exact h
  · exact h.1

theorem InputOK.ne_nil {i : Input} {W : List Elem} {p : Prop}
    (hi : i = .oneNonZero ∨ i = .anyNonZero) (h : InputOK i W p) : W ≠ [] := by
  rcases hi with rfl | rfl
  · intro h0; have h1 := h.1; rw [h0] at h1; simp at h1
  · exact h.1

theorem InputOK.andInput {ix iy : Input} {Wx Wy : List Elem} {sx sy : Prop}
    (hx : InputOK ix Wx sx) (hy : InputOK iy Wy sy) :
    InputOK (Correctness.andInput ix iy) (Wx ++ Wy) (sx ∧ sy) := by
  have hnz_l : ∀ (h1 : Wx ≠ []) (h2 : NZ Wx sx),
      (Wx ++ Wy ≠ []) ∧ NZ (Wx ++ Wy) (sx ∧ sy) := fun h1 h2 =>
    ⟨fun h => h1 (List.append_eq_nil_iff.mp h).1, fun ⟨hsx, _⟩ => by
      obtain ⟨e, t, hW, he⟩ := h2 hsx; exact ⟨e, t ++ Wy, by simp [hW], he⟩⟩
  cases ix with
  | zero =>
    rw [InputOK] at hx; subst hx; rw [List.nil_append]
    cases iy with
    | zero => exact hy
    | one => exact hy
    | any => trivial
    | oneNonZero => exact ⟨hy.1, fun ⟨_, hsy⟩ => hy.2 hsy⟩
    | anyNonZero => exact ⟨hy.1, fun ⟨_, hsy⟩ => hy.2 hsy⟩
  | one =>
    cases iy with
    | zero => rw [InputOK] at hy; subst hy; simpa [Correctness.andInput, InputOK] using hx
    | one | any | oneNonZero | anyNonZero => trivial
  | any =>
    cases iy <;> trivial
  | oneNonZero =>
    have hne : Wx ≠ [] := fun h0 => by have := hx.1; rw [h0] at this; simp at this
    cases iy with
    | zero =>
      rw [InputOK] at hy; subst hy; rw [List.append_nil]
      exact ⟨hx.1, fun ⟨hsx, _⟩ => hx.2 hsx⟩
    | one | any | oneNonZero | anyNonZero => exact hnz_l hne hx.2
  | anyNonZero =>
    cases iy with
    | zero =>
      rw [InputOK] at hy; subst hy; rw [List.append_nil]
      exact ⟨hx.1, fun ⟨hsx, _⟩ => hx.2 hsx⟩
    | one | any | oneNonZero | anyNonZero => exact hnz_l hx.1 hx.2

theorem InputOK.orBInput {ix iz : Input} {Wx Wz : List Elem} {sx sz : Prop}
    (hx : InputOK ix Wx sx) (hz : InputOK iz Wz sz) :
    InputOK (Correctness.orBInput ix iz) (Wx ++ Wz) (sx ∨ sz) := by
  cases ix <;> cases iz <;> simp only [Correctness.orBInput, InputOK] at hx hz ⊢
  all_goals try exact trivial
  all_goals simp_all

private theorem InputOK.orDInput_left {ix iz : Input} {Wx : List Elem} {sx : Prop}
    (hx : InputOK ix Wx sx) :
    InputOK (Correctness.orDInput ix iz) Wx True := by
  cases ix <;> cases iz <;> simp only [Correctness.orDInput, InputOK] at hx ⊢
  all_goals try exact trivial
  all_goals simp_all

private theorem InputOK.orDInput_right {ix iz : Input} {Wx Wz : List Elem} {sx sz : Prop}
    (hx : InputOK ix Wx sx) (hz : InputOK iz Wz sz) :
    InputOK (Correctness.orDInput ix iz) (Wx ++ Wz) sz := by
  cases ix <;> cases iz <;> simp only [Correctness.orDInput, InputOK] at hx hz ⊢
  all_goals try exact trivial
  all_goals simp_all

private theorem InputOK.andOrInput_left {ia ib ic : Input} {Wa Wb : List Elem} {sa sb : Prop}
    (ha : InputOK ia Wa sa) (hb : InputOK ib Wb sb) :
    InputOK (Correctness.andOrInput ia ib ic) (Wa ++ Wb) (sa ∧ sb) := by
  cases ia <;> cases ib <;> cases ic <;> simp only [Correctness.andOrInput, InputOK] at ha hb ⊢
  all_goals try exact trivial
  all_goals simp_all

private theorem InputOK.andOrInput_right {ia ib ic : Input} {Wa Wc : List Elem} {sa sc : Prop}
    (ha : InputOK ia Wa sa) (hc : InputOK ic Wc sc) :
    InputOK (Correctness.andOrInput ia ib ic) (Wa ++ Wc) sc := by
  cases ia <;> cases ib <;> cases ic <;> simp only [Correctness.andOrInput, InputOK] at ha hc ⊢
  all_goals try exact trivial
  all_goals simp_all

theorem SB.dis_ok {φ : Ms} {c : Correctness} (s : SB E φ c) {W : List Elem}
    (hfr : Frame E φ W [[]]) : BOk E φ c W [] := by
  have he : exec E φ (W ++ []) = some ([[]] ++ []) := hfr []
  rw [List.append_nil, List.append_nil] at he
  obtain ⟨W', v', rest', hW, hok⟩ := s.run W [[]] he
  have hlen := hok.frame.out (by rw [← hW]; exact he)
  have hr : rest' = [] := by
    have := congrArg List.length hlen; simp at this; exact this
  subst hr
  simp only [List.append_nil, List.cons.injEq, and_true] at hW hlen
  subst hW; subst hlen
  exact hok

/-! ### Wrappers -/

private theorem sound_alt {x : Ms} {cx c : Correctness} (sx : Sound E x cx)
    (ht : Correctness.castAlt cx = some c) : Sound E (.alt x) c := by
  unfold Correctness.castAlt at ht
  cases hb : cx.base with
  | B =>
    simp only [hb, Option.some.injEq] at ht; subst ht
    have sx := sx.toB hb
    exact Sound.ofW rfl {
      run := fun a S S' h => by
        simp only [exec, Option.map_eq_some_iff] at h
        obtain ⟨R, h1, rfl⟩ := h
        obtain ⟨W, v, rest, rfl, hok⟩ := sx.run S R h1
        refine ⟨W, true, v, rest, rfl, fun a' r => ?_, trivial, hok.unit, hok.zero, hok.sem⟩
        simp [exec, hok.frame r, wOut]
      dis := fun hd => by
        obtain ⟨W, hpub, hfr⟩ := sx.dis hd
        exact ⟨W, true, fun e he => Pub.mono (fun _ h => h) (fun _ h => h) (hpub e he),
          fun a r => by simp [exec, hfr r, wOut]⟩ }
  | K | V | W => simp [hb] at ht

private theorem sound_swap {x : Ms} {cx c : Correctness} (sx : Sound E x cx)
    (ht : Correctness.castSwap cx = some c) : Sound E (.swap x) c := by
  unfold Correctness.castSwap at ht
  cases hb : cx.base with
  | B =>
    simp only [hb] at ht
    have hin : cx.input = .one ∨ cx.input = .oneNonZero := by
      cases hi : cx.input <;> simp [hi] at ht ⊢
    have hc : c = ⟨.W, .any, cx.dissatisfiable, cx.unit⟩ := by
      rcases hin with hi | hi <;> simp [hi] at ht <;> exact ht.symm
    subst hc
    have sx := sx.toB hb
    exact Sound.ofW rfl {
      run := fun a S S' h => by
        cases S with
        | nil => simp [exec, opSwap] at h
        | cons b s' =>
          simp only [exec, opSwap, Option.bind_eq_bind, Option.bind_some] at h
          obtain ⟨W, v, rest, hEq, hok⟩ := sx.run (b :: a :: s') S' h
          have hW1 : W.length = 1 := hok.inp.len_eq_one hin
          cases W with
          | nil => simp at hW1
          | cons w W' =>
            cases W' with
            | cons _ _ => simp at hW1
            | nil =>
              simp only [List.singleton_append, List.cons.injEq] at hEq
              obtain ⟨rfl, rfl⟩ := hEq
              refine ⟨[b], false, v, s', rfl, fun a' r => ?_, trivial, hok.unit, hok.zero, hok.sem⟩
              simpa [exec, opSwap, wOut] using hok.frame (a' :: r)
      dis := fun hd => by
        obtain ⟨W, hpub, hfr⟩ := sx.dis hd
        have hok := sx.dis_ok hfr
        have hW1 : W.length = 1 := hok.inp.len_eq_one hin
        cases W with
        | nil => simp at hW1
        | cons b W' =>
          cases W' with
          | cons _ _ => simp at hW1
          | nil =>
            refine ⟨[b], false, fun e he => Pub.mono (fun _ h => h) (fun _ h => h) (hpub e he),
              fun a r => ?_⟩
            simpa [exec, opSwap, wOut] using hfr (a :: r) }
  | K | V | W => simp [hb] at ht

private theorem sound_check {x : Ms} {cx c : Correctness} (sx : Sound E x cx)
    (ht : Correctness.castCheck cx = some c) : Sound E (.check x) c := by
  unfold Correctness.castCheck at ht
  cases hb : cx.base with
  | K =>
    simp only [hb, Option.some.injEq] at ht; subst ht
    have sx := sx.toK hb
    exact Sound.ofB rfl {
      run := fun S S' h => by
        simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨R, h1, h2⟩ := h
        obtain ⟨W, v, rest, rfl, hok⟩ := sx.run S R h1
        have hR : R = v :: rest := hok.frame.out h1
        subst hR
        cases rest with
        | nil => simp [opCheckSig] at h2
        | cons sig rest' =>
          have hS' := opCheckSig_some h2
          subst hS'
          have hfr := opCheckSig_frame h2
          let out : Elem := if sig ≠ [] ∧ E.sigOk v sig = true then [1] else []
          refine ⟨W ++ [sig], out, rest', by simp, fun r => ?_, ?_, ?_, ?_, ?_⟩
          · simp only [exec, Option.bind_eq_bind, List.append_assoc, List.singleton_append,
              hok.frame (sig :: r), Option.bind_some]
            exact hfr r
          · refine (hok.inp sig).mono (fun ht' => ?_)
            dsimp only [out] at ht'
            split at ht'
            · rename_i hc; exact hc.2
            · simp [truthy] at ht'
          · intro _ ht'
            dsimp only [out] at ht' ⊢
            split at ht' <;> simp_all [truthy]
          · intro _ ht'
            dsimp only [out] at ht' ⊢
            split at ht' <;> simp_all [truthy]
          · intro ht'
            dsimp only [out] at ht'
            split at ht'
            · rename_i hc; exact hok.sem sig hc.2
            · simp [truthy] at ht'
      dis := fun hd => by
        obtain ⟨W, v, hpub, hfr⟩ := sx.dis hd
        refine ⟨W ++ [[]], fun e he => ?_, fun r => ?_⟩
        · rcases List.mem_append.mp he with he | he
          · exact Pub.mono (fun _ h => h) (fun _ h => h) (hpub e he)
          · simp only [List.mem_singleton] at he; subst he; exact Or.inl rfl
        · simp only [exec, Option.bind_eq_bind, List.append_assoc, List.singleton_append,
            hfr ([] :: r), Option.bind_some, opCheckSig_nil] }
  | B | V | W => simp [hb] at ht

private theorem sound_dupIf {x : Ms} {cx c : Correctness} (sx : Sound E x cx)
    (ht : Correctness.castDupIf cx = some c) : Sound E (.dupIf x) c := by
  unfold Correctness.castDupIf at ht
  cases hb : cx.base with
  | V =>
    cases hi : cx.input with
    | zero =>
      simp only [hb, hi, Option.some.injEq] at ht; subst ht
      have sx := sx.toV hb
      exact Sound.ofB rfl {
        run := fun S S' h => by
          cases S with
          | nil => simp [exec, opDup] at h
          | cons a rest =>
            simp only [exec, opDup, Option.bind_eq_bind, Option.bind_some] at h
            obtain ⟨c0, s', hEq, hmi, hbr⟩ := branch_some h
            simp only [List.cons.injEq] at hEq
            obtain ⟨rfl, rfl⟩ := hEq
            cases ha : truthy a with
            | true =>
              simp only [ha, if_true] at hbr
              obtain ⟨W, rest', hEq2, hok⟩ := sx.run (a :: rest) S' hbr
              have hW : W = [] := by have h' := hok.inp; rw [hi] at h'; exact h'
              subst hW
              simp only [List.nil_append] at hEq2; subst hEq2
              refine ⟨[a], a, rest, rfl, fun r => ?_, ⟨rfl, fun _ => ⟨a, [], rfl, truthy_ne_nil ha⟩⟩,
                fun h => absurd h (by decide), fun _ hf => (by rw [ha] at hf; cases hf), fun _ => ?_⟩
              · simp only [exec, opDup, List.singleton_append, Option.bind_eq_bind, Option.bind_some,
                  branch]
                rw [if_neg (fun ⟨h1, h2⟩ => h2 (hmi h1)), if_pos ha]
                simpa using hok.frame (a :: r)
              · exact Sem_mono (fun _ he => by simp at he) x hok.sem
            | false =>
              refine ⟨[a], a, rest, rfl, fun r => ?_, ⟨rfl, fun ht' => (by rw [ha] at ht'; cases ht')⟩,
                fun h => absurd h (by decide), fun h1 hf => minimal_falsy hmi h1 hf,
                fun ht' => (by rw [ha] at ht'; cases ht')⟩
              simp only [exec, opDup, List.singleton_append, Option.bind_eq_bind, Option.bind_some,
                branch]
              rw [if_neg (fun ⟨h1, h2⟩ => h2 (hmi h1)), if_neg (by rw [ha]; decide)]
        dis := fun _ => ⟨[[]], by simp [Pub], fun r => by simp [exec, opDup, branch_false]⟩ }
    | one | any | oneNonZero | anyNonZero => simp [hb, hi] at ht
  | B | K | W => simp [hb] at ht

private theorem sound_verify {x : Ms} {cx c : Correctness} (sx : Sound E x cx)
    (ht : Correctness.castVerify cx = some c) : Sound E (.verify x) c := by
  unfold Correctness.castVerify at ht
  cases hb : cx.base with
  | B =>
    simp only [hb, Option.some.injEq] at ht; subst ht
    have sx := sx.toB hb
    exact Sound.ofV rfl {
      run := fun S S' h => by
        simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨R, h1, h2⟩ := h
        obtain ⟨W, v, rest, rfl, hok⟩ := sx.run S R h1
        have hR : R = v :: rest := hok.frame.out h1
        subst hR
        simp only [opVerify] at h2
        split at h2
        · rename_i hv
          refine ⟨W, rest, rfl, fun r => ?_, hok.inp.mono (fun _ => hv), hok.sem hv⟩
          simp [exec, hok.frame r, opVerify, hv]
        · cases h2 }
  | K | V | W => simp [hb] at ht

private theorem sound_nonZero {x : Ms} {cx c : Correctness} (sx : Sound E x cx)
    (ht : Correctness.castNonZero cx = some c) : Sound E (.nonZero x) c := by
  unfold Correctness.castNonZero at ht
  split at ht
  · cases ht
  · rename_i hni
    have hin : cx.input = .oneNonZero ∨ cx.input = .anyNonZero := by
      by_cases h1 : cx.input = .oneNonZero
      · exact Or.inl h1
      · exact Or.inr (Classical.byContradiction fun h2 => hni ⟨h1, h2⟩)
    cases hb : cx.base with
    | B =>
      simp only [hb, Option.some.injEq] at ht; subst ht
      have sx := sx.toB hb
      exact Sound.ofB rfl {
        run := fun S S' h => by
          cases S with
          | nil => simp [exec, opSize] at h
          | cons a s' =>
            simp only [exec, opSize, op0NotEqual, opNum1, Option.bind_eq_bind, Option.bind_some,
              Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
            obtain ⟨R1, ⟨len, hdec, rfl⟩, hbr⟩ := h
            have hlen : len = a.length := by
              have := decodeNum_some hdec; rw [decRaw_encodeNat] at this; exact this.symm
            subst hlen
            cases ha : (a.length : Int) != 0 with
            | false =>
              have ha0 : a = [] := by
                have : a.length = 0 := by
                  simp only [bne_eq_false_iff_eq, Int.natCast_eq_zero] at ha; exact ha
                exact List.eq_nil_of_length_eq_zero this
              subst ha0
              refine ⟨[[]], [], s', rfl, fun r => ?_, ?_, fun _ ht' => absurd ht' (by decide),
                fun _ _ => rfl, fun ht' => absurd ht' (by decide)⟩
              · simp [exec, opSize, op0NotEqual, opNum1, encodeNum_zero, decodeNum_nil, boolNum,
                  branch_false]
              · rcases hin with hi | hi <;> simp [hi, InputOK, NZ, truthy]
            | true =>
              have h1e : encodeNum (boolNum ((a.length : Int) != 0)) = [1] := by
                rw [ha]; exact encodeNum_one
              rw [h1e, branch_true] at hbr
              obtain ⟨W, v, rest, hEq, hok⟩ := sx.run (a :: s') S' hbr
              have hWne : W ≠ [] := hok.inp.ne_nil hin
              cases W with
              | nil => exact absurd rfl hWne
              | cons w W' =>
                simp only [List.cons_append, List.cons.injEq] at hEq
                obtain ⟨rfl, rfl⟩ := hEq
                refine ⟨a :: W', v, rest, rfl, fun r => ?_, hok.inp, hok.unit, hok.zero, hok.sem⟩
                simp only [exec, List.cons_append, opSize, op0NotEqual, opNum1, Option.bind_eq_bind,
                  Option.bind_some, hdec, Option.map_some, h1e, branch_true]
                exact hok.frame r
        dis := fun _ =>
          ⟨[[]], by simp [Pub], fun r => by
            simp [exec, opSize, op0NotEqual, opNum1, encodeNum_zero, decodeNum_nil, boolNum,
              branch_false]⟩ }
    | K | V | W => simp [hb] at ht

private theorem sound_zeroNotEqual {x : Ms} {cx c : Correctness} (sx : Sound E x cx)
    (ht : Correctness.castZeroNotEqual cx = some c) : Sound E (.zeroNotEqual x) c := by
  unfold Correctness.castZeroNotEqual at ht
  cases hb : cx.base with
  | B =>
    simp only [hb, Option.some.injEq] at ht; subst ht
    have sx := sx.toB hb
    exact Sound.ofB rfl {
      run := fun S S' h => by
        simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨R, h1, h2⟩ := h
        obtain ⟨W, v, rest, rfl, hok⟩ := sx.run S R h1
        have hR : R = v :: rest := hok.frame.out h1
        subst hR
        simp only [op0NotEqual, opNum1, Option.map_eq_some_iff] at h2
        obtain ⟨i, hi, rfl⟩ := h2
        refine ⟨W, encodeNum (boolNum (i != 0)), rest, rfl, fun r => ?_, ?_,
          fun _ ht' => encodeNum_bool_unit _ ht', fun _ ht' => encodeNum_bool_zero _ ht',
          fun ht' => ?_⟩
        · simp [exec, hok.frame r, op0NotEqual, opNum1, hi]
        · refine hok.inp.mono (fun ht' => ?_)
          rw [encodeNum_bool_truthy] at ht'
          exact truthy_of_decode hi (by simpa using ht')
        · rw [encodeNum_bool_truthy] at ht'
          exact hok.sem (truthy_of_decode hi (by simpa using ht'))
      dis := fun hd => by
        obtain ⟨W, hpub, hfr⟩ := sx.dis hd
        refine ⟨W, fun e he => Pub.mono (fun _ h => h) (fun _ h => h) (hpub e he), fun r => ?_⟩
        simp [exec, hfr r, op0NotEqual, opNum1, decodeNum_nil, boolNum, encodeNum_zero] }
  | K | V | W => simp [hb] at ht

/-! ### Binary and ternary combinators -/

private theorem sound_andV {x y : Ms} {cx cy c : Correctness} (sx : Sound E x cx) (sy : Sound E y cy)
    (ht : Correctness.andV cx cy = some c) : Sound E (.andV x y) c := by
  unfold Correctness.andV at ht
  cases hbx : cx.base with
  | V =>
    have sx := sx.toV hbx
    cases hby : cy.base with
    | B =>
      simp only [hbx, hby, Option.map_some, Option.some.injEq] at ht; subst ht
      have sy := sy.toB hby
      exact Sound.ofB rfl {
        run := fun S S' h => by
          simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨R, h1, h2⟩ := h
          obtain ⟨Wx, rest1, rfl, hox⟩ := sx.run S R h1
          have hR : R = rest1 := by simpa using hox.frame.out h1
          rcases hR with rfl
          obtain ⟨Wy, v, rest, rfl, hoy⟩ := sy.run R S' h2
          refine ⟨Wx ++ Wy, v, rest, by simp, fun r => ?_, ?_, hoy.unit, hoy.zero, fun hv => ?_⟩
          · simp [exec, List.append_assoc, hox.frame (Wy ++ r), hoy.frame r]
          · exact (InputOK.andInput hox.inp hoy.inp).mono (fun hv => ⟨trivial, hv⟩)
          · exact ⟨Sem_append_left hox.sem, Sem_append_right (hoy.sem hv)⟩
        dis := fun h => by simp at h }
    | K =>
      simp only [hbx, hby, Option.map_some, Option.some.injEq] at ht; subst ht
      have sy := sy.toK hby
      exact Sound.ofK rfl {
        run := fun S S' h => by
          simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨R, h1, h2⟩ := h
          obtain ⟨Wx, rest1, rfl, hox⟩ := sx.run S R h1
          have hR : R = rest1 := by simpa using hox.frame.out h1
          rcases hR with rfl
          obtain ⟨Wy, v, rest, rfl, hoy⟩ := sy.run R S' h2
          refine ⟨Wx ++ Wy, v, rest, by simp, fun r => ?_, fun sig => ?_, fun sig hs => ?_⟩
          · simp [exec, List.append_assoc, hox.frame (Wy ++ r), hoy.frame r]
          · rw [List.append_assoc]
            exact (InputOK.andInput hox.inp (hoy.inp sig)).mono (fun hs => ⟨trivial, hs⟩)
          · rw [List.append_assoc]
            exact ⟨Sem_append_left hox.sem, Sem_append_right (hoy.sem sig hs)⟩
        dis := fun h => by simp at h }
    | V =>
      simp only [hbx, hby, Option.map_some, Option.some.injEq] at ht; subst ht
      have sy := sy.toV hby
      exact Sound.ofV rfl {
        run := fun S S' h => by
          simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨R, h1, h2⟩ := h
          obtain ⟨Wx, rest1, rfl, hox⟩ := sx.run S R h1
          have hR : R = rest1 := by simpa using hox.frame.out h1
          rcases hR with rfl
          obtain ⟨Wy, rest, rfl, hoy⟩ := sy.run R S' h2
          refine ⟨Wx ++ Wy, rest, by simp, fun r => ?_, ?_, ?_⟩
          · simp [exec, List.append_assoc, hox.frame (Wy ++ r), hoy.frame r]
          · exact (InputOK.andInput hox.inp hoy.inp).mono (fun _ => ⟨trivial, trivial⟩)
          · exact ⟨Sem_append_left hox.sem, Sem_append_right hoy.sem⟩ }
    | W => simp [hbx, hby] at ht
  | B | K | W => simp [hbx] at ht

private theorem sound_andB {x y : Ms} {cx cy c : Correctness} (sx : Sound E x cx) (sy : Sound E y cy)
    (ht : Correctness.andB cx cy = some c) : Sound E (.andB x y) c := by
  unfold Correctness.andB at ht
  cases hbx : cx.base with
  | B =>
    cases hby : cy.base with
    | W =>
      simp only [hbx, hby, Option.some.injEq] at ht; subst ht
      have sx := sx.toB hbx; have sy := sy.toW hby
      exact Sound.ofB rfl {
        run := fun S S' h => by
          simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h
          obtain ⟨Wx, vx, rest1, rfl, hox⟩ := sx.run S R1 h1
          have hR1 : R1 = vx :: rest1 := hox.frame.out h1
          subst hR1
          obtain ⟨Wy, side, vy, rest, rfl, hoy⟩ := sy.run vx rest1 R2 h2
          have hR2 : R2 = wOut side vx vy ++ rest := hoy.frame.out h2
          subst hR2
          have hcomm : ∀ a b : Int, boolNum (a != 0 && b != 0) = boolNum (b != 0 && a != 0) := by
            intro a b; simp [Bool.and_comm]
          rw [opBoolAnd, opNum2_wOut hcomm] at h3
          obtain ⟨ix, iy, hdx, hdy, rfl⟩ := opNum2_some h3
          refine ⟨Wx ++ Wy, encodeNum (boolNum (ix != 0 && iy != 0)), rest, by simp,
            fun r => ?_, ?_, fun _ ht' => encodeNum_bool_unit _ ht',
            fun _ ht' => encodeNum_bool_zero _ ht', fun ht' => ?_⟩
          · simp only [exec, Option.bind_eq_bind, List.append_assoc, hox.frame (Wy ++ r),
              Option.bind_some, List.singleton_append, hoy.frame vx r, opBoolAnd, opNum2_wOut hcomm]
            simp [opNum2, hdx, hdy]
          · refine (InputOK.andInput hox.inp hoy.inp).mono (fun ht' => ?_)
            rw [encodeNum_bool_truthy, Bool.and_eq_true] at ht'
            exact ⟨truthy_of_decode hdx (by simpa using ht'.1),
              truthy_of_decode hdy (by simpa using ht'.2)⟩
          · rw [encodeNum_bool_truthy, Bool.and_eq_true] at ht'
            exact ⟨Sem_append_left (hox.sem (truthy_of_decode hdx (by simpa using ht'.1))),
              Sem_append_right (hoy.sem (truthy_of_decode hdy (by simpa using ht'.2)))⟩
        dis := fun hd => by
          simp only [Bool.and_eq_true] at hd
          obtain ⟨Wx, hpx, hfx⟩ := sx.dis hd.1
          obtain ⟨Wy, side, hpy, hfy⟩ := sy.dis hd.2
          refine ⟨Wx ++ Wy, fun e he => ?_, fun r => ?_⟩
          · rcases List.mem_append.mp he with he | he
            · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hpx e he)
            · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hpy e he)
          · have hcomm : ∀ a b : Int, boolNum (a != 0 && b != 0) = boolNum (b != 0 && a != 0) := by
              intro a b; simp [Bool.and_comm]
            simp only [exec, Option.bind_eq_bind, List.append_assoc, hfx (Wy ++ r), Option.bind_some,
              List.singleton_append, hfy [] r, opBoolAnd, opNum2_wOut hcomm]
            simp [opNum2, decodeNum_nil, boolNum, encodeNum_zero] }
    | B | K | V => simp [hbx, hby] at ht
  | K | V | W => simp [hbx] at ht

private theorem sound_orB {x z : Ms} {cx cz c : Correctness} (sx : Sound E x cx) (sz : Sound E z cz)
    (ht : Correctness.orB cx cz = some c) : Sound E (.orB x z) c := by
  unfold Correctness.orB at ht
  cases hdx : cx.dissatisfiable with
  | false => simp [hdx] at ht
  | true =>
    cases hdz : cz.dissatisfiable with
    | false => simp [hdx, hdz] at ht
    | true =>
      cases hbx : cx.base with
      | B =>
        cases hbz : cz.base with
        | W =>
          simp only [hdx, hdz, hbx, hbz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at ht
          subst ht
          have sx := sx.toB hbx; have sz := sz.toW hbz
          exact Sound.ofB rfl {
            run := fun S S' h => by
              simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h
              obtain ⟨Wx, vx, rest1, rfl, hox⟩ := sx.run S R1 h1
              have hR1 : R1 = vx :: rest1 := hox.frame.out h1
              subst hR1
              obtain ⟨Wz, side, vz, rest, rfl, hoz⟩ := sz.run vx rest1 R2 h2
              have hR2 : R2 = wOut side vx vz ++ rest := hoz.frame.out h2
              subst hR2
              have hcomm : ∀ a b : Int, boolNum (a != 0 || b != 0) = boolNum (b != 0 || a != 0) := by
                intro a b; simp [Bool.or_comm]
              rw [opBoolOr, opNum2_wOut hcomm] at h3
              obtain ⟨ix, iz, hix, hiz, rfl⟩ := opNum2_some h3
              refine ⟨Wx ++ Wz, encodeNum (boolNum (ix != 0 || iz != 0)), rest, by simp,
                fun r => ?_, ?_, fun _ ht' => encodeNum_bool_unit _ ht',
                fun _ ht' => encodeNum_bool_zero _ ht', fun ht' => ?_⟩
              · simp only [exec, Option.bind_eq_bind, List.append_assoc, hox.frame (Wz ++ r),
                  Option.bind_some, List.singleton_append, hoz.frame vx r, opBoolOr, opNum2_wOut hcomm]
                simp [opNum2, hix, hiz]
              · refine (InputOK.orBInput hox.inp hoz.inp).mono (fun ht' => ?_)
                rw [encodeNum_bool_truthy, Bool.or_eq_true] at ht'
                exact ht'.elim (fun h => Or.inl (truthy_of_decode hix (by simpa using h)))
                  (fun h => Or.inr (truthy_of_decode hiz (by simpa using h)))
              · rw [encodeNum_bool_truthy, Bool.or_eq_true] at ht'
                exact ht'.elim
                  (fun h => Or.inl (Sem_append_left (hox.sem (truthy_of_decode hix (by simpa using h)))))
                  (fun h => Or.inr (Sem_append_right (hoz.sem (truthy_of_decode hiz (by simpa using h)))))
            dis := fun _ => by
              obtain ⟨Wx, hpx, hfx⟩ := sx.dis hdx
              obtain ⟨Wz, side, hpz, hfz⟩ := sz.dis hdz
              refine ⟨Wx ++ Wz, fun e he => ?_, fun r => ?_⟩
              · rcases List.mem_append.mp he with he | he
                · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hpx e he)
                · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hpz e he)
              · have hcomm : ∀ a b : Int, boolNum (a != 0 || b != 0) = boolNum (b != 0 || a != 0) := by
                  intro a b; simp [Bool.or_comm]
                simp only [exec, Option.bind_eq_bind, List.append_assoc, hfx (Wz ++ r),
                  Option.bind_some, List.singleton_append, hfz [] r, opBoolOr, opNum2_wOut hcomm]
                simp [opNum2, decodeNum_nil, boolNum, encodeNum_zero] }
        | B | K | V => simp [hdx, hdz, hbx, hbz] at ht
      | K | V | W => simp [hdx, hdz, hbx] at ht

private theorem sound_orD {x z : Ms} {cx cz c : Correctness} (sx : Sound E x cx) (sz : Sound E z cz)
    (ht : Correctness.orD cx cz = some c) : Sound E (.orD x z) c := by
  unfold Correctness.orD at ht
  cases hdx : cx.dissatisfiable with
  | false => simp [hdx] at ht
  | true =>
    cases hux : cx.unit with
    | false => simp [hdx, hux] at ht
    | true =>
      cases hbx : cx.base with
      | B =>
        cases hbz : cz.base with
        | B =>
          simp only [hdx, hux, hbx, hbz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at ht
          subst ht
          have sx := sx.toB hbx; have sz := sz.toB hbz
          exact Sound.ofB rfl {
            run := fun S S' h => by
              simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h
              obtain ⟨Wx, vx, rest1, rfl, hox⟩ := sx.run S R1 h1
              have hR1 : R1 = vx :: rest1 := hox.frame.out h1
              subst hR1
              simp only [opIfDup, Option.some.injEq] at h2
              subst h2
              cases hvx : truthy vx with
              | true =>
                have hv1 : vx = [1] := hox.unit hux hvx
                subst hv1
                simp only [hvx, if_true, branch_true, Option.some.injEq] at h3
                refine ⟨Wx, [1], rest1, rfl, fun r => ?_,
                  (InputOK.orDInput_left hox.inp).mono (fun _ => trivial),
                  fun _ _ => rfl, fun _ hf => absurd hf (by decide),
                  fun _ => Or.inl (hox.sem hvx)⟩
                simp [exec, hox.frame r, opIfDup, hvx, branch_true]
              | false =>
                rw [hvx] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
                obtain ⟨c0, s', hEq, hmi, hbr⟩ := branch_some h3
                simp only [List.cons.injEq] at hEq
                obtain ⟨rfl, rfl⟩ := hEq
                rw [hvx] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                obtain ⟨Wz, vz, rest, rfl, hoz⟩ := sz.run rest1 S' hbr
                refine ⟨Wx ++ Wz, vz, rest, by simp, fun r => ?_,
                  InputOK.orDInput_right hox.inp hoz.inp, hoz.unit, hoz.zero,
                  fun hvz => Or.inr (Sem_append_right (hoz.sem hvz))⟩
                simp only [exec, Option.bind_eq_bind, List.append_assoc, hox.frame (Wz ++ r),
                  Option.bind_some, List.singleton_append, opIfDup, hvx, Bool.false_eq_true,
                  ↓reduceIte, branch]
                rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1'))]
                exact hoz.frame r
            dis := fun hdz => by
              obtain ⟨Wx, hpx, hfx⟩ := sx.dis hdx
              obtain ⟨Wz, hpz, hfz⟩ := sz.dis hdz
              refine ⟨Wx ++ Wz, fun e he => ?_, fun r => ?_⟩
              · rcases List.mem_append.mp he with he | he
                · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hpx e he)
                · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hpz e he)
              · simp [exec, List.append_assoc, hfx (Wz ++ r), opIfDup, truthy, branch_false, hfz r] }
        | K | V | W => simp [hdx, hux, hbx, hbz] at ht
      | K | V | W => simp [hdx, hux, hbx] at ht

private theorem sound_orC {x z : Ms} {cx cz c : Correctness} (sx : Sound E x cx) (sz : Sound E z cz)
    (ht : Correctness.orC cx cz = some c) : Sound E (.orC x z) c := by
  unfold Correctness.orC at ht
  cases hdx : cx.dissatisfiable with
  | false => simp [hdx] at ht
  | true =>
    cases hux : cx.unit with
    | false => simp [hdx, hux] at ht
    | true =>
      cases hbx : cx.base with
      | B =>
        cases hbz : cz.base with
        | V =>
          simp only [hdx, hux, hbx, hbz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at ht
          subst ht
          have sx := sx.toB hbx; have sz := sz.toV hbz
          exact Sound.ofV rfl {
            run := fun S S' h => by
              simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨R1, h1, h2⟩ := h
              obtain ⟨Wx, vx, rest1, rfl, hox⟩ := sx.run S R1 h1
              have hR1 : R1 = vx :: rest1 := hox.frame.out h1
              subst hR1
              obtain ⟨c0, s', hEq, hmi, hbr⟩ := branch_some h2
              simp only [List.cons.injEq] at hEq
              obtain ⟨rfl, rfl⟩ := hEq
              cases hvx : truthy vx with
              | true =>
                simp only [hvx, if_true, Option.some.injEq] at hbr
                refine ⟨Wx, rest1, rfl, fun r => ?_, InputOK.orDInput_left hox.inp,
                  Or.inl (hox.sem hvx)⟩
                simp only [exec, Option.bind_eq_bind, hox.frame r, Option.bind_some,
                  List.singleton_append, branch]
                rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_pos hvx]
                rfl
              | false =>
                rw [hvx] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                obtain ⟨Wz, rest, rfl, hoz⟩ := sz.run rest1 S' hbr
                refine ⟨Wx ++ Wz, rest, by simp, fun r => ?_,
                  InputOK.orDInput_right hox.inp hoz.inp,
                  Or.inr (Sem_append_right hoz.sem)⟩
                simp only [exec, Option.bind_eq_bind, List.append_assoc, hox.frame (Wz ++ r),
                  Option.bind_some, List.singleton_append, branch]
                rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_neg (by rw [hvx]; decide)]
                exact hoz.frame r }
        | B | K | W => simp [hdx, hux, hbx, hbz] at ht
      | K | V | W => simp [hdx, hux, hbx] at ht

private theorem sound_orI {x z : Ms} {cx cz c : Correctness} (sx : Sound E x cx) (sz : Sound E z cz)
    (ht : Correctness.orI cx cz = some c) : Sound E (.orI x z) c := by
  unfold Correctness.orI at ht
  have hin : ∀ (a : Elem) (W : List Elem) (p : Prop),
      (InputOK cx.input W p ∨ InputOK cz.input W p) →
      InputOK (match cx.input, cz.input with | .zero, .zero => .one | _, _ => .any) (a :: W) True := by
    intro a W p h
    cases hx : cx.input <;> cases hz : cz.input <;> simp only [InputOK]
    · rcases h with h | h
      · rw [hx] at h; simp [InputOK] at h; simp [h]
      · rw [hz] at h; simp [InputOK] at h; simp [h]
    all_goals exact trivial
  cases hbx : cx.base with
  | B =>
    cases hbz : cz.base with
    | B =>
      simp only [hbx, hbz, Option.map_some, Option.some.injEq] at ht; subst ht
      have sx := sx.toB hbx; have sz := sz.toB hbz
      exact Sound.ofB rfl {
        run := fun S S' h => by
          obtain ⟨a, s', rfl, hmi, hbr⟩ := branch_some h
          cases ha : truthy a with
          | true =>
            simp only [ha, if_true] at hbr
            obtain ⟨W, v, rest, rfl, hox⟩ := sx.run s' S' hbr
            refine ⟨a :: W, v, rest, rfl, fun r => ?_,
              (hin a W _ (Or.inl hox.inp)).mono (fun _ => trivial),
              fun hu hv => hox.unit (Bool.and_eq_true _ _ |>.mp hu).1 hv, hox.zero,
              fun hv => Or.inl (Sem_mono (fun _ he => List.mem_cons_of_mem _ he) x (hox.sem hv))⟩
            simp only [exec, List.cons_append, branch]
            rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_pos ha]
            exact hox.frame r
          | false =>
            rw [ha] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
            obtain ⟨W, v, rest, rfl, hoz⟩ := sz.run s' S' hbr
            refine ⟨a :: W, v, rest, rfl, fun r => ?_,
              (hin a W _ (Or.inr hoz.inp)).mono (fun _ => trivial),
              fun hu hv => hoz.unit (Bool.and_eq_true _ _ |>.mp hu).2 hv, hoz.zero,
              fun hv => Or.inr (Sem_mono (fun _ he => List.mem_cons_of_mem _ he) z (hoz.sem hv))⟩
            simp only [exec, List.cons_append, branch]
            rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_neg (by rw [ha]; decide)]
            exact hoz.frame r
        dis := fun hd => by
          rcases Bool.or_eq_true _ _ |>.mp hd with hdx | hdz
          · obtain ⟨W, hp, hf⟩ := sx.dis hdx
            refine ⟨[1] :: W, fun e he => ?_, fun r => by simp [exec, branch_true, hf r]⟩
            rcases List.mem_cons.mp he with rfl | he
            · exact Or.inr (Or.inl rfl)
            · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hp e he)
          · obtain ⟨W, hp, hf⟩ := sz.dis hdz
            refine ⟨[] :: W, fun e he => ?_, fun r => by simp [exec, branch_false, hf r]⟩
            rcases List.mem_cons.mp he with rfl | he
            · exact Or.inl rfl
            · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hp e he) }
    | K | V | W => simp [hbx, hbz] at ht
  | V =>
    cases hbz : cz.base with
    | V =>
      simp only [hbx, hbz, Option.map_some, Option.some.injEq] at ht; subst ht
      have sx := sx.toV hbx; have sz := sz.toV hbz
      exact Sound.ofV rfl {
        run := fun S S' h => by
          obtain ⟨a, s', rfl, hmi, hbr⟩ := branch_some h
          cases ha : truthy a with
          | true =>
            simp only [ha, if_true] at hbr
            obtain ⟨W, rest, rfl, hox⟩ := sx.run s' S' hbr
            refine ⟨a :: W, rest, rfl, fun r => ?_, hin a W _ (Or.inl hox.inp),
              Or.inl (Sem_mono (fun _ he => List.mem_cons_of_mem _ he) x hox.sem)⟩
            simp only [exec, List.cons_append, branch]
            rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_pos ha]
            exact hox.frame r
          | false =>
            rw [ha] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
            obtain ⟨W, rest, rfl, hoz⟩ := sz.run s' S' hbr
            refine ⟨a :: W, rest, rfl, fun r => ?_, hin a W _ (Or.inr hoz.inp),
              Or.inr (Sem_mono (fun _ he => List.mem_cons_of_mem _ he) z hoz.sem)⟩
            simp only [exec, List.cons_append, branch]
            rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_neg (by rw [ha]; decide)]
            exact hoz.frame r }
    | B | K | W => simp [hbx, hbz] at ht
  | K =>
    cases hbz : cz.base with
    | K =>
      simp only [hbx, hbz, Option.map_some, Option.some.injEq] at ht; subst ht
      have sx := sx.toK hbx; have sz := sz.toK hbz
      exact Sound.ofK rfl {
        run := fun S S' h => by
          obtain ⟨a, s', rfl, hmi, hbr⟩ := branch_some h
          cases ha : truthy a with
          | true =>
            simp only [ha, if_true] at hbr
            obtain ⟨W, v, rest, rfl, hox⟩ := sx.run s' S' hbr
            refine ⟨a :: W, v, rest, rfl, fun r => ?_, fun sig => ?_, fun sig hs => ?_⟩
            · simp only [exec, List.cons_append, branch]
              rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_pos ha]
              exact hox.frame r
            · exact (hin a (W ++ [sig]) _ (Or.inl (hox.inp sig))).mono (fun _ => trivial)
            · exact Or.inl (Sem_mono (fun _ he => List.mem_cons_of_mem _ he) x (hox.sem sig hs))
          | false =>
            rw [ha] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
            obtain ⟨W, v, rest, rfl, hoz⟩ := sz.run s' S' hbr
            refine ⟨a :: W, v, rest, rfl, fun r => ?_, fun sig => ?_, fun sig hs => ?_⟩
            · simp only [exec, List.cons_append, branch]
              rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_neg (by rw [ha]; decide)]
              exact hoz.frame r
            · exact (hin a (W ++ [sig]) _ (Or.inr (hoz.inp sig))).mono (fun _ => trivial)
            · exact Or.inr (Sem_mono (fun _ he => List.mem_cons_of_mem _ he) z (hoz.sem sig hs))
        dis := fun hd => by
          rcases Bool.or_eq_true _ _ |>.mp hd with hdx | hdz
          · obtain ⟨W, v, hp, hf⟩ := sx.dis hdx
            refine ⟨[1] :: W, v, fun e he => ?_, fun r => by simp [exec, branch_true, hf r]⟩
            rcases List.mem_cons.mp he with rfl | he
            · exact Or.inr (Or.inl rfl)
            · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hp e he)
          · obtain ⟨W, v, hp, hf⟩ := sz.dis hdz
            refine ⟨[] :: W, v, fun e he => ?_, fun r => by simp [exec, branch_false, hf r]⟩
            rcases List.mem_cons.mp he with rfl | he
            · exact Or.inl rfl
            · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hp e he) }
    | B | V | W => simp [hbx, hbz] at ht
  | W => simp [hbx] at ht

private theorem sound_andOr {x y z : Ms} {cx cy cz c : Correctness}
    (sx : Sound E x cx) (sy : Sound E y cy) (sz : Sound E z cz)
    (ht : Correctness.andOr cx cy cz = some c) : Sound E (.andOr x y z) c := by
  unfold Correctness.andOr at ht
  cases hdx : cx.dissatisfiable with
  | false => simp [hdx] at ht
  | true =>
    cases hux : cx.unit with
    | false => simp [hdx, hux] at ht
    | true =>
      cases hbx : cx.base with
      | B =>
        have sx := sx.toB hbx
        cases hby : cy.base <;> cases hbz : cz.base
        all_goals try (simp [hdx, hux, hbx, hby, hbz] at ht; done)
        · -- B, B, B
          simp only [hdx, hux, hbx, hby, hbz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.map_some, Option.some.injEq] at ht
          subst ht
          have sy := sy.toB hby; have sz := sz.toB hbz
          exact Sound.ofB rfl {
            run := fun S S' h => by
              simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨R1, h1, h2⟩ := h
              obtain ⟨Wx, vx, rest1, rfl, hox⟩ := sx.run S R1 h1
              have hR1 : R1 = vx :: rest1 := hox.frame.out h1
              subst hR1
              obtain ⟨c0, s', hEq, hmi, hbr⟩ := branch_some h2
              simp only [List.cons.injEq] at hEq
              obtain ⟨rfl, rfl⟩ := hEq
              cases hvx : truthy vx with
              | true =>
                simp only [hvx, if_true] at hbr
                obtain ⟨Wy, vy, rest, rfl, hoy⟩ := sy.run rest1 S' hbr
                refine ⟨Wx ++ Wy, vy, rest, by simp, fun r => ?_,
                  (InputOK.andOrInput_left hox.inp hoy.inp).mono (fun hv => ⟨hvx, hv⟩),
                  fun hu hv => hoy.unit (Bool.and_eq_true _ _ |>.mp hu).1 hv, hoy.zero,
                  fun hv => Or.inl ⟨Sem_append_left (hox.sem hvx), Sem_append_right (hoy.sem hv)⟩⟩
                simp only [exec, Option.bind_eq_bind, List.append_assoc, hox.frame (Wy ++ r),
                  Option.bind_some, List.singleton_append, branch]
                rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_pos hvx]
                exact hoy.frame r
              | false =>
                rw [hvx] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                obtain ⟨Wz, vz, rest, rfl, hoz⟩ := sz.run rest1 S' hbr
                refine ⟨Wx ++ Wz, vz, rest, by simp, fun r => ?_,
                  InputOK.andOrInput_right hox.inp hoz.inp,
                  fun hu hv => hoz.unit (Bool.and_eq_true _ _ |>.mp hu).2 hv, hoz.zero,
                  fun hv => Or.inr (Sem_append_right (hoz.sem hv))⟩
                simp only [exec, Option.bind_eq_bind, List.append_assoc, hox.frame (Wz ++ r),
                  Option.bind_some, List.singleton_append, branch]
                rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_neg (by rw [hvx]; decide)]
                exact hoz.frame r
            dis := fun hdz => by
              obtain ⟨Wx, hpx, hfx⟩ := sx.dis hdx
              obtain ⟨Wz, hpz, hfz⟩ := sz.dis hdz
              refine ⟨Wx ++ Wz, fun e he => ?_, fun r => ?_⟩
              · rcases List.mem_append.mp he with he | he
                · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hpx e he)
                · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hpz e he)
              · simp [exec, List.append_assoc, hfx (Wz ++ r), branch_false, hfz r] }
        · -- B, K, K
          simp only [hdx, hux, hbx, hby, hbz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.map_some, Option.some.injEq] at ht
          subst ht
          have sy := sy.toK hby; have sz := sz.toK hbz
          exact Sound.ofK rfl {
            run := fun S S' h => by
              simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨R1, h1, h2⟩ := h
              obtain ⟨Wx, vx, rest1, rfl, hox⟩ := sx.run S R1 h1
              have hR1 : R1 = vx :: rest1 := hox.frame.out h1
              subst hR1
              obtain ⟨c0, s', hEq, hmi, hbr⟩ := branch_some h2
              simp only [List.cons.injEq] at hEq
              obtain ⟨rfl, rfl⟩ := hEq
              cases hvx : truthy vx with
              | true =>
                simp only [hvx, if_true] at hbr
                obtain ⟨Wy, vy, rest, rfl, hoy⟩ := sy.run rest1 S' hbr
                refine ⟨Wx ++ Wy, vy, rest, by simp, fun r => ?_, fun sig => ?_, fun sig hs => ?_⟩
                · simp only [exec, Option.bind_eq_bind, List.append_assoc, hox.frame (Wy ++ r),
                    Option.bind_some, List.singleton_append, branch]
                  rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_pos hvx]
                  exact hoy.frame r
                · rw [List.append_assoc]
                  exact (InputOK.andOrInput_left hox.inp (hoy.inp sig)).mono (fun hs => ⟨hvx, hs⟩)
                · rw [List.append_assoc]
                  exact Or.inl ⟨Sem_append_left (hox.sem hvx), Sem_append_right (hoy.sem sig hs)⟩
              | false =>
                rw [hvx] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                obtain ⟨Wz, vz, rest, rfl, hoz⟩ := sz.run rest1 S' hbr
                refine ⟨Wx ++ Wz, vz, rest, by simp, fun r => ?_, fun sig => ?_, fun sig hs => ?_⟩
                · simp only [exec, Option.bind_eq_bind, List.append_assoc, hox.frame (Wz ++ r),
                    Option.bind_some, List.singleton_append, branch]
                  rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_neg (by rw [hvx]; decide)]
                  exact hoz.frame r
                · rw [List.append_assoc]
                  exact InputOK.andOrInput_right hox.inp (hoz.inp sig)
                · rw [List.append_assoc]
                  exact Or.inr (Sem_append_right (hoz.sem sig hs))
            dis := fun hdz => by
              obtain ⟨Wx, hpx, hfx⟩ := sx.dis hdx
              obtain ⟨Wz, vz, hpz, hfz⟩ := sz.dis hdz
              refine ⟨Wx ++ Wz, vz, fun e he => ?_, fun r => ?_⟩
              · rcases List.mem_append.mp he with he | he
                · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hpx e he)
                · exact Pub.mono (fun _ h => by simp [keysOf, h]) (fun _ h => by simp [hashesOf, h]) (hpz e he)
              · simp [exec, List.append_assoc, hfx (Wz ++ r), branch_false, hfz r] }
        · -- B, V, V
          simp only [hdx, hux, hbx, hby, hbz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.map_some, Option.some.injEq] at ht
          subst ht
          have sy := sy.toV hby; have sz := sz.toV hbz
          exact Sound.ofV rfl {
            run := fun S S' h => by
              simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨R1, h1, h2⟩ := h
              obtain ⟨Wx, vx, rest1, rfl, hox⟩ := sx.run S R1 h1
              have hR1 : R1 = vx :: rest1 := hox.frame.out h1
              subst hR1
              obtain ⟨c0, s', hEq, hmi, hbr⟩ := branch_some h2
              simp only [List.cons.injEq] at hEq
              obtain ⟨rfl, rfl⟩ := hEq
              cases hvx : truthy vx with
              | true =>
                simp only [hvx, if_true] at hbr
                obtain ⟨Wy, rest, rfl, hoy⟩ := sy.run rest1 S' hbr
                refine ⟨Wx ++ Wy, rest, by simp, fun r => ?_,
                  (InputOK.andOrInput_left hox.inp hoy.inp).mono (fun _ => ⟨hvx, trivial⟩),
                  Or.inl ⟨Sem_append_left (hox.sem hvx), Sem_append_right hoy.sem⟩⟩
                simp only [exec, Option.bind_eq_bind, List.append_assoc, hox.frame (Wy ++ r),
                  Option.bind_some, List.singleton_append, branch]
                rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_pos hvx]
                exact hoy.frame r
              | false =>
                rw [hvx] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                obtain ⟨Wz, rest, rfl, hoz⟩ := sz.run rest1 S' hbr
                refine ⟨Wx ++ Wz, rest, by simp, fun r => ?_,
                  InputOK.andOrInput_right hox.inp hoz.inp,
                  Or.inr (Sem_append_right hoz.sem)⟩
                simp only [exec, Option.bind_eq_bind, List.append_assoc, hox.frame (Wz ++ r),
                  Option.bind_some, List.singleton_append, branch]
                rw [if_neg (fun ⟨h1', h2'⟩ => h2' (hmi h1')), if_neg (by rw [hvx]; decide)]
                exact hoz.frame r }
      | K | V | W => simp [hdx, hux, hbx] at ht

/-! ### `thresh` -/

private theorem argCount_ok {c : Correctness} {W : List Elem} {p : Prop} (h : InputOK c.input W p) :
    (Correctness.argCount c = 0 → W = []) ∧ (Correctness.argCount c = 1 → W.length = 1) := by
  cases hi : c.input <;> simp [Correctness.argCount, hi, InputOK] at h ⊢ <;> simp_all

private theorem zipIdx_all_cons {α : Type} (p : α × Nat → Bool) (x : α) (xs : List α) (n : Nat) :
    ((x :: xs).zipIdx n).all p = (p (x, n) && (xs.zipIdx (n + 1)).all p) := rfl

private theorem thresh_children_ok {cs : List Correctness} (n : Nat) (hn : 1 ≤ n)
    (h : (cs.zipIdx n).all (fun (x, i) => Correctness.threshChildOk (i == 0) x) = true) :
    ∀ c ∈ cs, c.base = .W ∧ c.unit = true ∧ c.dissatisfiable = true := by
  induction cs generalizing n with
  | nil => intro c hc; cases hc
  | cons c cs ih =>
    rw [zipIdx_all_cons, Bool.and_eq_true] at h
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · have h0 : (n == 0) = false := by simp; omega
      have h1 := h.1
      simp only [Correctness.threshChildOk, h0, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
    · exact ih (n + 1) (by omega) h.2 c' hc'

private theorem execAdds_run : ∀ (ys : List Ms) (cs : List Correctness) (acc : Elem) (cnt0 : Nat)
    (S S' : Stack) (hl : ys.length = cs.length),
    (∀ i (hi : i < ys.length),
      let c := cs[i]'(hl ▸ hi)
      c.base = .W ∧ c.unit = true ∧ Sound E ys[i] c) →
    execAdds E ys (acc :: S) = some S' →
    decRaw acc = cnt0 →
    ∃ (W rest : List Elem) (out : Elem) (cnt : Nat), S = W ++ rest ∧
      (∀ r, execAdds E ys (acc :: (W ++ r)) = some (out :: r)) ∧
      ((cs.map Correctness.argCount).sum = 0 → W = []) ∧
      ((cs.map Correctness.argCount).sum = 1 → W.length = 1) ∧
      decRaw out = cnt0 + cnt ∧
      SemAtLeast E (· ∈ W) cnt ys
  | [], [], acc, cnt0, S, S', _, _, h, hacc => by
    simp only [execAdds, Option.some.injEq] at h; subst h
    exact ⟨[], S, acc, 0, rfl, fun r => rfl, fun _ => rfl, fun h1 => by simp at h1,
      by simp [hacc], trivial⟩
  | [], _ :: _, _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _, _, _ => by simp at hl
  | y :: ys, c :: cs, acc, cnt0, S, S', hl, hys, h, hacc => by
    simp only [execAdds, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h
    have hy0 := hys 0 (by simp)
    simp only [List.getElem_cons_zero] at hy0
    obtain ⟨hbw, hu, sy⟩ := hy0
    have sy := sy.toW hbw
    obtain ⟨Wy, side, vy, rest1, rfl, hoy⟩ := sy.run acc S R1 h1
    have hR1 : R1 = wOut side acc vy ++ rest1 := hoy.frame.out h1
    subst hR1
    rw [opAdd, opNum2_wOut Int.add_comm] at h2
    obtain ⟨ia, iv, hia, hiv, rfl⟩ := opNum2_some h2
    have hia' : ia = cnt0 := by rw [← hacc]; exact (decodeNum_some hia).symm
    subst hia'
    let bit : Nat := if truthy vy then 1 else 0
    have hiv' : iv = bit := by
      cases htv : truthy vy with
      | true =>
        have hv1 : vy = [1] := hoy.unit hu htv
        subst hv1; simp [decodeNum_one] at hiv; simp [bit, htv, ← hiv]
      | false =>
        have := decode_of_falsy hiv htv; simp [bit, htv, this]
    subst hiv'
    have hnn : (0 : Int) ≤ (cnt0 : Int) + (bit : Int) := by omega
    have hdec : decRaw (encodeNum ((cnt0 : Int) + (bit : Int))) = ((cnt0 + bit : Nat) : Int) := by
      rw [decRaw_encodeNum_nonneg hnn]; omega
    have hl' : ys.length = cs.length := by simp at hl; omega
    have hys' : ∀ i (hi : i < ys.length),
        let c' := cs[i]'(hl' ▸ hi)
        c'.base = .W ∧ c'.unit = true ∧ Sound E ys[i] c' := fun i hi => by
      have := hys (i + 1) (by simp; omega)
      simpa using this
    obtain ⟨W2, rest, out, cnt2, rfl, hf2, ha0, ha1, hdout, hsem2⟩ :=
      execAdds_run ys cs (encodeNum ((cnt0 : Int) + (bit : Int))) (cnt0 + bit) rest1 S'
        hl' hys' h3 hdec
    have harg := argCount_ok hoy.inp
    refine ⟨Wy ++ W2, rest, out, bit + cnt2, by simp, fun r => ?_, fun h0 => ?_, fun h1' => ?_,
      by rw [hdout]; omega, ?_⟩
    · simp only [execAdds, Option.bind_eq_bind, List.append_assoc, hoy.frame acc (W2 ++ r),
        Option.bind_some, opAdd, opNum2_wOut Int.add_comm]
      simp only [opNum2, hia, hiv, Option.bind_some]
      exact hf2 r
    · simp only [List.map_cons, List.sum_cons] at h0
      rw [harg.1 (by omega), ha0 (by omega)]; rfl
    · simp only [List.map_cons, List.sum_cons] at h1'
      by_cases hc0 : Correctness.argCount c = 0
      · rw [harg.1 hc0, List.nil_append]; exact ha1 (by omega)
      · have hc1 : Correctness.argCount c = 1 := by omega
        rw [ha0 (by omega), List.append_nil]; exact harg.2 hc1
    · cases htv : truthy vy with
      | true =>
        simp only [bit, htv, if_true]
        show SemAtLeast E (· ∈ Wy ++ W2) (1 + cnt2) (y :: ys)
        rw [Nat.add_comm 1 cnt2]
        exact Or.inl ⟨Sem_append_left (hoy.sem htv), SemAtLeast_mono (fun _ he => List.mem_append_right _ he) cnt2 ys hsem2⟩
      | false =>
        simp only [bit, htv, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        cases cnt2 with
        | zero => simp [SemAtLeast]
        | succ m =>
          exact Or.inr (SemAtLeast_mono (fun _ he => List.mem_append_right _ he) (m + 1) ys hsem2)

private theorem execAdds_dis : ∀ (ys : List Ms) (cs : List Correctness) (hl : ys.length = cs.length),
    (∀ i (hi : i < ys.length),
      let c := cs[i]'(hl ▸ hi)
      c.base = .W ∧ c.dissatisfiable = true ∧ Sound E ys[i] c) →
    ∃ W, (∀ e ∈ W, e = [] ∨ e = [1] ∨ e ∈ keysOfList ys ∨
        (e.length = 32 ∧ ∃ p ∈ hashesOfList ys, E.hashFn p.1 e ≠ p.2)) ∧
      ∀ r, execAdds E ys ([] :: (W ++ r)) = some ([] :: r)
  | [], [], _, _ => ⟨[], by simp, fun r => rfl⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | y :: ys, c :: cs, hl, hys => by
    have hy0 := hys 0 (by simp)
    simp only [List.getElem_cons_zero] at hy0
    obtain ⟨hbw, hdy, sy⟩ := hy0
    obtain ⟨Wy, side, hpy, hfy⟩ := (sy.toW hbw).dis hdy
    have hl' : ys.length = cs.length := by simp at hl; omega
    have hys' : ∀ i (hi : i < ys.length),
        let c' := cs[i]'(hl' ▸ hi)
        c'.base = .W ∧ c'.dissatisfiable = true ∧ Sound E ys[i] c' := fun i hi => by
      have := hys (i + 1) (by simp; omega)
      simpa using this
    obtain ⟨W2, hp2, hf2⟩ := execAdds_dis ys cs hl' hys'
    refine ⟨Wy ++ W2, fun e he => ?_, fun r => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · rcases hpy e he with h | h | h | ⟨h1, p, hp, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, p, List.mem_append_left _ hp, h2⟩))
      · rcases hp2 e he with h | h | h | ⟨h1, p, hp, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (List.mem_append_right _ h)))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, p, List.mem_append_right _ hp, h2⟩))
    · simp only [execAdds, Option.bind_eq_bind, List.append_assoc, hfy [] (W2 ++ r),
        Option.bind_some, opAdd, opNum2_wOut Int.add_comm]
      simp only [opNum2, decodeNum_nil, Int.add_zero, encodeNum_zero, Option.bind_some]
      exact hf2 r

private theorem sound_thresh {k : Nat} {xs : List Ms} {cs : List Correctness} {c : Correctness}
    (hk : 1 ≤ k) (hkn : k ≤ xs.length) (hl : xs.length = cs.length)
    (hxs : ∀ i (hi : i < xs.length), Sound E xs[i] (cs[i]'(by omega)))
    (ht : Correctness.threshold k cs = some c) : Sound E (.thresh k xs) c := by
  unfold Correctness.threshold at ht
  cases hok : (cs.zipIdx.all fun (x, i) => Correctness.threshChildOk (i == 0) x) with
  | false => simp [hok] at ht
  | true =>
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ht
    subst ht
    cases xs with
    | nil => simp at hkn; omega
    | cons x ys =>
      cases cs with
      | nil => simp at hl
      | cons cx cs' =>
        change ((cx :: cs').zipIdx 0).all (fun (x, i) => Correctness.threshChildOk (i == 0) x) = true at hok
        rw [zipIdx_all_cons, Bool.and_eq_true] at hok
        have hxok := hok.1
        simp only [Correctness.threshChildOk, beq_self_eq_true, ↓reduceIte,
          Bool.and_eq_true, beq_iff_eq] at hxok
        obtain ⟨⟨hbx, hux⟩, hdx⟩ := hxok
        have hysok := thresh_children_ok 1 (Nat.le_refl 1) hok.2
        have sx : SB E x cx := (hxs 0 (by simp)).toB hbx
        have hl' : ys.length = cs'.length := by simp at hl; omega
        have hys : ∀ i (hi : i < ys.length),
            let c' := cs'[i]'(hl' ▸ hi)
            c'.base = .W ∧ c'.unit = true ∧ Sound E ys[i] c' := fun i hi => by
          have hc' := hysok (cs'[i]'(hl' ▸ hi)) (List.getElem_mem ..)
          exact ⟨hc'.1, hc'.2.1, hxs (i + 1) (by simp; omega)⟩
        exact Sound.ofB rfl {
          run := fun S S' h => by
            simp only [exec, execThresh, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h
            obtain ⟨Wx, vx, rest1, rfl, hox⟩ := sx.run S R1 h1
            have hR1 : R1 = vx :: rest1 := hox.frame.out h1
            subst hR1
            let bit0 : Nat := if truthy vx then 1 else 0
            have hvx : decRaw vx = bit0 := by
              cases htv : truthy vx with
              | true =>
                have hv1 : vx = [1] := hox.unit hux htv
                subst hv1; simp [bit0, htv]; rfl
              | false =>
                simp [bit0, htv, decRaw_falsy htv]
            obtain ⟨W2, rest, out, cnt2, rfl, hf2, ha0, ha1, hdout, hsem2⟩ :=
              execAdds_run ys cs' vx bit0 rest1 R2 hl' hys h2 hvx
            have hR2 : R2 = out :: rest := by
              have := hf2 rest; rw [h2] at this; exact Option.some.inj this
            subst hR2
            simp only [opEqual, Option.some.injEq] at h3
            subst h3
            have harg0 := argCount_ok hox.inp
            refine ⟨Wx ++ W2, (if encodeNum k = out then [1] else []), rest, by simp,
              fun r => ?_, ?_, fun _ ht' => ?_, fun _ ht' => ?_, fun ht' => ?_⟩
            · simp only [exec, execThresh, Option.bind_eq_bind, List.append_assoc,
                hox.frame (W2 ++ r), Option.bind_some, List.singleton_append, hf2 r, opEqual]
            · generalize hsum : ((cx :: cs').map Correctness.argCount).sum = s
              cases s with
              | zero =>
                simp only [List.map_cons, List.sum_cons] at hsum
                simp [InputOK, harg0.1 (by omega), ha0 (by omega)]
              | succ s' =>
                cases s' with
                | zero =>
                  simp only [List.map_cons, List.sum_cons] at hsum
                  simp only [InputOK]
                  by_cases hc0 : Correctness.argCount cx = 0
                  · rw [harg0.1 hc0, List.nil_append]; exact ha1 (by omega)
                  · rw [ha0 (by omega), List.append_nil]; exact harg0.2 (by omega)
                | succ _ => exact trivial
            · split at ht' <;> simp_all [truthy]
            · split at ht' <;> simp_all [truthy]
            · split at ht'
              · rename_i heq
                have hkc : k = bit0 + cnt2 := by
                  have := congrArg decRaw heq
                  rw [decRaw_encodeNat, hdout] at this
                  omega
                cases htv : truthy vx with
                | true =>
                  simp only [bit0, htv, if_true] at hkc
                  show SemAtLeast E (· ∈ Wx ++ W2) k (x :: ys)
                  rw [hkc, Nat.add_comm 1 cnt2]
                  exact Or.inl ⟨Sem_append_left (hox.sem htv),
                    SemAtLeast_mono (fun _ he => List.mem_append_right _ he) cnt2 ys hsem2⟩
                | false =>
                  have hkc' : k = cnt2 := by simpa [bit0, htv] using hkc
                  show SemAtLeast E (· ∈ Wx ++ W2) k (x :: ys)
                  rw [hkc']
                  obtain ⟨m, rfl⟩ : ∃ m, cnt2 = m + 1 := ⟨cnt2 - 1, by omega⟩
                  exact Or.inr (SemAtLeast_mono (fun _ he => List.mem_append_right _ he) (m + 1) ys hsem2)
              · simp [truthy] at ht'
          dis := fun _ => by
            obtain ⟨Wx, hpx, hfx⟩ := sx.dis hdx
            have hysd : ∀ i (hi : i < ys.length),
                let c' := cs'[i]'(hl' ▸ hi)
                c'.base = .W ∧ c'.dissatisfiable = true ∧ Sound E ys[i] c' := fun i hi => by
              have hc' := hysok (cs'[i]'(hl' ▸ hi)) (List.getElem_mem ..)
              exact ⟨hc'.1, hc'.2.2, hxs (i + 1) (by simp; omega)⟩
            obtain ⟨W2, hp2, hf2⟩ := execAdds_dis ys cs' hl' hysd
            refine ⟨Wx ++ W2, fun e he => ?_, fun r => ?_⟩
            · rcases List.mem_append.mp he with he | he
              · exact Pub.mono (fun _ h => by simp [keysOf, keysOfList, h])
                  (fun _ h => by simp [hashesOf, hashesOfList, h]) (hpx e he)
              · rcases hp2 e he with h | h | h | ⟨h1, p, hp, h2⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl (by simp [keysOf, keysOfList, h])))
                · exact Or.inr (Or.inr (Or.inr ⟨h1, p, by simp [hashesOf, hashesOfList, hp], h2⟩))
            · simp only [exec, execThresh, Option.bind_eq_bind, List.append_assoc,
                hfx (W2 ++ r), Option.bind_some, List.singleton_append, hf2 r, opEqual]
              have hne : encodeNum k ≠ [] := by
                intro h0
                have : encodeNum (k : Nat) = encodeNum (0 : Nat) := by
                  rw [show encodeNum (0 : Nat) = [] from encodeNum_zero]; exact h0
                have := encodeNat_inj this
                omega
              simp [hne] }

/-! ### Main inductive correctness soundness theorem -/

private theorem lift1_corr {fc : Correctness → Option Correctness} {fm : Malleability → Malleability}
    {tx t : Ty} (h : Ty.lift1 fc fm tx = some t) : fc tx.corr = some t.corr := by
  unfold Ty.lift1 at h
  cases hc : fc tx.corr with
  | none => simp [hc] at h
  | some c' => simp [hc] at h; subst h; rfl

private theorem lift2_corr {fc : Correctness → Correctness → Option Correctness}
    {fm : Malleability → Malleability → Malleability} {tx ty t : Ty}
    (h : Ty.lift2 fc fm tx ty = some t) : fc tx.corr ty.corr = some t.corr := by
  unfold Ty.lift2 at h
  cases hc : fc tx.corr ty.corr with
  | none => simp [hc] at h
  | some c' => simp [hc] at h; subst h; rfl

mutual
/-- Every well-typed Miniscript fragment satisfies its operational `Correctness` specification. -/
theorem correctness_sound (hE : EnvC E) : ∀ (φ : Ms) (t : Ty),
    typeOf φ = some t → Sound E φ t.corr
  | .tru, t, h => by simp [typeOf] at h; subst h; exact sound_tru
  | .fls, t, h => by simp [typeOf] at h; subst h; exact sound_fls
  | .pkK k, t, h => by simp [typeOf] at h; subst h; exact sound_pkK hE k
  | .pkH k, t, h => by simp [typeOf] at h; subst h; exact sound_pkH hE k
  | .after n, t, h => by
    simp only [typeOf] at h; split at h
    · rename_i hn; simp at h; subst h; exact sound_after hn.1
    · cases h
  | .older n, t, h => by
    simp only [typeOf] at h; split at h
    · rename_i hn; simp at h; subst h; exact sound_older hn.1
    · cases h
  | .hash kind hv, t, h => by simp [typeOf] at h; subst h; exact sound_hash hE kind hv
  | .multi k keys, t, h => by
    simp only [typeOf] at h; split at h
    · rename_i hk; simp at h; subst h; exact sound_multi hk.1
    · cases h
  | .multiA k keys, t, h => by
    simp only [typeOf] at h; split at h
    · rename_i hk; simp at h; subst h; exact sound_multiA hk.1 hk.2.1 hk.2.2
    · cases h
  | .alt x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    exact sound_alt (correctness_sound hE x tx htx) (lift1_corr hc)
  | .swap x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    exact sound_swap (correctness_sound hE x tx htx) (lift1_corr hc)
  | .check x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    exact sound_check (correctness_sound hE x tx htx) (lift1_corr hc)
  | .dupIf x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    exact sound_dupIf (correctness_sound hE x tx htx) (lift1_corr hc)
  | .verify x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    exact sound_verify (correctness_sound hE x tx htx) (lift1_corr hc)
  | .nonZero x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    exact sound_nonZero (correctness_sound hE x tx htx) (lift1_corr hc)
  | .zeroNotEqual x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    exact sound_zeroNotEqual (correctness_sound hE x tx htx) (lift1_corr hc)
  | .andV x y, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, ty, hty, hc⟩ := h
    exact sound_andV (correctness_sound hE x tx htx) (correctness_sound hE y ty hty) (lift2_corr hc)
  | .andB x y, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, ty, hty, hc⟩ := h
    exact sound_andB (correctness_sound hE x tx htx) (correctness_sound hE y ty hty) (lift2_corr hc)
  | .orB x z, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    exact sound_orB (correctness_sound hE x tx htx) (correctness_sound hE z tz htz) (lift2_corr hc)
  | .orD x z, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    exact sound_orD (correctness_sound hE x tx htx) (correctness_sound hE z tz htz) (lift2_corr hc)
  | .orC x z, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    exact sound_orC (correctness_sound hE x tx htx) (correctness_sound hE z tz htz) (lift2_corr hc)
  | .orI x z, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    exact sound_orI (correctness_sound hE x tx htx) (correctness_sound hE z tz htz) (lift2_corr hc)
  | .andOr x y z, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, ty, hty, tz, htz, hc⟩ := h
    have hcc : Correctness.andOr tx.corr ty.corr tz.corr = some t.corr := by
      unfold Ty.andOr at hc
      cases h0 : Correctness.andOr tx.corr ty.corr tz.corr with
      | none => simp [h0] at hc
      | some c' => simp [h0] at hc; subst hc; rfl
    exact sound_andOr (correctness_sound hE x tx htx) (correctness_sound hE y ty hty)
      (correctness_sound hE z tz htz) hcc
  | .thresh k xs, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ts, hts, hth⟩ := h
    split at hth
    · rename_i hk
      obtain ⟨hl, hxs⟩ := correctness_sound_list hE xs ts hts
      have hcc : Correctness.threshold k (ts.map Ty.corr) = some t.corr := by
        unfold Ty.threshold at hth
        cases h0 : Correctness.threshold k (ts.map Ty.corr) with
        | none => simp [h0] at hth
        | some c' => simp [h0] at hth; subst hth; rfl
      refine sound_thresh hk.1 hk.2 (by simp [hl]) (fun i hi => ?_) hcc
      simpa using hxs i hi
    · cases hth

theorem correctness_sound_list (hE : EnvC E) : ∀ (xs : List Ms) (ts : List Ty),
    typeOfList xs = some ts →
    ∃ (hl : xs.length = ts.length),
      ∀ i (hi : i < xs.length), Sound E xs[i] (ts[i]'(hl ▸ hi)).corr
  | [], ts, h => by
    simp [typeOfList] at h; subst h; exact ⟨rfl, fun _ hi => by simp at hi⟩
  | x :: xs, ts, h => by
    simp only [typeOfList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨tx, htx, ts', hts', rfl⟩ := h
    have hx := correctness_sound hE x tx htx
    obtain ⟨hl, hxs⟩ := correctness_sound_list hE xs ts' hts'
    refine ⟨by simp [hl], fun i hi => ?_⟩
    cases i with
    | zero => simpa using hx
    | succ j => simpa using hxs j (by simp at hi; omega)
end

/-- Top-level consensus soundness for a B-typed Miniscript: any witness `W` whose Bitcoin Script
execution leaves a single truthy element `[v]` satisfies the lifted spending policy `Sem E (· ∈ W) φ`
(no stack manipulation or clean-stack violation can bypass the spending conditions). -/
theorem miniscript_sound (hE : EnvC E) {φ : Ms} {t : Ty}
    (ht : typeOf φ = some t) (hb : t.corr.base = .B) {W : Stack} {v : Elem}
    (hex : exec E φ W = some [v]) (hv : truthy v = true) :
    Sem E (· ∈ W) φ := by
  have sb := (correctness_sound hE φ t ht).toB hb
  obtain ⟨W0, v0, rest, hW, hok⟩ := sb.run W [v] hex
  have hout := hok.frame.out (by rw [← hW]; exact hex)
  have hr : rest = [] := by
    have := congrArg List.length hout; simp at this; exact this
  subst hr
  simp only [List.append_nil, List.cons.injEq, and_true] at hW hout
  subst hW; subst hout
  exact hok.sem hv

/-! ### Upstream `Type::sanity_checks` / `Correctness::sanity_checks` invariants -/

/-- Structural invariants asserted by `Type::sanity_checks` and `Correctness::sanity_checks`
in `rust-miniscript/src/miniscript/types/{mod,correctness}.rs`. -/
def TypeSanity (t : Ty) : Prop :=
  (t.corr.base = .K → t.corr.unit = true) ∧
  (t.corr.base = .V → t.corr.unit = false ∧ t.corr.dissatisfiable = false) ∧
  (t.corr.base = .W → t.corr.input ≠ .oneNonZero ∧ t.corr.input ≠ .anyNonZero) ∧
  (t.corr.input = .zero → t.mall ≠ .malleable) ∧
  ∀ d s, t.mall = .nonMalleable d s →
    (t.corr.dissatisfiable = true → d ≠ .none) ∧
    (t.corr.base = .V → d = .none) ∧
    (t.corr.base = .K → s = true)

private theorem sanity_alt {tx t : Ty} (hx : TypeSanity tx) (h : Ty.castAlt tx = some t) :
    TypeSanity t := by
  unfold Ty.castAlt Ty.lift1 Correctness.castAlt Malleability.castAlt at h
  cases hb : tx.corr.base <;> simp [hb] at h
  subst h
  obtain ⟨_, _, _, _, hm⟩ := hx
  refine ⟨by simp, by simp, by simp, by simp, fun d s hms => ?_⟩
  have ⟨h1, _, _⟩ := hm d s hms
  exact ⟨h1, by simp, by simp⟩

private theorem sanity_swap {tx t : Ty} (hx : TypeSanity tx) (h : Ty.castSwap tx = some t) :
    TypeSanity t := by
  unfold Ty.castSwap Ty.lift1 Correctness.castSwap Malleability.castSwap at h
  cases hb : tx.corr.base <;> simp [hb] at h
  cases hi : tx.corr.input <;> simp [hi] at h <;> subst h <;>
    exact ⟨by simp, by simp, by simp, by simp, fun d s hms => ⟨(hx.2.2.2.2 d s hms).1, by simp, by simp⟩⟩

private theorem sanity_check {tx t : Ty} (hx : TypeSanity tx) (h : Ty.castCheck tx = some t) :
    TypeSanity t := by
  unfold Ty.castCheck Ty.lift1 Correctness.castCheck Malleability.castCheck at h
  cases hb : tx.corr.base <;> simp [hb] at h
  subst h
  obtain ⟨_, _, _, hz, hm⟩ := hx
  refine ⟨by simp, by simp, by simp, hz, fun d s hms => ⟨(hm d s hms).1, by simp, by simp⟩⟩

private theorem sanity_dupIf {tx t : Ty} (h : Ty.castDupIf tx = some t) :
    TypeSanity t := by
  unfold Ty.castDupIf Ty.lift1 Correctness.castDupIf Malleability.castDupIf
    Malleability.castDissatIfForced at h
  cases hb : tx.corr.base <;> simp [hb] at h
  cases hi : tx.corr.input <;> simp [hi] at h
  subst h
  refine ⟨by simp, by simp, by simp, by simp, fun d s hms => ?_⟩
  cases hxm : tx.mall with
  | malleable => simp [hxm] at hms
  | nonMalleable dx sx =>
    simp [hxm] at hms
    obtain ⟨rfl, rfl⟩ := hms
    refine ⟨fun _ => ?_, by simp, by simp⟩
    split <;> simp

private theorem sanity_verify {tx t : Ty} (hx : TypeSanity tx) (h : Ty.castVerify tx = some t) :
    TypeSanity t := by
  unfold Ty.castVerify Ty.lift1 Correctness.castVerify Malleability.castVerify
    Malleability.withDissat at h
  cases hb : tx.corr.base <;> simp [hb] at h
  subst h
  refine ⟨by simp, by simp, by simp, fun hi => ?_, fun d s hms => ?_⟩
  · cases hxm : tx.mall with
    | malleable => exact absurd hxm (hx.2.2.2.1 hi)
    | nonMalleable dx sx => simp
  · cases hxm : tx.mall with
    | malleable => simp [hxm] at hms
    | nonMalleable dx sx =>
      simp [hxm] at hms; obtain ⟨rfl, rfl⟩ := hms
      exact ⟨by simp, fun _ => rfl, by simp⟩

private theorem sanity_nonZero {tx t : Ty} (h : Ty.castNonZero tx = some t) :
    TypeSanity t := by
  unfold Ty.castNonZero Ty.lift1 Correctness.castNonZero Malleability.castNonZero
    Malleability.castDissatIfForced at h
  by_cases hni : tx.corr.input ≠ .oneNonZero ∧ tx.corr.input ≠ .anyNonZero
  · simp [hni] at h
  · simp only [hni, ↓reduceIte] at h
    cases hb : tx.corr.base <;> simp [hb] at h
    subst h
    refine ⟨by simp, by simp, by simp, fun hi => ?_, fun d s hms => ?_⟩
    · simp at hi; rw [hi] at hni; simp at hni
    · cases hxm : tx.mall with
      | malleable => simp [hxm] at hms
      | nonMalleable dx sx =>
        simp [hxm] at hms; obtain ⟨rfl, rfl⟩ := hms
        refine ⟨fun _ => ?_, by simp, by simp⟩
        split <;> simp

private theorem sanity_zeroNotEqual {tx t : Ty} (hx : TypeSanity tx)
    (h : Ty.castZeroNotEqual tx = some t) : TypeSanity t := by
  unfold Ty.castZeroNotEqual Ty.lift1 Correctness.castZeroNotEqual Malleability.castZeroNotEqual at h
  cases hb : tx.corr.base <;> simp [hb] at h
  subst h
  exact ⟨by simp, by simp, by simp, hx.2.2.2.1, fun d s hms => ⟨(hx.2.2.2.2 d s hms).1, by simp, by simp⟩⟩

private theorem sanity_andB {tx ty t : Ty} (hx : TypeSanity tx) (hy : TypeSanity ty)
    (h : Ty.andB tx ty = some t) : TypeSanity t := by
  unfold Ty.andB Ty.lift2 Correctness.andB Malleability.andB at h
  cases hbx : tx.corr.base <;> cases hby : ty.corr.base <;> simp [hbx, hby] at h
  subst h
  refine ⟨by simp, by simp, by simp, fun hi => ?_, fun d s hms => ?_⟩
  · have ⟨hix, hiy⟩ : tx.corr.input = .zero ∧ ty.corr.input = .zero := by
      cases hx1 : tx.corr.input <;> cases hy1 : ty.corr.input <;>
        simp [hx1, hy1, Correctness.andInput] at hi ⊢
    cases hmx : tx.mall with
    | malleable => exact absurd hmx (hx.2.2.2.1 hix)
    | nonMalleable dx sx =>
      cases hmy : ty.mall with
      | malleable => exact absurd hmy (hy.2.2.2.1 hiy)
      | nonMalleable dy sy => simp
  · cases hmx : tx.mall with
    | malleable => simp [hmx] at hms
    | nonMalleable dx sx =>
      cases hmy : ty.mall with
      | malleable => simp [hmx, hmy] at hms
      | nonMalleable dy sy =>
        simp [hmx, hmy] at hms
        obtain ⟨rfl, rfl⟩ := hms
        refine ⟨fun hd => ?_, by simp, by simp⟩
        simp only [Bool.and_eq_true] at hd
        have hdx := (hx.2.2.2.2 dx sx hmx).1 hd.1
        have hdy := (hy.2.2.2.2 dy sy hmy).1 hd.2
        unfold Malleability.andBDissat
        simp only [hdx, hdy, false_and, ↓reduceIte]
        split
        · split <;> simp
        · simp

private theorem sanity_andV {tx ty t : Ty} (hx : TypeSanity tx) (hy : TypeSanity ty)
    (h : Ty.andV tx ty = some t) : TypeSanity t := by
  have hzero : Correctness.andInput tx.corr.input ty.corr.input = .zero →
      Malleability.andV tx.mall ty.mall ≠ .malleable := by
    intro hi
    have ⟨hix, hiy⟩ : tx.corr.input = .zero ∧ ty.corr.input = .zero := by
      cases hx1 : tx.corr.input <;> cases hy1 : ty.corr.input <;>
        simp [hx1, hy1, Correctness.andInput] at hi ⊢
    cases hmx : tx.mall with
    | malleable => exact absurd hmx (hx.2.2.2.1 hix)
    | nonMalleable dx sx =>
      cases hmy : ty.mall with
      | malleable => exact absurd hmy (hy.2.2.2.1 hiy)
      | nonMalleable dy sy => simp [Malleability.andV]
  unfold Ty.andV Ty.lift2 Correctness.andV at h
  cases hbx : tx.corr.base with
  | V =>
    cases hby : ty.corr.base with
    | B =>
      simp only [hbx, hby, Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨by simp, by simp, by simp, hzero, fun _ _ _ => ⟨by simp, by simp, by simp⟩⟩
    | K =>
      simp only [hbx, hby, Option.map_some, Option.some.injEq] at h; subst h
      refine ⟨fun _ => hy.1 hby, by simp, by simp, hzero, fun d s hms => ?_⟩
      unfold Malleability.andV at hms
      cases hmx : tx.mall <;> cases hmy : ty.mall <;> simp [hmx, hmy] at hms
      obtain ⟨rfl, rfl⟩ := hms
      exact ⟨by simp, by simp, fun _ => by simp [(hy.2.2.2.2 _ _ hmy).2.2 hby]⟩
    | V =>
      simp only [hbx, hby, Option.map_some, Option.some.injEq] at h; subst h
      refine ⟨by simp, fun _ => ⟨(hy.2.1 hby).1, rfl⟩, by simp, hzero, fun d s hms => ?_⟩
      unfold Malleability.andV at hms
      cases hmx : tx.mall <;> cases hmy : ty.mall <;> simp [hmx, hmy] at hms
      obtain ⟨rfl, rfl⟩ := hms
      have hdy := (hy.2.2.2.2 _ _ hmy).2.1 hby
      subst hdy
      exact ⟨by simp, fun _ => rfl, by simp⟩
    | W => simp [hbx, hby] at h
  | B | K | W => simp [hbx] at h

/-- Helper: a `zero`-input well-typed fragment that is `dissatisfiable` cannot have `signed = false`
or `dissat ≠ .unique` — in fact, `zero` + `dissatisfiable` implies `signed = true` and `dissat = .unique`
(only `0` and expressions equivalent to `0` have `z` and `d`!). -/
def ZeroDissatInv (t : Ty) : Prop :=
  t.corr.input = .zero → t.corr.dissatisfiable = true →
    t.mall = .nonMalleable .unique true

private theorem zd_andB {tx ty t : Ty} (hx : ZeroDissatInv tx) (hy : ZeroDissatInv ty)
    (h : Ty.andB tx ty = some t) : ZeroDissatInv t := by
  intro hi hd
  unfold Ty.andB Ty.lift2 Correctness.andB Malleability.andB at h
  cases hbx : tx.corr.base <;> cases hby : ty.corr.base <;> simp [hbx, hby] at h
  subst h
  have ⟨hix, hiy⟩ : tx.corr.input = .zero ∧ ty.corr.input = .zero := by
    cases hx1 : tx.corr.input <;> cases hy1 : ty.corr.input <;>
      simp [hx1, hy1, Correctness.andInput] at hi ⊢
  simp only [Bool.and_eq_true] at hd
  rw [hx hix hd.1, hy hiy hd.2]; rfl

private theorem zd_orB {tx tz t : Ty} (hx : ZeroDissatInv tx) (hz : ZeroDissatInv tz)
    (h : Ty.orB tx tz = some t) : ZeroDissatInv t := by
  intro hi _
  unfold Ty.orB Ty.lift2 Correctness.orB Malleability.orB at h
  cases hdx : tx.corr.dissatisfiable <;> cases hdz : tz.corr.dissatisfiable <;>
    cases hbx : tx.corr.base <;> cases hbz : tz.corr.base <;> simp [hdx, hdz, hbx, hbz] at h
  subst h
  have ⟨hix, hiz⟩ : tx.corr.input = .zero ∧ tz.corr.input = .zero := by
    cases hx1 : tx.corr.input <;> cases hz1 : tz.corr.input <;>
      simp [hx1, hz1, Correctness.orBInput] at hi ⊢
  rw [hx hix hdx, hz hiz hdz]; rfl

private theorem zd_orD {tx tz t : Ty} (hx : ZeroDissatInv tx) (hz : ZeroDissatInv tz)
    (h : Ty.orD tx tz = some t) : ZeroDissatInv t := by
  intro hi hd
  unfold Ty.orD Ty.lift2 Correctness.orD Malleability.orD at h
  cases hdx : tx.corr.dissatisfiable <;> cases hux : tx.corr.unit <;>
    cases hbx : tx.corr.base <;> cases hbz : tz.corr.base <;> simp [hdx, hux, hbx, hbz] at h
  subst h
  have ⟨hix, hiz⟩ : tx.corr.input = .zero ∧ tz.corr.input = .zero := by
    cases hx1 : tx.corr.input <;> cases hz1 : tz.corr.input <;>
      simp [hx1, hz1, Correctness.orDInput] at hi ⊢
  rw [hx hix hdx, hz hiz hd]; rfl

private theorem zd_andOr {ta tb tc t : Ty} (ha : ZeroDissatInv ta) (hb : TypeSanity tb)
    (hc : ZeroDissatInv tc) (h : Ty.andOr ta tb tc = some t) : ZeroDissatInv t := by
  intro hi hd
  unfold Ty.andOr Correctness.andOr at h
  cases hda : ta.corr.dissatisfiable with
  | false => simp [hda] at h
  | true =>
    cases hua : ta.corr.unit with
    | false => simp [hda, hua] at h
    | true =>
      simp only [hda, hua, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hba : ta.corr.base <;> cases hbb : tb.corr.base <;> cases hbc : tc.corr.base <;>
        simp [hba, hbb, hbc] at h
      all_goals
        subst h
        have ⟨hia, hib, hic⟩ : ta.corr.input = .zero ∧ tb.corr.input = .zero ∧ tc.corr.input = .zero := by
          cases h1 : ta.corr.input <;> cases h2 : tb.corr.input <;> cases h3 : tc.corr.input <;>
            simp [h1, h2, h3, Correctness.andOrInput] at hi ⊢
        unfold Malleability.andOr
        rw [ha hia hda, hc hic hd]
        cases hmb : tb.mall with
        | malleable => exact absurd hmb (hb.2.2.2.1 hib)
        | nonMalleable db sb => cases db <;> rfl

private theorem thresh_zero_fold {ts : List Ty}
    (hzd : ∀ t ∈ ts, ZeroDissatInv t ∧ t.corr.dissatisfiable = true)
    (h0 : ((ts.map Ty.corr).map Correctness.argCount).sum = 0) :
    (ts.map Ty.mall).foldl (fun acc m => match acc, m with
      | none, _ => none
      | some _, .malleable => none
      | some (c, u), .nonMalleable d s => some (c + (if s then 1 else 0), u && d == .unique))
      (some (0, true)) = some (ts.length, true) := by
  suffices ∀ (acc : Nat),
      (ts.map Ty.mall).foldl (fun acc m => match acc, m with
        | none, _ => none
        | some _, .malleable => none
        | some (c, u), .nonMalleable d s => some (c + (if s then 1 else 0), u && d == .unique))
        (some (acc, true)) = some (acc + ts.length, true) by
    simpa using this 0
  induction ts with
  | nil => intro acc; simp
  | cons t ts ih =>
    intro acc
    simp only [List.map_cons, List.sum_cons] at h0
    have ⟨htzd, htd⟩ := hzd t (by simp)
    have hti : t.corr.input = .zero := by
      cases hi : t.corr.input <;> simp [Correctness.argCount, hi] at h0 ⊢
    have htm : t.mall = .nonMalleable .unique true := htzd hti htd
    simp only [List.map_cons, List.foldl_cons, htm]
    change (ts.map Ty.mall).foldl _ (some (acc + 1, true)) = _
    rw [ih (fun t' ht' => hzd t' (List.mem_cons_of_mem _ ht')) (by omega) (acc + 1)]
    congr 1; congr 1; simp only [List.length_cons]; omega

private theorem sanity_leaf {t : Ty}
    (h : (t.corr.base = .K → t.corr.unit = true) ∧
         (t.corr.base = .V → t.corr.unit = false ∧ t.corr.dissatisfiable = false) ∧
         (t.corr.base = .W → t.corr.input ≠ .oneNonZero ∧ t.corr.input ≠ .anyNonZero) ∧
         (t.corr.input = .zero → t.mall ≠ .malleable) ∧
         (match t.mall with
          | .malleable => True
          | .nonMalleable d s =>
            (t.corr.dissatisfiable = true → d ≠ .none) ∧
            (t.corr.base = .V → d = .none) ∧
            (t.corr.base = .K → s = true)) ∧
         (t.corr.input = .zero → t.corr.dissatisfiable = true → t.mall = .nonMalleable .unique true)) :
    TypeSanity t ∧ ZeroDissatInv t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨h1, h2, h3, h4, fun d s hm => ?_⟩, h6⟩
  rw [hm] at h5; exact h5

private theorem sanity_orI {tx tz t : Ty} (sx : TypeSanity tx) (sz : TypeSanity tz)
    (h : Ty.orI tx tz = some t) : TypeSanity t ∧ ZeroDissatInv t := by
  have hne0 : (match tx.corr.input, tz.corr.input with | .zero, .zero => Input.one | _, _ => Input.any) ≠ .zero := by
    cases tx.corr.input <;> cases tz.corr.input <;> simp
  have hdis : ∀ dx sx' dz sz', tx.mall = .nonMalleable dx sx' → tz.mall = .nonMalleable dz sz' →
      (tx.corr.dissatisfiable || tz.corr.dissatisfiable) = true →
      (match dx, dz with
       | .none, .none => Dissat.none
       | .unique, .none => .unique
       | .none, .unique => .unique
       | _, _ => .unknown) ≠ .none := by
    intro dx sx' dz sz' hmx hmz hd
    rcases Bool.or_eq_true _ _ |>.mp hd with hdx | hdz
    · have h1 := (sx.2.2.2.2 dx sx' hmx).1 hdx
      cases dx <;> cases dz <;> simp_all
    · have h2 := (sz.2.2.2.2 dz sz' hmz).1 hdz
      cases dx <;> cases dz <;> simp_all
  unfold Ty.orI Ty.lift2 Correctness.orI Malleability.orI at h
  cases hbx : tx.corr.base <;> cases hbz : tz.corr.base <;> simp [hbx, hbz] at h
  · subst h
    refine ⟨⟨by simp, by simp, by simp, fun hi => absurd hi hne0, fun d s hm => ?_⟩,
      fun hi => absurd hi hne0⟩
    cases hmx : tx.mall <;> cases hmz : tz.mall <;> simp [hmx, hmz] at hm
    split at hm <;> simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨fun hd => hdis _ _ _ _ hmx hmz hd, by simp, by simp⟩
  · subst h
    refine ⟨⟨fun _ => by simp [sx.1 hbx, sz.1 hbz], by simp, by simp,
      fun hi => absurd hi hne0, fun d s hm => ?_⟩, fun hi => absurd hi hne0⟩
    cases hmx : tx.mall <;> cases hmz : tz.mall <;> simp [hmx, hmz] at hm
    split at hm <;> simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨fun hd => hdis _ _ _ _ hmx hmz hd, by simp,
      fun _ => by simp [(sx.2.2.2.2 _ _ hmx).2.2 hbx, (sz.2.2.2.2 _ _ hmz).2.2 hbz]⟩
  · subst h
    refine ⟨⟨by simp, fun _ => ⟨by simp [(sx.2.1 hbx).1], by simp [(sx.2.1 hbx).2, (sz.2.1 hbz).2]⟩,
      by simp, fun hi => absurd hi hne0, fun d s hm => ?_⟩, fun hi => absurd hi hne0⟩
    cases hmx : tx.mall <;> cases hmz : tz.mall <;> simp [hmx, hmz] at hm
    split at hm <;> simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    have h1 := (sx.2.2.2.2 _ _ hmx).2.1 hbx
    have h2 := (sz.2.2.2.2 _ _ hmz).2.1 hbz
    subst h1; subst h2
    exact ⟨by simp [(sx.2.1 hbx).2, (sz.2.1 hbz).2], fun _ => rfl, by simp⟩

private theorem sanity_andOr {tx ty tz t : Ty} (zdx : ZeroDissatInv tx)
    (sy : TypeSanity ty) (sz : TypeSanity tz) (zdz : ZeroDissatInv tz)
    (h : Ty.andOr tx ty tz = some t) : TypeSanity t ∧ ZeroDissatInv t := by
  refine ⟨?_, zd_andOr zdx sy zdz h⟩
  have hzero : tx.corr.dissatisfiable = true →
      Correctness.andOrInput tx.corr.input ty.corr.input tz.corr.input = .zero →
      Malleability.andOr tx.mall ty.mall tz.mall ≠ .malleable := by
    intro hdx hi
    have ⟨hix, hiy, hiz⟩ : tx.corr.input = .zero ∧ ty.corr.input = .zero ∧ tz.corr.input = .zero := by
      cases h1 : tx.corr.input <;> cases h2 : ty.corr.input <;> cases h3 : tz.corr.input <;>
        simp [h1, h2, h3, Correctness.andOrInput] at hi ⊢
    unfold Malleability.andOr
    rw [zdx hix hdx]
    cases hmy : ty.mall with
    | malleable => exact absurd hmy (sy.2.2.2.1 hiy)
    | nonMalleable dy sy' =>
      cases hmz : tz.mall with
      | malleable => exact absurd hmz (sz.2.2.2.1 hiz)
      | nonMalleable dz sz' => simp
  have hdis : ∀ (as_ : Bool) (dy dz : Dissat) (sz' : Bool),
      tz.mall = .nonMalleable dz sz' → tz.corr.dissatisfiable = true →
      (match as_, dy, dz with
       | _, .none, .unique => Dissat.unique
       | true, _, .unique => .unique
       | _, .none, .none => .none
       | true, _, .none => .none
       | _, _, _ => .unknown) ≠ Dissat.none := by
    intro as_ dy dz sz' hmz hd
    have hdz := (sz.2.2.2.2 dz sz' hmz).1 hd
    cases as_ <;> cases dy <;> cases dz <;> simp_all
  unfold Ty.andOr Correctness.andOr at h
  cases hdx : tx.corr.dissatisfiable <;> cases hux : tx.corr.unit <;>
    cases hbx : tx.corr.base <;> cases hby : ty.corr.base <;> cases hbz : tz.corr.base <;>
    simp [hdx, hux, hbx, hby, hbz] at h
  · subst h
    refine ⟨by simp, by simp, by simp, hzero hdx, fun d s hm => ?_⟩
    unfold Malleability.andOr at hm
    cases hmx : tx.mall <;> cases hmy : ty.mall <;> cases hmz : tz.mall <;> simp [hmx, hmy, hmz] at hm
    split at hm <;> simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨fun hd => hdis _ _ _ _ hmz hd, by simp, by simp⟩
  · subst h
    refine ⟨fun _ => by simp [sy.1 hby, sz.1 hbz], by simp, by simp, hzero hdx, fun d s hm => ?_⟩
    unfold Malleability.andOr at hm
    cases hmx : tx.mall <;> cases hmy : ty.mall <;> cases hmz : tz.mall <;> simp [hmx, hmy, hmz] at hm
    split at hm <;> simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨fun hd => hdis _ _ _ _ hmz hd, by simp,
      fun _ => by simp [(sy.2.2.2.2 _ _ hmy).2.2 hby, (sz.2.2.2.2 _ _ hmz).2.2 hbz]⟩
  · subst h
    refine ⟨by simp, fun _ => ⟨by simp [(sy.2.1 hby).1], (sz.2.1 hbz).2⟩, by simp,
      hzero hdx, fun d s hm => ?_⟩
    unfold Malleability.andOr at hm
    cases hmx : tx.mall with
    | malleable => simp [hmx] at hm
    | nonMalleable ad as_ =>
      cases hmy : ty.mall with
      | malleable => simp [hmx, hmy] at hm
      | nonMalleable dy sy' =>
        cases hmz : tz.mall with
        | malleable => simp [hmx, hmy, hmz] at hm
        | nonMalleable dz sz' =>
          simp only [hmx, hmy, hmz] at hm
          split at hm <;> simp at hm
          obtain ⟨rfl, rfl⟩ := hm
          have hdy := (sy.2.2.2.2 _ _ hmy).2.1 hby
          have hdz := (sz.2.2.2.2 _ _ hmz).2.1 hbz
          subst hdy; subst hdz
          refine ⟨by simp [(sz.2.1 hbz).2], fun _ => ?_, by simp⟩
          cases as_ <;> rfl

mutual
private theorem type_sanity_full : ∀ (φ : Ms) (t : Ty), typeOf φ = some t →
    TypeSanity t ∧ ZeroDissatInv t
  | .tru, t, h => by
    simp [typeOf] at h; subst h
    exact sanity_leaf (by dsimp [Ty.TRUE, Correctness.TRUE, Malleability.TRUE]; decide)
  | .fls, t, h => by
    simp [typeOf] at h; subst h
    exact sanity_leaf (by dsimp [Ty.FALSE, Correctness.FALSE, Malleability.FALSE]; decide)
  | .pkK _, t, h => by
    simp [typeOf] at h; subst h
    exact sanity_leaf (by dsimp [Ty.pkK, Correctness.pkK, Malleability.pkK]; decide)
  | .pkH _, t, h => by
    simp [typeOf] at h; subst h
    exact sanity_leaf (by dsimp [Ty.pkH, Correctness.pkH, Malleability.pkH]; decide)
  | .after _, t, h | .older _, t, h => by
    simp only [typeOf] at h; split at h
    · simp at h; subst h
      exact sanity_leaf (by dsimp [Ty.time, Correctness.time, Malleability.time]; decide)
    · cases h
  | .hash _ _, t, h => by
    simp [typeOf] at h; subst h
    exact sanity_leaf (by dsimp [Ty.hash, Correctness.hash, Malleability.hash]; decide)
  | .multi _ _, t, h => by
    simp only [typeOf] at h; split at h
    · simp at h; subst h
      exact sanity_leaf (by dsimp [Ty.multi, Correctness.multi, Malleability.multi]; decide)
    · cases h
  | .multiA _ _, t, h => by
    simp only [typeOf] at h; split at h
    · simp at h; subst h
      exact sanity_leaf (by dsimp [Ty.multiA, Correctness.multiA, Malleability.multiA]; decide)
    · cases h
  | .alt x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    obtain ⟨sx, _⟩ := type_sanity_full x tx htx
    refine ⟨sanity_alt sx hc, fun hi => ?_⟩
    unfold Ty.castAlt Ty.lift1 Correctness.castAlt at hc
    cases hb : tx.corr.base <;> simp [hb] at hc; subst hc; simp at hi
  | .swap x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    obtain ⟨sx, _⟩ := type_sanity_full x tx htx
    refine ⟨sanity_swap sx hc, fun hi => ?_⟩
    unfold Ty.castSwap Ty.lift1 Correctness.castSwap at hc
    cases hb : tx.corr.base <;> simp [hb] at hc
    cases hx : tx.corr.input <;> simp [hx] at hc <;> subst hc <;> simp at hi
  | .check x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    obtain ⟨sx, zdx⟩ := type_sanity_full x tx htx
    refine ⟨sanity_check sx hc, fun hi hd => ?_⟩
    unfold Ty.castCheck Ty.lift1 Correctness.castCheck Malleability.castCheck at hc
    cases hb : tx.corr.base <;> simp [hb] at hc; subst hc
    exact zdx hi hd
  | .dupIf x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    obtain ⟨_, _⟩ := type_sanity_full x tx htx
    refine ⟨sanity_dupIf hc, fun hi => ?_⟩
    unfold Ty.castDupIf Ty.lift1 Correctness.castDupIf at hc
    cases hb : tx.corr.base <;> simp [hb] at hc
    cases hx : tx.corr.input <;> simp [hx] at hc; subst hc; simp at hi
  | .verify x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    obtain ⟨sx, _⟩ := type_sanity_full x tx htx
    refine ⟨sanity_verify sx hc, fun _ hd => ?_⟩
    unfold Ty.castVerify Ty.lift1 Correctness.castVerify at hc
    cases hb : tx.corr.base <;> simp [hb] at hc; subst hc; simp at hd
  | .nonZero x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    obtain ⟨_, _⟩ := type_sanity_full x tx htx
    refine ⟨sanity_nonZero hc, fun hi => ?_⟩
    unfold Ty.castNonZero Ty.lift1 Correctness.castNonZero at hc
    by_cases hni : tx.corr.input ≠ .oneNonZero ∧ tx.corr.input ≠ .anyNonZero
    · simp [hni] at hc
    · simp only [hni, ↓reduceIte] at hc
      cases hb : tx.corr.base <;> simp [hb] at hc; subst hc; simp at hi; simp [hi] at hni
  | .zeroNotEqual x, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    obtain ⟨sx, zdx⟩ := type_sanity_full x tx htx
    refine ⟨sanity_zeroNotEqual sx hc, fun hi hd => ?_⟩
    unfold Ty.castZeroNotEqual Ty.lift1 Correctness.castZeroNotEqual Malleability.castZeroNotEqual at hc
    cases hb : tx.corr.base <;> simp [hb] at hc; subst hc; exact zdx hi hd
  | .andB x y, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, ty, hty, hc⟩ := h
    obtain ⟨sx, zdx⟩ := type_sanity_full x tx htx
    obtain ⟨sy, zdy⟩ := type_sanity_full y ty hty
    exact ⟨sanity_andB sx sy hc, zd_andB zdx zdy hc⟩
  | .andV x y, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, ty, hty, hc⟩ := h
    obtain ⟨sx, _⟩ := type_sanity_full x tx htx
    obtain ⟨sy, _⟩ := type_sanity_full y ty hty
    refine ⟨sanity_andV sx sy hc, fun _ hd => ?_⟩
    unfold Ty.andV Ty.lift2 Correctness.andV at hc
    cases hbx : tx.corr.base <;> cases hby : ty.corr.base <;> simp [hbx, hby] at hc <;>
      subst hc <;> simp at hd
  | .orB x z, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    obtain ⟨_, zdx⟩ := type_sanity_full x tx htx
    obtain ⟨_, zdz⟩ := type_sanity_full z tz htz
    refine ⟨?_, zd_orB zdx zdz hc⟩
    have hzd := zd_orB zdx zdz hc
    unfold Ty.orB Ty.lift2 Correctness.orB Malleability.orB at hc
    cases hdx : tx.corr.dissatisfiable <;> cases hdz' : tz.corr.dissatisfiable <;>
      cases hbx : tx.corr.base <;> cases hbz : tz.corr.base <;> simp [hdx, hdz', hbx, hbz] at hc
    subst hc
    refine ⟨by simp, by simp, by simp, fun hi => by rw [hzd hi rfl]; simp, fun d s hm => ?_⟩
    cases hmx : tx.mall <;> cases hmz : tz.mall <;> simp [hmx, hmz] at hm
    split at hm <;> simp at hm
    obtain ⟨rfl, rfl⟩ := hm; exact ⟨by simp, by simp, by simp⟩
  | .orD x z, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    obtain ⟨_, zdx⟩ := type_sanity_full x tx htx
    obtain ⟨sz, zdz⟩ := type_sanity_full z tz htz
    refine ⟨?_, zd_orD zdx zdz hc⟩
    unfold Ty.orD Ty.lift2 Correctness.orD Malleability.orD at hc
    cases hdx : tx.corr.dissatisfiable <;> cases hux : tx.corr.unit <;>
      cases hbx : tx.corr.base <;> cases hbz : tz.corr.base <;> simp [hdx, hux, hbx, hbz] at hc
    subst hc
    refine ⟨by simp, by simp, by simp, fun hi => ?_, fun d s hm => ?_⟩
    · have ⟨hix, hiz⟩ : tx.corr.input = .zero ∧ tz.corr.input = .zero := by
        cases h1 : tx.corr.input <;> cases h2 : tz.corr.input <;>
          simp [h1, h2, Correctness.orDInput] at hi ⊢
      rw [zdx hix hdx]
      cases hmz : tz.mall with
      | malleable => exact absurd hmz (sz.2.2.2.1 hiz)
      | nonMalleable dz sz' => simp
    · cases hmx : tx.mall <;> cases hmz : tz.mall <;> simp [hmx, hmz] at hm
      split at hm <;> simp at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨(sz.2.2.2.2 _ _ hmz).1, by simp, by simp⟩
  | .orC x z, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    obtain ⟨_, zdx⟩ := type_sanity_full x tx htx
    obtain ⟨sz, _⟩ := type_sanity_full z tz htz
    unfold Ty.orC Ty.lift2 Correctness.orC Malleability.orC at hc
    cases hdx : tx.corr.dissatisfiable <;> cases hux : tx.corr.unit <;>
      cases hbx : tx.corr.base <;> cases hbz : tz.corr.base <;> simp [hdx, hux, hbx, hbz] at hc
    subst hc
    refine ⟨⟨by simp, by simp, by simp, fun hi => ?_, fun d s hm => ?_⟩, fun _ hd => by simp at hd⟩
    · have ⟨hix, hiz⟩ : tx.corr.input = .zero ∧ tz.corr.input = .zero := by
        cases h1 : tx.corr.input <;> cases h2 : tz.corr.input <;>
          simp [h1, h2, Correctness.orDInput] at hi ⊢
      rw [zdx hix hdx]
      cases hmz : tz.mall with
      | malleable => exact absurd hmz (sz.2.2.2.1 hiz)
      | nonMalleable dz sz' => simp
    · cases hmx : tx.mall <;> cases hmz : tz.mall <;> simp [hmx, hmz] at hm
      split at hm <;> simp at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨by simp, fun _ => rfl, by simp⟩
  | .orI x z, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    exact sanity_orI (type_sanity_full x tx htx).1 (type_sanity_full z tz htz).1 hc
  | .andOr x y z, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, ty, hty, tz, htz, hc⟩ := h
    exact sanity_andOr (type_sanity_full x tx htx).2 (type_sanity_full y ty hty).1
      (type_sanity_full z tz htz).1 (type_sanity_full z tz htz).2 hc
  | .thresh k xs, t, h => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ts, hts, hth⟩ := h
    split at hth
    · rename_i hk
      obtain ⟨hl, hlist⟩ := type_sanity_list xs ts hts
      unfold Ty.threshold Correctness.threshold at hth
      cases hok : ((ts.map Ty.corr).zipIdx.all fun (x, i) => Correctness.threshChildOk (i == 0) x) with
      | false => simp [hok] at hth
      | true =>
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some,
          Option.some.injEq] at hth
        subst hth
        have halld : ∀ ti ∈ ts, ti.corr.dissatisfiable = true := by
          cases ts with
          | nil => intro _ hc; cases hc
          | cons t0 ts' =>
            change (((t0.corr :: ts'.map Ty.corr).zipIdx 0).all fun (x, i) =>
              Correctness.threshChildOk (i == 0) x) = true at hok
            rw [zipIdx_all_cons, Bool.and_eq_true] at hok
            intro ti hti
            rcases List.mem_cons.mp hti with rfl | hti
            · have h1 := hok.1
              simp only [Correctness.threshChildOk, beq_self_eq_true, ↓reduceIte,
                Bool.and_eq_true] at h1
              exact h1.2
            · exact (thresh_children_ok 1 (Nat.le_refl 1) hok.2 ti.corr (List.mem_map_of_mem hti)).2.2
        have hzd0 : ((ts.map Ty.corr).map Correctness.argCount).sum = 0 →
            Malleability.threshold k (ts.map Ty.mall) = .nonMalleable .unique true := by
          intro h0
          have hfold := thresh_zero_fold (fun ti hti => ⟨(hlist ti hti).2, halld ti hti⟩) h0
          unfold Malleability.threshold
          dsimp only
          erw [hfold]
          simp only [List.length_map, Bool.not_true]
          have hlt : ¬(ts.length < ts.length - k) := by omega
          have hgt : (ts.length > ts.length - k) = true := by simp; omega
          simp [hlt, hgt]
        have hsum0 : (match ((ts.map Ty.corr).map Correctness.argCount).sum with
            | 0 => Input.zero | 1 => Input.one | _ => Input.any) = .zero →
            ((ts.map Ty.corr).map Correctness.argCount).sum = 0 := by
          generalize ((ts.map Ty.corr).map Correctness.argCount).sum = s
          cases s with
          | zero => intro _; rfl
          | succ s' => cases s' <;> simp
        refine ⟨⟨by simp, by simp, by simp, fun hi => by rw [hzd0 (hsum0 hi)]; simp, fun d s hm => ?_⟩,
          fun hi _ => hzd0 (hsum0 hi)⟩
        dsimp only at hm
        unfold Malleability.threshold at hm
        dsimp only at hm
        split at hm
        · cases hm
        · split at hm
          · cases hm
          · simp only [Malleability.nonMalleable.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            refine ⟨fun _ => ?_, by simp, by simp⟩
            split <;> simp
    · cases hth

private theorem type_sanity_list : ∀ (xs : List Ms) (ts : List Ty),
    typeOfList xs = some ts →
    xs.length = ts.length ∧ ∀ t ∈ ts, TypeSanity t ∧ ZeroDissatInv t
  | [], ts, h => by simp [typeOfList] at h; subst h; exact ⟨rfl, fun _ ht => by cases ht⟩
  | x :: xs, ts, h => by
    simp only [typeOfList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨tx, htx, ts', hts', rfl⟩ := h
    have hx := type_sanity_full x tx htx
    obtain ⟨hl, hxs⟩ := type_sanity_list xs ts' hts'
    exact ⟨by simp [hl], fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸ hx) (hxs t)⟩
end

/-- Every well-typed Miniscript satisfies all `Type::sanity_checks` and
`Correctness::sanity_checks` invariants asserted by `rust-miniscript`. -/
theorem type_sanity {φ : Ms} {t : Ty} (ht : typeOf φ = some t) : TypeSanity t :=
  (type_sanity_full φ t ht).1

end TypeSystem
