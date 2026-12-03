import TypeSystem.Combinators
/-!
# Operational non-malleability soundness of the `s / f / e / m` rules

Under standard Bitcoin Script policy/consensus flags (`MINIMALIF`, `NULLFAIL`,
`NULLDUMMY`), single-signature-per-key unforgeability, hash collision resistance,
and distinct public keys (`NoDup (keysOf φ)`):

* **`s` (`signed = true`)**: no witness without signatures (`zeroEnv E`) can satisfy `φ`.
* **`f` (`dissat = .none`)**: no witness without signatures (`zeroEnv E`) can dissatisfy `φ`.
* **`e` (`dissat = .unique`)**: `φ` has a unique unsigned dissatisfaction under `zeroEnv E`.
* **`m` (`nonMalleable`)**: whenever `φ` is satisfiable under a key set `A`, there is a
  key subset `B ⊆ A ∩ keysOf φ` and a witness `W` that is the **unique** satisfaction of
  `φ` under `restrictEnv E B` — no third party seeing only those signatures can malleate
  `W` into any other valid satisfaction.
-/
namespace TypeSystem

/-! ### Cryptographic & policy environment and key restriction -/

/-- Cryptographic and script-flag assumptions for non-malleability. -/
structure EnvM (E : Env) : Prop extends EnvC E where
  minIf : E.minimalIf = true
  nFail : E.nullFail = true
  nDummy : E.nullDummy = true
  sig_unique : ∀ k s1 s2, E.sigOk k s1 = true → E.sigOk k s2 = true → s1 = s2
  hash_inj : ∀ kind e1 e2, e1.length = 32 → e2.length = 32 →
    E.hashFn kind e1 = E.hashFn kind e2 → e1 = e2
  hash160_inj : ∀ k1 k2, E.hashFn .hash160 k1 = E.hashFn .hash160 k2 → k1 = k2
  sig_len : ∀ k s, E.sigOk k s = true → s.length ≤ 520 ∧ k.length ≤ 520

/-- Restrict `E` so only keys satisfying `A` have valid signatures. -/
noncomputable def restrictEnv (E : Env) (A : Elem → Prop) : Env :=
  { E with sigOk := fun k s => @ite _ (A k) (Classical.propDecidable _) (E.sigOk k s) false }

/-- The unsigned attacker environment (no valid signatures for any key). -/
noncomputable def zeroEnv (E : Env) : Env := restrictEnv E (fun _ => False)

/-! Threshold parameter bound ensuring 4-byte `CScriptNum` encoding of intermediate counts. -/
mutual
def SmallThresh : Ms → Prop
  | .alt x | .swap x | .check x | .dupIf x | .verify x | .nonZero x | .zeroNotEqual x =>
    SmallThresh x
  | .andV x y | .andB x y | .orB x y | .orD x y | .orC x y | .orI x y =>
    SmallThresh x ∧ SmallThresh y
  | .andOr x y z => SmallThresh x ∧ SmallThresh y ∧ SmallThresh z
  | .thresh k xs => k < 256 ^ 3 ∧ SmallThreshList xs
  | _ => True

def SmallThreshList : List Ms → Prop
  | [] => True
  | x :: xs => SmallThresh x ∧ SmallThreshList xs
end

/-- Distinct keys (standard Miniscript non-malleability precondition) + 4-byte `thresh` bound. -/
def WfMall (φ : Ms) : Prop := (keysOf φ).Nodup ∧ SmallThresh φ

theorem EnvM.restrict {E : Env} (hE : EnvM E) (A : Elem → Prop) : EnvM (restrictEnv E A) where
  sig_truthy := fun k s h => by
    simp only [restrictEnv] at h
    split at h
    · exact hE.sig_truthy k s h
    · cases h
  nonpre := hE.nonpre
  minIf := hE.minIf
  nFail := hE.nFail
  nDummy := hE.nDummy
  sig_unique := fun k s1 s2 h1 h2 => by
    simp only [restrictEnv] at h1 h2
    by_cases hA : A k
    · simp only [hA, ↓reduceIte] at h1 h2; exact hE.sig_unique k s1 s2 h1 h2
    · simp only [hA, ↓reduceIte] at h1; cases h1
  hash_inj := hE.hash_inj
  hash160_inj := hE.hash160_inj
  sig_len := fun k s h => by
    simp only [restrictEnv] at h
    split at h
    · exact hE.sig_len k s h
    · cases h

theorem EnvM.zero {E : Env} (hE : EnvM E) : EnvM (zeroEnv E) := hE.restrict _

theorem restrictEnv_sigOk_true {E : Env} {A : Elem → Prop} {k s : Elem}
    (h : (restrictEnv E A).sigOk k s = true) : A k ∧ E.sigOk k s = true := by
  simp only [restrictEnv] at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

theorem restrictEnv_sigOk_of {E : Env} {A : Elem → Prop} {k s : Elem}
    (hA : A k) (hs : E.sigOk k s = true) : (restrictEnv E A).sigOk k s = true := by
  simp [restrictEnv, hA, hs]

theorem zeroEnv_sigOk {E : Env} (k s : Elem) : (zeroEnv E).sigOk k s = false := by
  simp [zeroEnv, restrictEnv]

theorem restrictEnv_sigOk_false {E : Env} {A : Elem → Prop} {k s : Elem} (hA : ¬ A k) :
    (restrictEnv E A).sigOk k s = false := by
  simp [restrictEnv, hA]

/-! ### Uniform operational `Sat` and `Dis` predicates -/

/-- `W` is a satisfying witness for fragment `φ` of base `b` under `E`. -/
def Sat (E : Env) (φ : Ms) (b : Base) (W : List Elem) : Prop :=
  match b with
  | .B => ∃ v, Frame E φ W [v] ∧ truthy v = true
  | .V => Frame E φ W []
  | .K => ∃ Wk sig v, W = Wk ++ [sig] ∧ Frame E φ Wk [v] ∧ sig ≠ [] ∧ E.sigOk v sig = true
  | .W => ∃ side v, FrameW E φ W side v ∧ truthy v = true

/-- `W` is a dissatisfying witness for fragment `φ` of base `b` under `E`. -/
def Dis (E : Env) (φ : Ms) (b : Base) (W : List Elem) : Prop :=
  match b with
  | .B => Frame E φ W [[]]
  | .V => False
  | .K => ∃ Wk v, W = Wk ++ [[]] ∧ Frame E φ Wk [v]
  | .W => ∃ side, FrameW E φ W side []

/-- Operational non-malleability soundness of a non-malleable type `(d, s)`. -/
structure MallSound (E : Env) (φ : Ms) (b : Base) (d : Dissat) (s : Bool) : Prop where
  signed : s = true → ¬ ∃ W, Sat (zeroEnv E) φ b W
  forced : d = .none → ¬ ∃ W, Dis (zeroEnv E) φ b W
  unique : d = .unique →
    ∃ W, Dis (zeroEnv E) φ b W ∧ ∀ W', Dis (zeroEnv E) φ b W' → W' = W
  nonMall : ∀ A : Elem → Prop, (∃ W, Sat (restrictEnv E A) φ b W) →
    ∃ (B : Elem → Prop) (W : List Elem),
      (∀ k, B k → A k ∧ k ∈ keysOf φ) ∧
      Sat (restrictEnv E B) φ b W ∧
      (∀ W', Sat (restrictEnv E B) φ b W' → W' = W)

/-! ### Key-set congruence: `exec` only depends on `A` at `keysOf φ` -/

private theorem msMatch_congr {E : Env} {A B : Elem → Prop} {ks sigs : List Elem}
    (hAB : ∀ k ∈ ks, A k ↔ B k) :
    msMatch (restrictEnv E A) sigs ks = msMatch (restrictEnv E B) sigs ks := by
  induction ks generalizing sigs with
  | nil => cases sigs <;> rfl
  | cons k ks ih =>
    cases sigs with
    | nil => rfl
    | cons s ss =>
      simp only [msMatch]
      have hk : (restrictEnv E A).sigOk k s = (restrictEnv E B).sigOk k s := by
        simp only [restrictEnv]
        have h1 := hAB k (by simp)
        by_cases hA : A k
        · simp [hA, h1.mp hA]
        · simp [hA, mt h1.mpr hA]
      rw [hk]
      split
      · exact ih (fun k' hk' => hAB k' (List.mem_cons_of_mem _ hk'))
      · exact ih (fun k' hk' => hAB k' (List.mem_cons_of_mem _ hk'))

private theorem restrictEnv_sigOk_congr {E : Env} {A B : Elem → Prop} {k s : Elem}
    (h : A k ↔ B k) : (restrictEnv E A).sigOk k s = (restrictEnv E B).sigOk k s := by
  simp only [restrictEnv]
  by_cases hA : A k
  · simp [hA, h.mp hA]
  · simp [hA, mt h.mpr hA]

private theorem checkSigAdds_congr {E : Env} {A B : Elem → Prop} {ks : List Elem} {S : Stack}
    (hAB : ∀ k ∈ ks, A k ↔ B k) :
    checkSigAdds (restrictEnv E A) ks S = checkSigAdds (restrictEnv E B) ks S := by
  induction ks generalizing S with
  | nil => rfl
  | cons k ks ih =>
    simp only [checkSigAdds]
    have hk : opCheckSigAdd (restrictEnv E A) (k :: S) =
        opCheckSigAdd (restrictEnv E B) (k :: S) := by
      cases S with
      | nil => rfl
      | cons n S1 =>
        cases S1 with
        | nil => rfl
        | cons sig S2 =>
          simp only [opCheckSigAdd, restrictEnv_sigOk_congr (hAB k (by simp))]; rfl
    rw [hk]
    cases opCheckSigAdd (restrictEnv E B) (k :: S) with
    | none => rfl
    | some S' => exact ih (fun k' hk' => hAB k' (List.mem_cons_of_mem _ hk'))

theorem lift1_c {fc : Correctness → Option Correctness} {fm : Malleability → Malleability}
    {tx t : Ty} (h : Ty.lift1 fc fm tx = some t) : fc tx.corr = some t.corr := by
  unfold Ty.lift1 at h
  cases hc : fc tx.corr with
  | none => simp [hc] at h
  | some c' => simp [hc] at h; subst h; rfl

theorem lift2_c {fc : Correctness → Correctness → Option Correctness}
    {fm : Malleability → Malleability → Malleability} {tx ty t : Ty}
    (h : Ty.lift2 fc fm tx ty = some t) : fc tx.corr ty.corr = some t.corr := by
  unfold Ty.lift2 at h
  cases hc : fc tx.corr ty.corr with
  | none => simp [hc] at h
  | some c' => simp [hc] at h; subst h; rfl

private theorem branch_congr {E : Env} {A B : Elem → Prop} {s : Stack}
    {t1 t2 f1 f2 : Stack → Option Stack}
    (ht : ∀ s', t1 s' = t2 s') (hf : ∀ s', f1 s' = f2 s') :
    branch (restrictEnv E A) s t1 f1 = branch (restrictEnv E B) s t2 f2 := by
  cases s with
  | nil => rfl
  | cons c s' =>
    simp only [branch, restrictEnv]
    by_cases hm : E.minimalIf = true ∧ ¬(c = [] ∨ c = [1])
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      by_cases hc : truthy c = true
      · simp [hc, ht s']
      · simp [hc, hf s']

mutual
private theorem exec_restrict_congr_aux {E : Env} (hE : EnvM E) :
    ∀ (φ : Ms) (t : Ty), typeOf φ = some t →
      (∀ (A : Elem → Prop) W v, t.corr.base = .K →
        Frame (restrictEnv E A) φ W [v] → v ∈ keysOf φ) ∧
      (∀ (A B : Elem → Prop), (∀ k ∈ keysOf φ, A k ↔ B k) →
        ∀ S, exec (restrictEnv E A) φ S = exec (restrictEnv E B) φ S)
  | .tru, t, ht => by
    simp [typeOf] at ht; subst ht
    exact ⟨fun _ _ _ hb => by simp [Ty.TRUE, Correctness.TRUE] at hb, fun _ _ _ _ => rfl⟩
  | .fls, t, ht => by
    simp [typeOf] at ht; subst ht
    exact ⟨fun _ _ _ hb => by simp [Ty.FALSE, Correctness.FALSE] at hb, fun _ _ _ _ => rfl⟩
  | .pkK k, t, ht => by
    simp [typeOf] at ht; subst ht
    refine ⟨fun A W v _ hfr => ?_, fun _ _ _ _ => rfl⟩
    have h0 := hfr []
    simp only [exec, List.append_nil, Option.some.injEq] at h0
    have := congrArg List.head? h0
    simp at this; subst this; simp [keysOf]
  | .pkH k, t, ht => by
    simp [typeOf] at ht; subst ht
    refine ⟨fun A W v _ hfr => ?_, fun _ _ _ S => ?_⟩
    · have h0 := hfr []
      rw [List.append_nil] at h0
      cases W with
      | nil => simp [exec, opDup] at h0
      | cons a r =>
        rw [exec_pkH] at h0
        split at h0
        · rename_i hh
          have ha : a = k := (hE.hash160_inj k a hh).symm
          simp only [Option.some.injEq] at h0
          obtain ⟨rfl, _⟩ := h0; simp [keysOf, ha]
        · cases h0
    · cases S with
      | nil => rfl
      | cons a r => simp [exec_pkH, restrictEnv]
  | .after n, t, ht => by
    simp only [typeOf] at ht; split at ht
    · simp at ht; subst ht
      exact ⟨fun _ _ _ hb => by simp [Ty.time, Correctness.time] at hb,
        fun _ _ _ _ => by simp [exec, opCLTV, restrictEnv]⟩
    · cases ht
  | .older n, t, ht => by
    simp only [typeOf] at ht; split at ht
    · simp at ht; subst ht
      exact ⟨fun _ _ _ hb => by simp [Ty.time, Correctness.time] at hb,
        fun _ _ _ _ => by simp [exec, opCSV, restrictEnv]⟩
    · cases ht
  | .hash kind h, t, ht => by
    simp [typeOf] at ht; subst ht
    exact ⟨fun _ _ _ hb => by simp [Ty.hash, Correctness.hash] at hb,
      fun _ _ _ S => by cases S with | nil => rfl | cons e r => simp [exec_hash, restrictEnv]⟩
  | .multi k keys, t, ht => by
    simp only [typeOf] at ht; split at ht
    · simp at ht; subst ht
      refine ⟨fun _ _ _ hb => by simp [Ty.multi, Correctness.multi] at hb,
        fun A B hAB S => ?_⟩
      simp only [exec, opCheckMultisig, multisigCore]
      have hm := msMatch_congr (E := E) (A := A) (B := B) (ks := keys.reverse)
        (sigs := (S.take (k + 1)).take k) (fun k' hk' => hAB k' (by simpa [keysOf] using hk'))
      rw [hm]; rfl
    · cases ht
  | .multiA k keys, t, ht => by
    simp only [typeOf] at ht; split at ht
    · simp at ht; subst ht
      refine ⟨fun _ _ _ hb => by simp [Ty.multiA, Correctness.multiA] at hb,
        fun A B hAB S => ?_⟩
      cases keys with
      | nil => rfl
      | cons k1 ks =>
        simp only [exec]
        have h1 : opCheckSig (restrictEnv E A) (k1 :: S) =
            opCheckSig (restrictEnv E B) (k1 :: S) := by
          cases S with
          | nil => rfl
          | cons s S' =>
            simp only [opCheckSig, restrictEnv_sigOk_congr (hAB k1 (by simp [keysOf]))]; rfl
        rw [h1]
        cases opCheckSig (restrictEnv E B) (k1 :: S) with
        | none => rfl
        | some S1 =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [checkSigAdds_congr (E := E) (A := A) (B := B) (ks := ks)
            (fun k' hk' => hAB k' (by simp [keysOf, hk']))]
    · cases ht
  | .alt x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have ⟨_, hcongr⟩ := exec_restrict_congr_aux hE x tx htx
    have hbw : t.corr.base = .W := by
      have := lift1_c hc; unfold Correctness.castAlt at this
      cases h : tx.corr.base <;> simp [h] at this; rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbw] at hb; cases hb), fun A B hAB S => ?_⟩
    cases S with
    | nil => rfl
    | cons a s => simp [exec, hcongr A B hAB s]
  | .swap x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have ⟨_, hcongr⟩ := exec_restrict_congr_aux hE x tx htx
    have hbw : t.corr.base = .W := by
      have := lift1_c hc; unfold Correctness.castSwap at this
      cases h : tx.corr.base <;> simp [h] at this
      cases hi : tx.corr.input <;> simp [hi] at this <;> rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbw] at hb; cases hb), fun A B hAB S => ?_⟩
    simp only [exec]; cases opSwap S with
    | none => rfl
    | some S' => exact hcongr A B hAB S'
  | .check x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have ⟨hkmem, hcongr⟩ := exec_restrict_congr_aux hE x tx htx
    have hbk : tx.corr.base = .K := by
      have := lift1_c hc; unfold Correctness.castCheck at this
      cases h : tx.corr.base <;> simp [h] at this; rfl
    have hbb : t.corr.base = .B := by
      have := lift1_c hc; unfold Correctness.castCheck at this
      rw [hbk] at this; simp at this; rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbb] at hb; cases hb), fun A B hAB S => ?_⟩
    simp only [exec]
    rw [hcongr A B hAB S]
    cases hx : exec (restrictEnv E B) x S with
    | none => rfl
    | some R =>
      have sk := (correctness_sound (hE.restrict B).toEnvC x tx htx).toK hbk
      obtain ⟨W, v, rest, hS, hok⟩ := sk.run S R hx
      have hR : R = v :: rest := hok.frame.out (by rw [← hS]; exact hx)
      subst hR
      have hv : v ∈ keysOf x := hkmem B W v hbk hok.frame
      cases rest with
      | nil => rfl
      | cons sig rest' =>
        simp only [Option.bind_eq_bind, Option.bind_some, opCheckSig,
          restrictEnv_sigOk_congr (hAB v hv)]; rfl
  | .dupIf x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have ⟨_, hcongr⟩ := exec_restrict_congr_aux hE x tx htx
    have hbb : t.corr.base = .B := by
      have := lift1_c hc; unfold Correctness.castDupIf at this
      cases h : tx.corr.base <;> simp [h] at this
      cases hi : tx.corr.input <;> simp [hi] at this; rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbb] at hb; cases hb), fun A B hAB S => ?_⟩
    cases S with
    | nil => rfl
    | cons a s =>
      simp only [exec, opDup, Option.bind_eq_bind, Option.bind_some]
      exact branch_congr (hcongr A B hAB) (fun _ => rfl)
  | .verify x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have ⟨_, hcongr⟩ := exec_restrict_congr_aux hE x tx htx
    have hbv : t.corr.base = .V := by
      have := lift1_c hc; unfold Correctness.castVerify at this
      cases h : tx.corr.base <;> simp [h] at this; rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbv] at hb; cases hb), fun A B hAB S => ?_⟩
    simp [exec, hcongr A B hAB S]
  | .nonZero x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have ⟨_, hcongr⟩ := exec_restrict_congr_aux hE x tx htx
    have hbb : t.corr.base = .B := by
      have := lift1_c hc; unfold Correctness.castNonZero at this
      split at this; · cases this
      · cases h : tx.corr.base <;> simp [h] at this; rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbb] at hb; cases hb), fun A B hAB S => ?_⟩
    simp only [exec]
    cases opSize S >>= op0NotEqual with
    | none => rfl
    | some R =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact branch_congr (hcongr A B hAB) (fun _ => rfl)
  | .zeroNotEqual x, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, hc⟩ := ht
    have ⟨_, hcongr⟩ := exec_restrict_congr_aux hE x tx htx
    have hbb : t.corr.base = .B := by
      have := lift1_c hc; unfold Correctness.castZeroNotEqual at this
      cases h : tx.corr.base <;> simp [h] at this; rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbb] at hb; cases hb), fun A B hAB S => ?_⟩
    simp [exec, hcongr A B hAB S]
  | .andV x y, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, ty, hty, hc⟩ := ht
    have ⟨_, hcx⟩ := exec_restrict_congr_aux hE x tx htx
    have ⟨hky, hcy⟩ := exec_restrict_congr_aux hE y ty hty
    have hcc := lift2_c hc
    refine ⟨fun A W v hbk hfr => ?_, fun A B hAB S => ?_⟩
    · have hby : ty.corr.base = .K := by
        unfold Correctness.andV at hcc
        cases hx : tx.corr.base <;> cases hy : ty.corr.base <;> simp [hx, hy] at hcc
        · rw [← hcc] at hbk; simp at hbk
        · rfl
        · rw [← hcc] at hbk; simp at hbk
      have h0 := hfr []
      simp only [exec, List.append_nil, Option.bind_eq_bind, Option.bind_eq_some_iff] at h0
      obtain ⟨R, _, h2⟩ := h0
      have sy := (correctness_sound (hE.restrict A).toEnvC y ty hty).toK hby
      obtain ⟨Wy, vy, rest, hR, hoy⟩ := sy.run R [v] h2
      have hout := hoy.frame.out (by rw [← hR]; exact h2)
      have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
      subst hr; simp at hout; subst hout
      exact List.mem_append_right _ (hky A Wy v hby hoy.frame)
    · simp only [exec]
      rw [hcx A B (fun k hk => hAB k (by simp [keysOf, hk])) S]
      cases exec (restrictEnv E B) x S with
      | none => rfl
      | some R => exact hcy A B (fun k hk => hAB k (by simp [keysOf, hk])) R
  | .andB x y, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, ty, hty, hc⟩ := ht
    have ⟨_, hcx⟩ := exec_restrict_congr_aux hE x tx htx
    have ⟨_, hcy⟩ := exec_restrict_congr_aux hE y ty hty
    have hbb : t.corr.base = .B := by
      have := lift2_c hc; unfold Correctness.andB at this
      cases hx : tx.corr.base <;> cases hy : ty.corr.base <;> simp [hx, hy] at this; rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbb] at hb; cases hb), fun A B hAB S => ?_⟩
    simp only [exec]
    rw [hcx A B (fun k hk => hAB k (by simp [keysOf, hk])) S]
    cases exec (restrictEnv E B) x S with
    | none => rfl
    | some R => simp [hcy A B (fun k hk => hAB k (by simp [keysOf, hk])) R]
  | .orB x z, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, tz, htz, hc⟩ := ht
    have ⟨_, hcx⟩ := exec_restrict_congr_aux hE x tx htx
    have ⟨_, hcz⟩ := exec_restrict_congr_aux hE z tz htz
    have hbb : t.corr.base = .B := by
      have := lift2_c hc; unfold Correctness.orB at this
      split at this; · cases this
      split at this; · cases this
      cases hx : tx.corr.base <;> cases hz : tz.corr.base <;> simp [hx, hz] at this; rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbb] at hb; cases hb), fun A B hAB S => ?_⟩
    simp only [exec]
    rw [hcx A B (fun k hk => hAB k (by simp [keysOf, hk])) S]
    cases exec (restrictEnv E B) x S with
    | none => rfl
    | some R => simp [hcz A B (fun k hk => hAB k (by simp [keysOf, hk])) R]
  | .orD x z, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, tz, htz, hc⟩ := ht
    have ⟨_, hcx⟩ := exec_restrict_congr_aux hE x tx htx
    have ⟨_, hcz⟩ := exec_restrict_congr_aux hE z tz htz
    have hbb : t.corr.base = .B := by
      have := lift2_c hc; unfold Correctness.orD at this
      split at this; · cases this
      split at this; · cases this
      cases hx : tx.corr.base <;> cases hz : tz.corr.base <;> simp [hx, hz] at this; rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbb] at hb; cases hb), fun A B hAB S => ?_⟩
    simp only [exec]
    rw [hcx A B (fun k hk => hAB k (by simp [keysOf, hk])) S]
    cases exec (restrictEnv E B) x S >>= opIfDup with
    | none => rfl
    | some R =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact branch_congr (fun _ => rfl) (hcz A B (fun k hk => hAB k (by simp [keysOf, hk])))
  | .orC x z, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, tz, htz, hc⟩ := ht
    have ⟨_, hcx⟩ := exec_restrict_congr_aux hE x tx htx
    have ⟨_, hcz⟩ := exec_restrict_congr_aux hE z tz htz
    have hbv : t.corr.base = .V := by
      have := lift2_c hc; unfold Correctness.orC at this
      split at this; · cases this
      split at this; · cases this
      cases hx : tx.corr.base <;> cases hz : tz.corr.base <;> simp [hx, hz] at this; rw [← this]
    refine ⟨fun _ _ _ hb => (by rw [hbv] at hb; cases hb), fun A B hAB S => ?_⟩
    simp only [exec]
    rw [hcx A B (fun k hk => hAB k (by simp [keysOf, hk])) S]
    cases exec (restrictEnv E B) x S with
    | none => rfl
    | some R =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact branch_congr (fun _ => rfl) (hcz A B (fun k hk => hAB k (by simp [keysOf, hk])))
  | .orI x z, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, tz, htz, hc⟩ := ht
    have ⟨hkx, hcx⟩ := exec_restrict_congr_aux hE x tx htx
    have ⟨hkz, hcz⟩ := exec_restrict_congr_aux hE z tz htz
    have hcc := lift2_c hc
    refine ⟨fun A W v hbk hfr => ?_, fun A B hAB S => ?_⟩
    · have ⟨hbx, hbz⟩ : tx.corr.base = .K ∧ tz.corr.base = .K := by
        unfold Correctness.orI at hcc
        cases hx : tx.corr.base <;> cases hz : tz.corr.base <;> simp [hx, hz] at hcc
        all_goals (rw [← hcc] at hbk; simp at hbk)
        exact ⟨rfl, rfl⟩
      have h0 := hfr []
      rw [List.append_nil] at h0
      obtain ⟨a, s', _, _, hbr⟩ := branch_some h0
      cases ha : truthy a with
      | true =>
        simp only [ha, if_true] at hbr
        have sx := (correctness_sound (hE.restrict A).toEnvC x tx htx).toK hbx
        obtain ⟨Wx, vx, rest, hS, hox⟩ := sx.run s' [v] hbr
        have hout := hox.frame.out (by rw [← hS]; exact hbr)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp at hout; subst hout
        exact List.mem_append_left _ (hkx A Wx v hbx hox.frame)
      | false =>
        rw [ha] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        have sz := (correctness_sound (hE.restrict A).toEnvC z tz htz).toK hbz
        obtain ⟨Wz, vz, rest, hS, hoz⟩ := sz.run s' [v] hbr
        have hout := hoz.frame.out (by rw [← hS]; exact hbr)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp at hout; subst hout
        exact List.mem_append_right _ (hkz A Wz v hbz hoz.frame)
    · exact branch_congr (hcx A B (fun k hk => hAB k (by simp [keysOf, hk])))
        (hcz A B (fun k hk => hAB k (by simp [keysOf, hk])))
  | .andOr x y z, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨tx, htx, ty, hty, tz, htz, hc⟩ := ht
    have ⟨_, hcx⟩ := exec_restrict_congr_aux hE x tx htx
    have ⟨hky, hcy⟩ := exec_restrict_congr_aux hE y ty hty
    have ⟨hkz, hcz⟩ := exec_restrict_congr_aux hE z tz htz
    have hcc : Correctness.andOr tx.corr ty.corr tz.corr = some t.corr := by
      unfold Ty.andOr at hc
      cases h0 : Correctness.andOr tx.corr ty.corr tz.corr with
      | none => simp [h0] at hc
      | some c' => simp [h0] at hc; subst hc; rfl
    refine ⟨fun A W v hbk hfr => ?_, fun A B hAB S => ?_⟩
    · have ⟨hby, hbz⟩ : ty.corr.base = .K ∧ tz.corr.base = .K := by
        unfold Correctness.andOr at hcc
        split at hcc; · cases hcc
        split at hcc; · cases hcc
        cases hx : tx.corr.base <;> cases hy : ty.corr.base <;> cases hz : tz.corr.base <;>
          simp [hx, hy, hz] at hcc
        all_goals (rw [← hcc] at hbk; simp at hbk)
        exact ⟨rfl, rfl⟩
      have h0 := hfr []
      simp only [exec, List.append_nil, Option.bind_eq_bind, Option.bind_eq_some_iff] at h0
      obtain ⟨R, _, hbr0⟩ := h0
      obtain ⟨a, s', _, _, hbr⟩ := branch_some hbr0
      cases ha : truthy a with
      | true =>
        simp only [ha, if_true] at hbr
        have sy := (correctness_sound (hE.restrict A).toEnvC y ty hty).toK hby
        obtain ⟨Wy, vy, rest, hS, hoy⟩ := sy.run s' [v] hbr
        have hout := hoy.frame.out (by rw [← hS]; exact hbr)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp at hout; subst hout
        simp [keysOf, hky A Wy v hby hoy.frame]
      | false =>
        rw [ha] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        have sz := (correctness_sound (hE.restrict A).toEnvC z tz htz).toK hbz
        obtain ⟨Wz, vz, rest, hS, hoz⟩ := sz.run s' [v] hbr
        have hout := hoz.frame.out (by rw [← hS]; exact hbr)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp at hout; subst hout
        simp [keysOf, hkz A Wz v hbz hoz.frame]
    · simp only [exec]
      rw [hcx A B (fun k hk => hAB k (by simp [keysOf, hk])) S]
      cases exec (restrictEnv E B) x S with
      | none => rfl
      | some R =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        exact branch_congr (hcy A B (fun k hk => hAB k (by simp [keysOf, hk])))
          (hcz A B (fun k hk => hAB k (by simp [keysOf, hk])))
  | .thresh k xs, t, ht => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨ts, hts, hth⟩ := ht
    split at hth
    · rename_i hk
      have hbb : t.corr.base = .B := by
        unfold Ty.threshold Correctness.threshold at hth
        dsimp only at hth
        split at hth
        · simp at hth
        · simp at hth; subst hth; rfl
      refine ⟨fun _ _ _ hb => (by rw [hbb] at hb; cases hb), fun A B hAB S => ?_⟩
      cases xs with
      | nil => simp [exec, execThresh]
      | cons x ys =>
        simp only [typeOfList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hts
        obtain ⟨tx, htx, ts', hts', rfl⟩ := hts
        have ⟨_, hcx⟩ := exec_restrict_congr_aux hE x tx htx
        have hcy := execAdds_congr hE ys ts' hts' (fun k' hk' => hAB k' (by simp [keysOf, keysOfList, hk']))
        simp only [exec, execThresh]
        rw [hcx A B (fun k' hk' => hAB k' (by simp [keysOf, keysOfList, hk'])) S]
        cases exec (restrictEnv E B) x S with
        | none => rfl
        | some R => simp [hcy R]
    · cases hth

private theorem execAdds_congr {E : Env} (hE : EnvM E) :
    ∀ (ys : List Ms) (ts : List Ty), typeOfList ys = some ts →
      ∀ {A B : Elem → Prop}, (∀ k ∈ keysOfList ys, A k ↔ B k) →
      ∀ S, execAdds (restrictEnv E A) ys S = execAdds (restrictEnv E B) ys S
  | [], _, _, _, _, _, _ => rfl
  | y :: ys, ts, hts, A, B, hAB, S => by
    simp only [typeOfList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hts
    obtain ⟨ty, hty, ts', hts', rfl⟩ := hts
    have ⟨_, hcy⟩ := exec_restrict_congr_aux hE y ty hty
    simp only [execAdds]
    rw [hcy A B (fun k hk => hAB k (by simp [keysOfList, hk])) S]
    cases exec (restrictEnv E B) y S >>= opAdd with
    | none => rfl
    | some R => exact execAdds_congr hE ys ts' hts' (fun k hk => hAB k (by simp [keysOfList, hk])) R
end

private theorem exec_restrict_congr {E : Env} (hE : EnvM E) {φ : Ms} {t : Ty} (ht : typeOf φ = some t)
    {A B : Elem → Prop} (hAB : ∀ k ∈ keysOf φ, A k ↔ B k) (S : Stack) :
    exec (restrictEnv E A) φ S = exec (restrictEnv E B) φ S :=
  (exec_restrict_congr_aux hE φ t ht).2 A B hAB S

theorem Sat_congr {E : Env} (hE : EnvM E) {φ : Ms} {t : Ty} (ht : typeOf φ = some t)
    {A B : Elem → Prop} (hAB : ∀ k ∈ keysOf φ, A k ↔ B k) {W : List Elem} :
    Sat (restrictEnv E A) φ t.corr.base W ↔ Sat (restrictEnv E B) φ t.corr.base W := by
  have hc := exec_restrict_congr hE ht hAB
  cases hb : t.corr.base with
  | B => simp only [Sat, Frame, hc]
  | V => simp only [Sat, Frame, hc]
  | W => simp only [Sat, FrameW, hc]
  | K =>
    simp only [Sat, Frame]
    constructor <;> rintro ⟨Wk, sig, v, rfl, hfr, hne, hsig⟩
    · have hv : v ∈ keysOf φ := (exec_restrict_congr_aux hE φ t ht).1 A Wk v hb hfr
      have hfr' : ∀ r, exec (restrictEnv E B) φ (Wk ++ r) = some ([v] ++ r) := fun r => by
        rw [← hc]; exact hfr r
      have ⟨hA, hEok⟩ := restrictEnv_sigOk_true hsig
      exact ⟨Wk, sig, v, rfl, hfr', hne, restrictEnv_sigOk_of ((hAB v hv).mp hA) hEok⟩
    · have hv : v ∈ keysOf φ := (exec_restrict_congr_aux hE φ t ht).1 B Wk v hb hfr
      have hfr' : ∀ r, exec (restrictEnv E A) φ (Wk ++ r) = some ([v] ++ r) := fun r => by
        rw [hc]; exact hfr r
      have ⟨hB, hEok⟩ := restrictEnv_sigOk_true hsig
      exact ⟨Wk, sig, v, rfl, hfr', hne, restrictEnv_sigOk_of ((hAB v hv).mpr hB) hEok⟩

theorem Dis_congr {E : Env} (hE : EnvM E) {φ : Ms} {t : Ty} (ht : typeOf φ = some t)
    {A B : Elem → Prop} (hAB : ∀ k ∈ keysOf φ, A k ↔ B k) {W : List Elem} :
    Dis (restrictEnv E A) φ t.corr.base W ↔ Dis (restrictEnv E B) φ t.corr.base W := by
  have hc := exec_restrict_congr hE ht hAB
  cases hb : t.corr.base <;> simp only [Dis, Frame, FrameW, hc]

theorem Sat_zero_of_disjoint {E : Env} (hE : EnvM E) {φ : Ms} {t : Ty} (ht : typeOf φ = some t)
    {A : Elem → Prop} (hdisj : ∀ k ∈ keysOf φ, ¬ A k) {W : List Elem} :
    Sat (restrictEnv E A) φ t.corr.base W ↔ Sat (zeroEnv E) φ t.corr.base W :=
  Sat_congr hE ht (fun k hk => ⟨fun hA => absurd hA (hdisj k hk), False.elim⟩)

theorem Dis_zero_of_disjoint {E : Env} (hE : EnvM E) {φ : Ms} {t : Ty} (ht : typeOf φ = some t)
    {A : Elem → Prop} (hdisj : ∀ k ∈ keysOf φ, ¬ A k) {W : List Elem} :
    Dis (restrictEnv E A) φ t.corr.base W ↔ Dis (zeroEnv E) φ t.corr.base W :=
  Dis_congr hE ht (fun k hk => ⟨fun hA => absurd hA (hdisj k hk), False.elim⟩)

end TypeSystem
