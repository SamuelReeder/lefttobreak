/-
  Concrete policy (`src/policy/concrete.rs`), its `timelock_info` detector,
  an independent satisfaction semantics, and theorems A (completeness),
  B (exactness for well-formed unsat-free policies) and C (flag soundness).
-/
import Timelock.Combine

namespace Timelock

open TimelockInfo

/-! ## Timelock leaves and the conflict predicate (spec side) -/

/-- A timelock leaf used by a satisfaction: `after(n)` (CLTV) or `older(n)` (CSV),
    carrying the consensus `u32`. -/
inductive Lock
  | abs (n : UInt32)
  | rel (n : UInt32)
  deriving DecidableEq, Repr

/-- `S` contains both a height and a time lock of the same family. -/
def Conflict (S : List Lock) : Prop :=
  ((∃ n, Lock.rel n ∈ S ∧ relIsHeight n = true) ∧ (∃ n, Lock.rel n ∈ S ∧ relIsTime n = true)) ∨
  ((∃ n, Lock.abs n ∈ S ∧ absIsHeight n = true) ∧ (∃ n, Lock.abs n ∈ S ∧ absIsTime n = true))

/-- Leaf classification by `Kind`. -/
def Lock.is : Lock → Kind → Bool
  | .abs n, .cltvH => absIsHeight n
  | .abs n, .cltvT => absIsTime n
  | .rel n, .csvH => relIsHeight n
  | .rel n, .csvT => relIsTime n
  | _, _ => false

/-- Kind-indexed form of `Conflict` used in the proofs. -/
abbrev KConflict (S : List Lock) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ κ : Kind, a.is κ = true ∧ b.is κ.opp = true

theorem conflict_iff (S : List Lock) : Conflict S ↔ KConflict S := by
  constructor
  · rintro (⟨⟨n, hn, h1⟩, ⟨m, hm, h2⟩⟩ | ⟨⟨n, hn, h1⟩, ⟨m, hm, h2⟩⟩)
    · exact ⟨_, hn, _, hm, .csvH, h1, h2⟩
    · exact ⟨_, hn, _, hm, .cltvH, h1, h2⟩
  · rintro ⟨a, ha, b, hb, κ, h1, h2⟩
    cases κ <;> cases a <;> cases b <;> simp only [Lock.is, Kind.opp] at h1 h2 <;>
      first
      | exact Or.inl ⟨⟨_, ha, h1⟩, ⟨_, hb, h2⟩⟩
      | exact Or.inl ⟨⟨_, hb, h2⟩, ⟨_, ha, h1⟩⟩
      | exact Or.inr ⟨⟨_, ha, h1⟩, ⟨_, hb, h2⟩⟩
      | exact Or.inr ⟨⟨_, hb, h2⟩, ⟨_, ha, h1⟩⟩
      | exact absurd h1 Bool.false_ne_true
      | exact absurd h2 Bool.false_ne_true

theorem kconflict_mono {S T : List Lock} (h : ∀ l ∈ S, l ∈ T) : KConflict S → KConflict T :=
  fun ⟨a, ha, b, hb, κ, h1, h2⟩ => ⟨a, h _ ha, b, h _ hb, κ, h1, h2⟩

/-! ## Concrete policy AST -/

/-- `enum Policy` (concrete.rs:48). Keys and hashes are uninterpreted; their payload is
    irrelevant to timelocks. Upstream `Or` carries `(NonZeroU32 weight, policy)`
    pairs: the weights only steer the compiler and never reach `timelock_info`,
    so they are dropped. `Thresh` carries a `Threshold` whose constructor enforces
    `1 ≤ k ≤ n`; here `k` is a bare `Nat` and the side condition is part of `WF`. -/
inductive Policy
  | unsat
  | trivial
  | key (pk : Nat)
  | hash (h : Nat)
  | after (n : UInt32)
  | older (n : UInt32)
  | and (ps : List Policy)
  | or (ps : List Policy)
  | thresh (k : Nat) (ps : List Policy)
  deriving Repr

/-- Info for `Policy::After` (concrete.rs ~840). -/
def afterInfo (n : UInt32) : TimelockInfo :=
  { csvWithHeight := false, csvWithTime := false,
    cltvWithHeight := absIsHeight n, cltvWithTime := absIsTime n,
    containsCombination := false }

/-- Info for `Policy::Older` (concrete.rs ~847). -/
def olderInfo (n : UInt32) : TimelockInfo :=
  { csvWithHeight := relIsHeight n, csvWithTime := relIsTime n,
    cltvWithHeight := false, cltvWithTime := false,
    containsCombination := false }

theorem afterInfo_get (n : UInt32) (κ : Kind) : κ.get (afterInfo n) = (Lock.abs n).is κ := by
  cases κ <;> rfl

theorem olderInfo_get (n : UInt32) (κ : Kind) : κ.get (olderInfo n) = (Lock.rel n).is κ := by
  cases κ <;> rfl

mutual
/-- `Policy::timelock_info` (concrete.rs ~834). Upstream walks `post_order_iter`
    with an explicit stack and `pop_n`, which drains the children's infos in
    left-to-right order; this is the same computation written structurally
    (and `combineThreshold_perm` shows the order is irrelevant anyway). -/
def policyInfo : Policy → TimelockInfo
  | .after n => afterInfo n
  | .older n => olderInfo n
  | .and ps => combineThreshold ps.length (infoList ps)
  | .or ps => combineThreshold 1 (infoList ps)
  | .thresh k ps => combineThreshold k (infoList ps)
  | _ => TimelockInfo.new
/-- `infos.pop_n(subs.len())`. -/
def infoList : List Policy → List TimelockInfo
  | [] => []
  | p :: ps => policyInfo p :: infoList ps
end

/-- `Policy::check_timelocks` returns `Err(HeightTimelockCombination)` iff this is `true`. -/
def rejects (p : Policy) : Bool := (policyInfo p).containsCombination

theorem infoList_eq (ps : List Policy) : infoList ps = ps.map policyInfo := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [infoList, ih]

/-! ## Satisfaction semantics (independent of the detector) -/

mutual
/-- `Sat p S`: some satisfaction of `p` uses exactly the timelock leaves `S`. -/
inductive Sat : Policy → List Lock → Prop
  | trivial : Sat .trivial []
  | key (pk : Nat) : Sat (.key pk) []
  | hash (h : Nat) : Sat (.hash h) []
  | after (n : UInt32) : Sat (.after n) [.abs n]
  | older (n : UInt32) : Sat (.older n) [.rel n]
  | and {ps S} : SatAll ps S → Sat (.and ps) S
  | or {ps S} : SatOne ps S → Sat (.or ps) S
  | thresh {k ps S} : SatK k ps S → Sat (.thresh k ps) S
/-- Satisfy every child, concatenating their leaves. -/
inductive SatAll : List Policy → List Lock → Prop
  | nil : SatAll [] []
  | cons {p ps S T} : Sat p S → SatAll ps T → SatAll (p :: ps) (S ++ T)
/-- Satisfy one child. -/
inductive SatOne : List Policy → List Lock → Prop
  | here {p ps S} : Sat p S → SatOne (p :: ps) S
  | there {p ps S} : SatOne ps S → SatOne (p :: ps) S
/-- Satisfy exactly `k` of the children (a sub-list of length `k`). -/
inductive SatK : Nat → List Policy → List Lock → Prop
  | nil : SatK 0 [] []
  | skip {k p ps S} : SatK k ps S → SatK k (p :: ps) S
  | take {k p ps S T} : Sat p S → SatK k ps T → SatK (k + 1) (p :: ps) (S ++ T)
end

/-! ### Structural facts about the list relations -/

theorem SatK.zero_nil : ∀ {ps S}, SatK 0 ps S → S = []
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    cases h with
    | skip h => exact SatK.zero_nil h

theorem SatK.zero_any : ∀ (ps : List Policy), SatK 0 ps []
  | [] => .nil
  | _ :: ps => .skip (SatK.zero_any ps)

theorem SatK.le_length : ∀ {k ps S}, SatK k ps S → k ≤ ps.length
  | _, [], _, h => by cases h; exact Nat.le_refl _
  | _, _ :: _, _, h => by
    cases h with
    | skip h => have := SatK.le_length h; simp; omega
    | take _ h => have := SatK.le_length h; simp; omega

theorem SatAll.toK : ∀ {ps S}, SatAll ps S → SatK ps.length ps S
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    cases h with
    | cons h1 h2 => exact .take h1 (SatAll.toK h2)

theorem SatK.toAll : ∀ {ps S}, SatK ps.length ps S → SatAll ps S
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    cases h with
    | skip h => have := SatK.le_length h; simp at this; omega
    | take h1 h2 => exact .cons h1 (SatK.toAll h2)

theorem SatOne.toK : ∀ {ps S}, SatOne ps S → SatK 1 ps S
  | [], _, h => by cases h
  | _ :: ps, _, h => by
    cases h with
    | here h => have := SatK.take h (SatK.zero_any ps); rwa [List.append_nil] at this
    | there h => exact .skip (SatOne.toK h)

theorem SatK.toOne : ∀ {ps S}, SatK 1 ps S → SatOne ps S
  | [], _, h => by cases h
  | _ :: _, _, h => by
    cases h with
    | skip h => exact .there (SatK.toOne h)
    | take h1 h2 => rw [SatK.zero_nil h2, List.append_nil]; exact .here h1

/-! ## Theorem A: completeness of the detector -/

/-- Every leaf kind in `S` is reflected in the flags of `i`. -/
abbrev Covers (S : List Lock) (i : TimelockInfo) : Prop :=
  ∀ l ∈ S, ∀ κ : Kind, l.is κ = true → κ.get i = true

private theorem any_infoList {ps : List Policy} {f : TimelockInfo → Bool} :
    (infoList ps).any f = true ↔ ∃ q ∈ ps, f (policyInfo q) = true := by
  rw [infoList_eq]; simp

/-- List-level soundness for `SatK`, given soundness of every child. -/
theorem satK_sound :
    ∀ {ps : List Policy},
      (∀ q ∈ ps, ∀ S, Sat q S →
        Covers S (policyInfo q) ∧ (KConflict S → (policyInfo q).containsCombination = true)) →
      ∀ {k S}, SatK k ps S →
        (∀ l ∈ S, ∀ κ : Kind, l.is κ = true → (infoList ps).any κ.get = true) ∧
        (KConflict S → (infoList ps).any (·.containsCombination) = true ∨
          (k > 1 ∧ pc (infoList ps) = true))
  | [], _, _, _, h => by
    cases h
    exact ⟨fun _ h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | p :: ps, hIH, k, S, h => by
    have hIH' : ∀ q ∈ ps, _ := fun q hq => hIH q (List.mem_cons_of_mem _ hq)
    cases h with
    | skip h =>
      obtain ⟨hc, hk⟩ := satK_sound hIH' h
      refine ⟨fun l hl κ hκ => ?_, fun hcf => ?_⟩
      · simp only [infoList, List.any_cons, hc l hl κ hκ, Bool.or_true]
      · rcases hk hcf with h1 | ⟨h2, h3⟩
        · left; simp only [infoList, List.any_cons, h1, Bool.or_true]
        · right; exact ⟨h2, by simp only [infoList, pc, h3, Bool.or_true]⟩
    | @take k' _ _ S1 T h1 h2 =>
      obtain ⟨hc1, hk1⟩ := hIH p (List.mem_cons_self) S1 h1
      obtain ⟨hc2, hk2⟩ := satK_sound hIH' h2
      refine ⟨fun l hl κ hκ => ?_, fun hcf => ?_⟩
      · rcases List.mem_append.mp hl with hl | hl
        · simp only [infoList, List.any_cons, hc1 l hl κ hκ, Bool.true_or]
        · simp only [infoList, List.any_cons, hc2 l hl κ hκ, Bool.or_true]
      · obtain ⟨a, ha, b, hb, κ, hκa, hκb⟩ := hcf
        -- a non-empty `T` forces `k' ≥ 1`
        have kpos : ∀ x, x ∈ T → k' + 1 > 1 := by
          intro x hx
          cases k' with
          | zero => rw [SatK.zero_nil h2] at hx; exact (nomatch hx)
          | succ _ => omega
        rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
        · left; simp only [infoList, List.any_cons, hk1 ⟨a, ha, b, hb, κ, hκa, hκb⟩, Bool.true_or]
        · right
          refine ⟨kpos b hb, ?_⟩
          obtain ⟨q, hq, hq'⟩ := any_infoList.mp (hc2 b hb κ.opp hκb)
          have hx : cross (policyInfo p) (policyInfo q) = true :=
            (cross_iff _ _).mpr ⟨κ, hc1 a ha κ hκa, hq'⟩
          have : (infoList ps).any (cross (policyInfo p)) = true :=
            any_infoList.mpr ⟨q, hq, hx⟩
          simp only [infoList, pc, this, Bool.true_or]
        · right
          refine ⟨kpos a ha, ?_⟩
          obtain ⟨q, hq, hq'⟩ := any_infoList.mp (hc2 a ha κ hκa)
          have hx : cross (policyInfo p) (policyInfo q) = true :=
            (cross_iff _ _).mpr ⟨κ.opp, hc1 b hb κ.opp hκb, by rw [Kind.opp_opp]; exact hq'⟩
          have : (infoList ps).any (cross (policyInfo p)) = true :=
            any_infoList.mpr ⟨q, hq, hx⟩
          simp only [infoList, pc, this, Bool.true_or]
        · rcases hk2 ⟨a, ha, b, hb, κ, hκa, hκb⟩ with h | ⟨_, h⟩
          · left; simp only [infoList, List.any_cons, h, Bool.or_true]
          · right; exact ⟨by omega, by simp only [infoList, pc, h, Bool.or_true]⟩

private theorem combine_sound {ps : List Policy} {k S}
    (h : (∀ l ∈ S, ∀ κ : Kind, l.is κ = true → (infoList ps).any κ.get = true) ∧
      (KConflict S → (infoList ps).any (·.containsCombination) = true ∨
        (k > 1 ∧ pc (infoList ps) = true))) :
    Covers S (combineThreshold k (infoList ps)) ∧
      (KConflict S → (combineThreshold k (infoList ps)).containsCombination = true) := by
  refine ⟨fun l hl κ hκ => ?_, fun hcf => ?_⟩
  · rw [combineThreshold_get]; exact h.1 l hl κ hκ
  · rw [combineThreshold_cc]
    rcases h.2 hcf with h1 | ⟨h2, h3⟩
    · simp [h1]
    · simp [h2, h3]

/-- Soundness of every satisfaction w.r.t. the detector: leaf kinds are flagged
    and conflicting satisfactions set `contains_combination`. -/
theorem sat_sound : ∀ (p : Policy) (S : List Lock), Sat p S →
    Covers S (policyInfo p) ∧ (KConflict S → (policyInfo p).containsCombination = true)
  | .unsat, _, h => (nomatch h)
  | .trivial, _, h | .key _, _, h | .hash _, _, h => by
    cases h <;> exact ⟨fun _ h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | .after n, _, h => by
    cases h
    refine ⟨fun l hl κ hκ => ?_, fun ⟨a, ha, b, hb, κ, h1, h2⟩ => ?_⟩
    · simp only [List.mem_singleton] at hl; subst hl
      simp only [policyInfo, afterInfo_get, hκ]
    · simp only [List.mem_singleton] at ha hb; subst ha hb
      cases κ <;> simp only [Lock.is, Kind.opp, Bool.false_eq_true] at h1 h2
      · exact (abs_exclusive n ⟨h1, h2⟩).elim
      · exact (abs_exclusive n ⟨h2, h1⟩).elim
  | .older n, _, h => by
    cases h
    refine ⟨fun l hl κ hκ => ?_, fun ⟨a, ha, b, hb, κ, h1, h2⟩ => ?_⟩
    · simp only [List.mem_singleton] at hl; subst hl
      simp only [policyInfo, olderInfo_get, hκ]
    · simp only [List.mem_singleton] at ha hb; subst ha hb
      cases κ <;> simp only [Lock.is, Kind.opp, Bool.false_eq_true] at h1 h2
      · exact (rel_exclusive n ⟨h1, h2⟩).elim
      · exact (rel_exclusive n ⟨h2, h1⟩).elim
  | .and ps, S, h => by
    cases h with
    | and h =>
      exact combine_sound (satK_sound (fun q _ S' h' => sat_sound q S' h') h.toK)
  | .or ps, S, h => by
    cases h with
    | or h =>
      exact combine_sound (satK_sound (fun q _ S' h' => sat_sound q S' h') h.toK)
  | .thresh k ps, S, h => by
    cases h with
    | thresh h =>
      exact combine_sound (satK_sound (fun q _ S' h' => sat_sound q S' h') h)
termination_by p => p
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- **Theorem A (completeness).** If some satisfaction of `p` mixes a height
    and a time lock of the same family, `check_timelocks` rejects `p`. -/
theorem completeness (p : Policy) (S : List Lock) (h : Sat p S) (hc : Conflict S) :
    rejects p = true :=
  (sat_sound p S h).2 ((conflict_iff S).mp hc)

/-! ## Theorem C (part 1): flags are syntactic occurrence -/

mutual
/-- All timelock leaves occurring syntactically in `p`. -/
def leaves : Policy → List Lock
  | .after n => [.abs n]
  | .older n => [.rel n]
  | .and ps | .or ps | .thresh _ ps => leavesList ps
  | _ => []
def leavesList : List Policy → List Lock
  | [] => []
  | p :: ps => leaves p ++ leavesList ps
end

mutual
theorem flags_eq_leaves : ∀ (p : Policy) (κ : Kind),
    κ.get (policyInfo p) = (leaves p).any (·.is κ)
  | .unsat, κ | .trivial, κ | .key _, κ | .hash _, κ => by cases κ <;> rfl
  | .after n, κ => by simp [policyInfo, leaves, afterInfo_get]
  | .older n, κ => by simp [policyInfo, leaves, olderInfo_get]
  | .and ps, κ | .or ps, κ | .thresh _ ps, κ => by
    simp only [policyInfo, leaves, combineThreshold_get, flagsList_eq_leaves ps κ]
theorem flagsList_eq_leaves : ∀ (ps : List Policy) (κ : Kind),
    (infoList ps).any κ.get = (leavesList ps).any (·.is κ)
  | [], _ => rfl
  | p :: ps, κ => by
    simp only [infoList, leavesList, List.any_cons, List.any_append, flags_eq_leaves p κ,
      flagsList_eq_leaves ps κ]
end

/-! ## Theorem B: exactness for well-formed, unsat-free policies -/

mutual
/-- Well-formed and free of `UNSATISFIABLE`: no `unsat` leaf, `or` has at least
    one child, `thresh k` has `1 ≤ k ≤ n` (enforced upstream by `Threshold::new`;
    the upstream parser additionally requires `and`/`or` to have ≥ 2 children). -/
def WF : Policy → Prop
  | .unsat => False
  | .and ps => WFList ps
  | .or ps => ps ≠ [] ∧ WFList ps
  | .thresh k ps => 1 ≤ k ∧ k ≤ ps.length ∧ WFList ps
  | _ => True
def WFList : List Policy → Prop
  | [] => True
  | p :: ps => WF p ∧ WFList ps
end

theorem wfList_iff : ∀ (ps : List Policy), WFList ps ↔ ∀ q ∈ ps, WF q
  | [] => by simp [WFList]
  | p :: ps => by simp [WFList, wfList_iff ps]

/-- What the converse direction establishes for one child. -/
abbrev Complete (p : Policy) : Prop :=
  (∃ S, Sat p S) ∧
  (∀ κ : Kind, κ.get (policyInfo p) = true → ∃ S, Sat p S ∧ ∃ l ∈ S, l.is κ = true) ∧
  ((policyInfo p).containsCombination = true → ∃ S, Sat p S ∧ KConflict S)

private theorem satK_exists : ∀ {ps : List Policy}, (∀ q ∈ ps, ∃ S, Sat q S) →
    ∀ {k}, k ≤ ps.length → ∃ S, SatK k ps S
  | [], _, k, hk => by
    simp at hk; subst hk; exact ⟨_, .nil⟩
  | p :: ps, hs, k, hk => by
    have hs' : ∀ q ∈ ps, ∃ S, Sat q S := fun q hq => hs q (List.mem_cons_of_mem _ hq)
    cases k with
    | zero => obtain ⟨S, h⟩ := satK_exists hs' (Nat.zero_le _); exact ⟨S, .skip h⟩
    | succ k =>
      obtain ⟨S1, h1⟩ := hs p List.mem_cons_self
      obtain ⟨S2, h2⟩ := satK_exists hs' (k := k) (by simp at hk; omega)
      exact ⟨_, .take h1 h2⟩

/-- A chosen child with a chosen satisfaction can be embedded in a `k`-of-`n`
    satisfaction whenever `1 ≤ k ≤ n`. -/
private theorem satK_embed : ∀ {ps : List Policy}, (∀ q ∈ ps, ∃ S, Sat q S) →
    ∀ {q Sq}, q ∈ ps → Sat q Sq → ∀ {k}, 1 ≤ k → k ≤ ps.length →
      ∃ S, SatK k ps S ∧ ∀ l ∈ Sq, l ∈ S
  | [], _, _, _, hq, _, _, _, _ => (nomatch hq)
  | p :: ps, hs, q, Sq, hq, hSq, k, hk1, hk2 => by
    have hs' : ∀ q ∈ ps, ∃ S, Sat q S := fun q hq => hs q (List.mem_cons_of_mem _ hq)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp at hk2
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨T, hT⟩ := satK_exists hs' (k := k') (by omega)
      exact ⟨_, .take hSq hT, fun l hl => List.mem_append_left _ hl⟩
    · by_cases hlt : k' + 1 ≤ ps.length
      · obtain ⟨S, hS, hsub⟩ := satK_embed hs' hq hSq (k := k' + 1) (by omega) hlt
        exact ⟨S, .skip hS, hsub⟩
      · have hpos : 0 < ps.length := List.length_pos_of_mem hq
        obtain ⟨S1, h1⟩ := hs p List.mem_cons_self
        obtain ⟨S, hS, hsub⟩ := satK_embed hs' hq hSq (k := k') (by omega) (by omega)
        exact ⟨_, .take h1 hS, fun l hl => List.mem_append_right _ (hsub l hl)⟩

private theorem pc_length : ∀ {ts : List TimelockInfo}, pc ts = true → 2 ≤ ts.length
  | [], h => (nomatch h)
  | [_], h => by simp [pc] at h
  | _ :: _ :: _, _ => by simp

private theorem satK_pc : ∀ {ps : List Policy}, (∀ q ∈ ps, Complete q) →
    ∀ {k}, 2 ≤ k → k ≤ ps.length → pc (infoList ps) = true →
      ∃ S, SatK k ps S ∧ KConflict S
  | [], _, _, _, _, h => (nomatch h)
  | p :: ps, hc, k, hk1, hk2, h => by
    have hc' : ∀ q ∈ ps, Complete q := fun q hq => hc q (List.mem_cons_of_mem _ hq)
    have hs' : ∀ q ∈ ps, ∃ S, Sat q S := fun q hq => (hc' q hq).1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.length_cons] at hk2
    simp only [infoList, pc, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨q, hq, hx⟩ := any_infoList.mp h
      obtain ⟨κ, hκp, hκq⟩ := (cross_iff _ _).mp hx
      obtain ⟨Sp, hSp, a, ha, hka⟩ := (hc p List.mem_cons_self).2.1 κ hκp
      obtain ⟨Sq, hSq, b, hb, hkb⟩ := (hc' q hq).2.1 κ.opp hκq
      obtain ⟨T, hT, hsub⟩ := satK_embed hs' hq hSq (k := k') (by omega) (by omega)
      exact ⟨_, .take hSp hT, a, List.mem_append_left _ ha, b,
        List.mem_append_right _ (hsub b hb), κ, hka, hkb⟩
    · have hlen := pc_length h
      rw [infoList_eq, List.length_map] at hlen
      by_cases hlt : k' + 1 ≤ ps.length
      · obtain ⟨S, hS, hcf⟩ := satK_pc hc' (k := k' + 1) (by omega) hlt h
        exact ⟨S, .skip hS, hcf⟩
      · obtain ⟨S1, h1⟩ := (hc p List.mem_cons_self).1
        obtain ⟨S, hS, hcf⟩ := satK_pc hc' (k := k') (by omega) (by omega) h
        exact ⟨_, .take h1 hS, kconflict_mono (fun l hl => List.mem_append_right _ hl) hcf⟩

/-- List-level completeness for a `k`-of-`n` node with `1 ≤ k ≤ n`. -/
private theorem combine_complete {ps : List Policy} (hc : ∀ q ∈ ps, Complete q)
    {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ ps.length) :
    (∃ S, SatK k ps S) ∧
    (∀ κ : Kind, κ.get (combineThreshold k (infoList ps)) = true →
      ∃ S, SatK k ps S ∧ ∃ l ∈ S, l.is κ = true) ∧
    ((combineThreshold k (infoList ps)).containsCombination = true →
      ∃ S, SatK k ps S ∧ KConflict S) := by
  have hs : ∀ q ∈ ps, ∃ S, Sat q S := fun q hq => (hc q hq).1
  refine ⟨satK_exists hs hk2, fun κ hκ => ?_, fun hcc => ?_⟩
  · rw [combineThreshold_get] at hκ
    obtain ⟨q, hq, hκq⟩ := any_infoList.mp hκ
    obtain ⟨Sq, hSq, l, hl, hlκ⟩ := (hc q hq).2.1 κ hκq
    obtain ⟨S, hS, hsub⟩ := satK_embed hs hq hSq hk1 hk2
    exact ⟨S, hS, l, hsub l hl, hlκ⟩
  · rw [combineThreshold_cc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
    rcases hcc with h | ⟨hk, h⟩
    · obtain ⟨q, hq, hcq⟩ := any_infoList.mp h
      obtain ⟨Sq, hSq, hcf⟩ := (hc q hq).2.2 hcq
      obtain ⟨S, hS, hsub⟩ := satK_embed hs hq hSq hk1 hk2
      exact ⟨S, hS, kconflict_mono hsub hcf⟩
    · exact satK_pc hc hk hk2 h

theorem complete_of_wf : ∀ (p : Policy), WF p → Complete p
  | .unsat, h => (nomatch h)
  | .trivial, _ => ⟨⟨_, .trivial⟩, fun κ h => by cases κ <;> exact (nomatch h),
      fun h => (nomatch h)⟩
  | .key _, _ => ⟨⟨_, .key _⟩, fun κ h => by cases κ <;> exact (nomatch h),
      fun h => (nomatch h)⟩
  | .hash _, _ => ⟨⟨_, .hash _⟩, fun κ h => by cases κ <;> exact (nomatch h),
      fun h => (nomatch h)⟩
  | .after n, _ => ⟨⟨_, .after n⟩, fun κ h => ⟨_, .after n, _, List.mem_singleton_self _,
      by rw [← afterInfo_get]; exact h⟩, fun h => (nomatch h)⟩
  | .older n, _ => ⟨⟨_, .older n⟩, fun κ h => ⟨_, .older n, _, List.mem_singleton_self _,
      by rw [← olderInfo_get]; exact h⟩, fun h => (nomatch h)⟩
  | .and ps, h => by
    have hc : ∀ q ∈ ps, Complete q := fun q hq =>
      complete_of_wf q ((wfList_iff ps).mp h q hq)
    cases hps : ps with
    | nil => exact ⟨⟨_, .and .nil⟩, fun κ h => by cases κ <;> exact (nomatch h),
        fun h => (nomatch h)⟩
    | cons p' ps' =>
      rw [← hps]
      obtain ⟨h1, h2, h3⟩ := combine_complete hc (k := ps.length) (by simp [hps]) (Nat.le_refl _)
      refine ⟨?_, fun κ hκ => ?_, fun hcc => ?_⟩
      · obtain ⟨S, hS⟩ := h1; exact ⟨S, .and hS.toAll⟩
      · obtain ⟨S, hS, hl⟩ := h2 κ hκ; exact ⟨S, .and hS.toAll, hl⟩
      · obtain ⟨S, hS, hl⟩ := h3 hcc; exact ⟨S, .and hS.toAll, hl⟩
  | .or ps, ⟨hne, h⟩ => by
    have hc : ∀ q ∈ ps, Complete q := fun q hq =>
      complete_of_wf q ((wfList_iff ps).mp h q hq)
    obtain ⟨h1, h2, h3⟩ := combine_complete hc (k := 1) (Nat.le_refl _)
      (List.length_pos_iff.mpr hne)
    refine ⟨?_, fun κ hκ => ?_, fun hcc => ?_⟩
    · obtain ⟨S, hS⟩ := h1; exact ⟨S, .or hS.toOne⟩
    · obtain ⟨S, hS, hl⟩ := h2 κ hκ; exact ⟨S, .or hS.toOne, hl⟩
    · obtain ⟨S, hS, hl⟩ := h3 hcc; exact ⟨S, .or hS.toOne, hl⟩
  | .thresh k ps, ⟨hk1, hk2, h⟩ => by
    have hc : ∀ q ∈ ps, Complete q := fun q hq =>
      complete_of_wf q ((wfList_iff ps).mp h q hq)
    obtain ⟨h1, h2, h3⟩ := combine_complete hc hk1 hk2
    refine ⟨?_, fun κ hκ => ?_, fun hcc => ?_⟩
    · obtain ⟨S, hS⟩ := h1; exact ⟨S, .thresh hS⟩
    · obtain ⟨S, hS, hl⟩ := h2 κ hκ; exact ⟨S, .thresh hS, hl⟩
    · obtain ⟨S, hS, hl⟩ := h3 hcc; exact ⟨S, .thresh hS, hl⟩
termination_by p => p
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- **Theorem B (exactness).** For a well-formed policy with no `UNSATISFIABLE`
    leaf, every rejection is witnessed by a real mixing satisfaction. -/
theorem exactness (p : Policy) (hwf : WF p) (hr : rejects p = true) :
    ∃ S, Sat p S ∧ Conflict S := by
  obtain ⟨S, hS, hc⟩ := (complete_of_wf p hwf).2.2 hr
  exact ⟨S, hS, (conflict_iff S).mpr hc⟩

/-- A + B together: for well-formed unsat-free policies the detector is a
    decision procedure for "some satisfaction mixes heights and times". -/
theorem rejects_iff (p : Policy) (hwf : WF p) :
    rejects p = true ↔ ∃ S, Sat p S ∧ Conflict S :=
  ⟨exactness p hwf, fun ⟨S, hS, hc⟩ => completeness p S hS hc⟩

/-- **Theorem C (part 2).** For well-formed unsat-free policies each flag is set
    iff some satisfaction actually uses a leaf of that kind. -/
theorem flag_iff_sat (p : Policy) (hwf : WF p) (κ : Kind) :
    κ.get (policyInfo p) = true ↔ ∃ S, Sat p S ∧ ∃ l ∈ S, l.is κ = true :=
  ⟨(complete_of_wf p hwf).2.1 κ, fun ⟨S, hS, l, hl, hlκ⟩ => (sat_sound p S hS).1 l hl κ hlκ⟩

end Timelock
