/-
  Algebra of `combine_threshold`: closed form of the fold, permutation
  invariance, and the k = 1 / k ≥ 2 behaviour.
-/
import Timelock.Basic

namespace Timelock

/-- The four lock kinds tracked by the boolean flags. -/
inductive Kind
  | csvH | csvT | cltvH | cltvT
  deriving DecidableEq, Repr

namespace Kind

/-- Field selector. -/
def get : Kind → TimelockInfo → Bool
  | csvH, t => t.csvWithHeight
  | csvT, t => t.csvWithTime
  | cltvH, t => t.cltvWithHeight
  | cltvT, t => t.cltvWithTime

/-- The kind that conflicts with a given kind (height ↔ time, same lock family). -/
def opp : Kind → Kind
  | csvH => csvT
  | csvT => csvH
  | cltvH => cltvT
  | cltvT => cltvH

@[simp] theorem opp_opp (κ : Kind) : κ.opp.opp = κ := by cases κ <;> rfl

theorem exists_iff (P : Kind → Prop) : (∃ κ, P κ) ↔ P csvH ∨ P csvT ∨ P cltvH ∨ P cltvT := by
  constructor
  · rintro ⟨κ, h⟩; cases κ <;> simp_all
  · rintro (h | h | h | h) <;> exact ⟨_, h⟩

end Kind

open TimelockInfo

/-- The `height_and_time` test of the Rust fold, as a function of the two
    flag vectors (it only reads the four flags). -/
def cross (a t : TimelockInfo) : Bool :=
  (a.csvWithHeight && t.csvWithTime) || (a.csvWithTime && t.csvWithHeight)
    || (a.cltvWithTime && t.cltvWithHeight) || (a.cltvWithHeight && t.cltvWithTime)

theorem cross_iff (a t : TimelockInfo) :
    cross a t = true ↔ ∃ κ : Kind, κ.get a = true ∧ κ.opp.get t = true := by
  rw [Kind.exists_iff]
  cases a; cases t
  simp only [cross, Kind.get, Kind.opp, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
    · exact Or.inl (Or.inr h)

theorem cross_comm (a t : TimelockInfo) : cross a t = cross t a := by
  cases a; cases t; simp only [cross]
  rename_i a1 a2 a3 a4 _ t1 t2 t3 t4 _
  revert a1 a2 a3 a4 t1 t2 t3 t4; decide

/-- Some ordered pair `(tᵢ, tⱼ)`, `i < j`, of list elements conflicts. -/
def pc : List TimelockInfo → Bool
  | [] => false
  | t :: rest => rest.any (cross t) || pc rest

private theorem any_or {α} (l : List α) (f g : α → Bool) :
    l.any (fun x => f x || g x) = (l.any f || l.any g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, ih]
    cases f x <;> cases g x <;> simp

private theorem cross_step (k : Nat) (acc t u : TimelockInfo) :
    cross (step k acc t) u = (cross acc u || cross t u) := by
  cases acc; cases t; cases u
  simp only [cross, step]
  rename_i a1 a2 a3 a4 _ t1 t2 t3 t4 _ u1 u2 u3 u4 _
  revert a1 a2 a3 a4 t1 t2 t3 t4 u1 u2 u3 u4; decide

private theorem step_cc (k : Nat) (acc t : TimelockInfo) :
    (step k acc t).containsCombination =
      ((if k > 1 then acc.containsCombination || cross acc t else acc.containsCombination)
        || t.containsCombination) := rfl

private theorem fold_closed (k : Nat) (ts : List TimelockInfo) (acc : TimelockInfo) :
    ts.foldl (step k) acc =
      { csvWithHeight := acc.csvWithHeight || ts.any (·.csvWithHeight)
        csvWithTime := acc.csvWithTime || ts.any (·.csvWithTime)
        cltvWithHeight := acc.cltvWithHeight || ts.any (·.cltvWithHeight)
        cltvWithTime := acc.cltvWithTime || ts.any (·.cltvWithTime)
        containsCombination := acc.containsCombination || ts.any (·.containsCombination)
          || (decide (k > 1) && (ts.any (cross acc) || pc ts)) } := by
  induction ts generalizing acc with
  | nil => cases acc; simp [pc]
  | cons t rest ih =>
    rw [List.foldl_cons, ih]
    have hc : (fun u => cross (step k acc t) u) = (fun u => cross acc u || cross t u) := by
      funext u; exact cross_step k acc t u
    simp only [hc, any_or, List.any_cons, pc]
    clear hc ih
    simp only [TimelockInfo.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [step, Bool.or_assoc]
    · simp only [step, Bool.or_assoc]
    · simp only [step, Bool.or_assoc]
    · simp only [step, Bool.or_assoc]
    · rw [step_cc]
      generalize acc.containsCombination = a5
      generalize cross acc t = c
      generalize t.containsCombination = t5
      generalize rest.any (·.containsCombination) = r5
      generalize rest.any (fun u => cross acc u) = x1
      generalize rest.any (fun u => cross t u) = x2
      generalize pc rest = x3
      by_cases hk : k > 1
      · simp only [hk, if_true, decide_true]
        revert a5 c t5 r5 x1 x2 x3; decide
      · simp only [hk, if_false, decide_false]
        revert a5 c t5 r5 x1 x2 x3; decide

/-- Closed form of `combine_threshold`: each flag is the disjunction of the
    children's flags; `contains_combination` is set iff some child has it, or
    `k > 1` and two distinct children carry conflicting flags. -/
theorem combineThreshold_eq (k : Nat) (ts : List TimelockInfo) :
    combineThreshold k ts =
      { csvWithHeight := ts.any (·.csvWithHeight)
        csvWithTime := ts.any (·.csvWithTime)
        cltvWithHeight := ts.any (·.cltvWithHeight)
        cltvWithTime := ts.any (·.cltvWithTime)
        containsCombination := ts.any (·.containsCombination) || (decide (k > 1) && pc ts) } := by
  rw [combineThreshold, fold_closed]
  have : ts.any (cross TimelockInfo.new) = false := by
    rw [List.any_eq_false]; intro x _; cases x; simp [cross, TimelockInfo.new]
  rw [this]
  simp [TimelockInfo.new]

theorem combineThreshold_get (k : Nat) (ts : List TimelockInfo) (κ : Kind) :
    κ.get (combineThreshold k ts) = ts.any κ.get := by
  rw [combineThreshold_eq]; cases κ <;> rfl

theorem combineThreshold_cc (k : Nat) (ts : List TimelockInfo) :
    (combineThreshold k ts).containsCombination
      = (ts.any (·.containsCombination) || (decide (k > 1) && pc ts)) := by
  rw [combineThreshold_eq]

/-! ## (E) algebra -/

private theorem any_perm {α} {l l' : List α} (f : α → Bool) (h : l.Perm l') :
    l.any f = l'.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hf⟩ => ⟨x, h.mem_iff.mp hx, hf⟩,
         fun ⟨x, hx, hf⟩ => ⟨x, h.mem_iff.mpr hx, hf⟩⟩

private theorem pc_perm {l l' : List TimelockInfo} (h : l.Perm l') : pc l = pc l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [pc, ih, any_perm _ ‹_›]
  | swap x y l =>
    simp only [pc, List.any_cons, cross_comm y x]
    cases cross x y <;> cases l.any (cross x) <;> cases l.any (cross y) <;> cases pc l <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- E1: `combine_threshold` is invariant under any permutation of its children. -/
theorem combineThreshold_perm (k : Nat) {ts ts' : List TimelockInfo} (h : ts.Perm ts') :
    combineThreshold k ts = combineThreshold k ts' := by
  rw [combineThreshold_eq, combineThreshold_eq, pc_perm h, any_perm _ h, any_perm _ h,
    any_perm _ h, any_perm _ h, any_perm _ h]

/-- E2: with `k = 1` (disjunction) `contains_combination` is exactly the
    disjunction of the children's. Same for `k = 0`. -/
theorem combineThreshold_le_one_cc (k : Nat) (hk : k ≤ 1) (ts : List TimelockInfo) :
    (combineThreshold k ts).containsCombination = ts.any (·.containsCombination) := by
  rw [combineThreshold_cc]
  have : decide (k > 1) = false := by simp; omega
  simp [this]

/-- E3: for `k ≥ 2` the result does not depend on the exact `k`. -/
theorem combineThreshold_ge_two (k : Nat) (hk : 2 ≤ k) (ts : List TimelockInfo) :
    combineThreshold k ts = combineThreshold 2 ts := by
  rw [combineThreshold_eq, combineThreshold_eq]
  have : decide (k > 1) = true := by simp; omega
  simp [this]

/-- E4: `combine_and` / `combine_or` are commutative. -/
theorem combineAnd_comm (a b : TimelockInfo) : combineAnd a b = combineAnd b a :=
  combineThreshold_perm 2 (List.Perm.swap b a [])

theorem combineOr_comm (a b : TimelockInfo) : combineOr a b = combineOr b a :=
  combineThreshold_perm 1 (List.Perm.swap b a [])

end Timelock
