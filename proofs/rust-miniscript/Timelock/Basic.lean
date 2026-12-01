/-
  Model of `TimelockInfo` and `combine_threshold` from rust-miniscript
  (commit adf262b349c2837d6e3368c3e057568710c442c8,
  src/miniscript/types/extra_props.rs lines 14-85), plus the bitcoin lock
  classifiers used by `after()` / `older()` (extra_props.rs ~455-500) and by
  `Policy::timelock_info` (src/policy/concrete.rs ~834-870).
-/

namespace Timelock

/-- `struct TimelockInfo` (five `bool` fields, `Default` = all false). -/
structure TimelockInfo where
  csvWithHeight : Bool
  csvWithTime : Bool
  cltvWithHeight : Bool
  cltvWithTime : Bool
  containsCombination : Bool
  deriving DecidableEq, Repr

namespace TimelockInfo

/-- `TimelockInfo::new()` (= `TimelockInfo::default()`). -/
def new : TimelockInfo := ⟨false, false, false, false, false⟩

/-- The closure body of the `fold` in `combine_threshold`, transcribed
    statement by statement (Rust `|=` on `bool` is plain disjunction). -/
def step (k : Nat) (acc t : TimelockInfo) : TimelockInfo :=
  let cc0 :=
    if k > 1 then
      let heightAndTime :=
        (acc.csvWithHeight && t.csvWithTime)
          || (acc.csvWithTime && t.csvWithHeight)
          || (acc.cltvWithTime && t.cltvWithHeight)
          || (acc.cltvWithHeight && t.cltvWithTime)
      acc.containsCombination || heightAndTime
    else acc.containsCombination
  { csvWithHeight := acc.csvWithHeight || t.csvWithHeight
    csvWithTime := acc.csvWithTime || t.csvWithTime
    cltvWithHeight := acc.cltvWithHeight || t.cltvWithHeight
    cltvWithTime := acc.cltvWithTime || t.cltvWithTime
    containsCombination := cc0 || t.containsCombination }

/-- `TimelockInfo::combine_threshold(k, timelocks)`:
    `timelocks.into_iter().fold(Self::default(), |acc, t| ...)`. -/
def combineThreshold (k : Nat) (ts : List TimelockInfo) : TimelockInfo :=
  ts.foldl (step k) new

/-- `combine_and(a, b) = combine_threshold(2, once(a).chain(once(b)))`. -/
def combineAnd (a b : TimelockInfo) : TimelockInfo := combineThreshold 2 [a, b]

/-- `combine_or(a, b) = combine_threshold(1, once(a).chain(once(b)))`. -/
def combineOr (a b : TimelockInfo) : TimelockInfo := combineThreshold 1 [a, b]

end TimelockInfo

/-! ## Bitcoin lock classification -/

/-- `bitcoin::absolute::LOCK_TIME_THRESHOLD`. -/
def lockTimeThreshold : UInt32 := 500000000

/-- `absolute::LockTime::is_block_height`: consensus value `< 500_000_000`. -/
def absIsHeight (n : UInt32) : Bool := decide (n < lockTimeThreshold)

/-- `absolute::LockTime::is_block_time`: consensus value `≥ 500_000_000`. -/
def absIsTime (n : UInt32) : Bool := decide (lockTimeThreshold ≤ n)

/-- `Sequence::LOCK_TIME_DISABLE_FLAG_MASK` (bit 31). -/
def disableFlagMask : UInt32 := 0x80000000

/-- `Sequence::LOCK_TYPE_MASK` (bit 22). -/
def lockTypeMask : UInt32 := 0x00400000

/-- `Sequence::is_relative_lock_time`: disable flag clear. A `RelLockTime`
    always satisfies this (its constructor goes through
    `to_relative_lock_time`, which rejects the disable bit). -/
def relEnabled (n : UInt32) : Bool := (n &&& disableFlagMask) == 0

/-- `Sequence::is_height_locked`. -/
def relIsHeight (n : UInt32) : Bool := relEnabled n && ((n &&& lockTypeMask) == 0)

/-- `Sequence::is_time_locked`. -/
def relIsTime (n : UInt32) : Bool := relEnabled n && ((n &&& lockTypeMask) != 0)

/-- Absolute classifier is exclusive (for every `u32`). -/
theorem abs_exclusive (n : UInt32) : ¬ (absIsHeight n = true ∧ absIsTime n = true) := by
  simp only [absIsHeight, absIsTime, decide_eq_true_eq, UInt32.lt_iff_toNat_lt,
    UInt32.le_iff_toNat_le]
  omega

/-- Absolute classifier is exhaustive (for every `u32`). -/
theorem abs_exhaustive (n : UInt32) : absIsHeight n = true ∨ absIsTime n = true := by
  simp only [absIsHeight, absIsTime, decide_eq_true_eq, UInt32.lt_iff_toNat_lt,
    UInt32.le_iff_toNat_le]
  omega

/-- Relative classifier is exclusive (for every `u32`). -/
theorem rel_exclusive (n : UInt32) : ¬ (relIsHeight n = true ∧ relIsTime n = true) := by
  simp only [relIsHeight, relIsTime, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  intro h
  exact h.2.2 h.1.2

/-- Relative classifier is exhaustive on every `u32` that a `RelLockTime`
    can carry (disable flag clear). -/
theorem rel_exhaustive (n : UInt32) (h : relEnabled n = true) :
    relIsHeight n = true ∨ relIsTime n = true := by
  simp only [relIsHeight, relIsTime, h, Bool.true_and, bne_iff_ne, ne_eq, beq_iff_eq]
  exact Classical.em _

private theorem nat_and_two_pow (x k : Nat) : x &&& 2 ^ k = 2 ^ k * (x.testBit k).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  cases h : x.testBit k <;> by_cases hi : k = i
  · subst hi; simp [h]
  · simp [hi]
  · subst hi; simp [h]
  · simp [hi]

/-- Every `u32` below `2^31` has the disable flag clear. -/
theorem relEnabled_of_lt (n : UInt32) (h : n.toNat < 2 ^ 31) : relEnabled n = true := by
  simp only [relEnabled, beq_iff_eq]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  show n.toNat &&& 2 ^ 31 = 0
  rw [nat_and_two_pow, Nat.testBit_lt_two_pow h]
  rfl

/-- The time/height bit really is bit 22 of the consensus value. -/
theorem relIsTime_iff_testBit (n : UInt32) (h : relEnabled n = true) :
    relIsTime n = n.toNat.testBit 22 := by
  have key : (n &&& lockTypeMask).toNat = 2 ^ 22 * (n.toNat.testBit 22).toNat := by
    rw [UInt32.toNat_and]
    show n.toNat &&& 2 ^ 22 = _
    rw [nat_and_two_pow]
  simp only [relIsTime, h, Bool.true_and]
  cases hb : n.toNat.testBit 22
  · rw [hb] at key
    have : n &&& lockTypeMask = 0 := UInt32.toNat_inj.mp (by simpa using key)
    simp [this]
  · rw [hb] at key
    have : n &&& lockTypeMask ≠ 0 := by
      intro h0; rw [h0] at key; simp at key
    simpa using this

end Timelock
