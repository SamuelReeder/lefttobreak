/-
  (F) Concrete regression checks mirroring upstream unit tests, and the
  counterexamples that delimit theorems A/B.
-/
import Timelock.Miniscript

namespace Timelock

open TimelockInfo

/-! ## Upstream `extra_props.rs` test `combine_threshold` -/

private def time1 : TimelockInfo := { TimelockInfo.new with csvWithTime := true }
private def time2 : TimelockInfo := { TimelockInfo.new with csvWithTime := true }
private def height : TimelockInfo := { TimelockInfo.new with csvWithHeight := true }

/-- `combine_threshold(1, [time1, time2, height])` has no unspendable path;
    `combine_threshold(2, ..)` does. -/
theorem upstream_combine_threshold :
    (combineThreshold 1 [time1, time2, height]).containsCombination = false ∧
    (combineThreshold 2 [time1, time2, height]).containsCombination = true := by
  decide

/-! ## Upstream `concrete.rs` test `check_timelocks` (`#[should_panic]`) -/

/-- `"and(after(10),after(500000000))"` is rejected by `check_timelocks`. -/
theorem upstream_check_timelocks :
    rejects (.and [.after 10, .after 500000000]) = true := by decide

/-! ## Further concrete checks -/

/-- Boundary: 499999999 is a height, 500000000 a time. -/
theorem threshold_boundary :
    absIsHeight 499999999 = true ∧ absIsTime 500000000 = true ∧
    rejects (.and [.after 1, .after 499999999]) = false ∧
    rejects (.and [.after 499999999, .after 500000000]) = true := by decide

/-- CSV: bit 22 selects time; the disable bit (31) yields neither class. -/
theorem csv_classification :
    relIsHeight 144 = true ∧ relIsTime 0x00400001 = true ∧
    relIsHeight 0x80000000 = false ∧ relIsTime 0x80400000 = false := by decide

/-- Disjunction never mixes; mixing CSV with CLTV is not a conflict. -/
theorem or_and_family_checks :
    rejects (.or [.after 10, .after 500000000]) = false ∧
    rejects (.and [.older 144, .after 500000000]) = false ∧
    rejects (.and [.older 144, .older 0x00400001]) = true := by decide

/-- `thresh(2, older(10), older(0x400010), pk)` rejects; `thresh(1, ..)` does not. -/
theorem thresh_checks :
    rejects (.thresh 2 [.older 10, .older 0x400010, .key 0]) = true ∧
    rejects (.thresh 1 [.older 10, .older 0x400010, .key 0]) = false ∧
    rejects (.thresh 3 [.or [.older 10, .older 0x400010], .key 1, .key 2]) = false := by decide

/-- Miniscript fold: `and_v(v:after(10),after(500000000))` rejects,
    `or_i(after(10),after(500000000))` does not,
    `andor(after(10),after(500000000),pk)` rejects (the `and` branch mixes),
    `andor(pk,after(10),after(500000000))` does not. -/
theorem miniscript_checks :
    msRejects (.andV (.verify (.after 10)) (.after 500000000)) = true ∧
    msRejects (.orI (.after 10) (.after 500000000)) = false ∧
    msRejects (.andOr (.after 10) (.after 500000000) (.pkK 0)) = true ∧
    msRejects (.andOr (.pkK 0) (.after 10) (.after 500000000)) = false ∧
    msRejects (.thresh 2 [.older 10, .swap (.older 0x400010)]) = true := by decide

/-! ## Counterexamples delimiting B (and the exact-k choice) -/

/-- B needs "no `UNSATISFIABLE`": this policy is rejected but has no
    satisfaction at all, so the rejection is not witnessed. -/
theorem cex_unsat :
    rejects (.and [.unsat, .after 10, .after 500000000]) = true ∧
    ∀ S, ¬ Sat (.and [.unsat, .after 10, .after 500000000]) S := by
  refine ⟨by decide, fun S h => ?_⟩
  cases h with
  | and h => cases h with
    | cons h _ => exact (nomatch h)

/-- B needs `k ≤ n` (enforced by upstream `Threshold`): rejected, no satisfaction. -/
theorem cex_k_gt_n :
    rejects (.thresh 3 [.after 10, .after 500000000]) = true ∧
    ∀ S, ¬ Sat (.thresh 3 [.after 10, .after 500000000]) S := by
  refine ⟨by decide, fun S h => ?_⟩
  cases h with
  | thresh h => have := SatK.le_length h; simp at this

/-- B needs `k ≥ 1` (enforced by upstream `Threshold`): `thresh(0, ..)` is
    rejected through its child, yet its only satisfaction is empty. -/
theorem cex_k_zero :
    rejects (.thresh 0 [.and [.after 10, .after 500000000]]) = true ∧
    ∀ S, Sat (.thresh 0 [.and [.after 10, .after 500000000]]) S → S = [] := by
  refine ⟨by decide, fun S h => ?_⟩
  cases h with
  | thresh h => exact SatK.zero_nil h

/-- "Satisfy *at least* k children" is NOT equivalent for theorem A: with
    `thresh(1, after(10), after(500000000))` the detector accepts, but choosing
    both children (2 ≥ 1) mixes a height and a time. Exact-k semantics (what the
    Miniscript `thresh` script enforces via `<k> OP_EQUAL`) is required. -/
theorem cex_at_least_k :
    rejects (.thresh 1 [.after 10, .after 500000000]) = false ∧
    ∃ j, 1 ≤ j ∧ ∃ S, SatK j [.after 10, .after 500000000] S ∧ Conflict S := by
  refine ⟨by decide, 2, by decide, [.abs 10, .abs 500000000], ?_, ?_⟩
  · exact .take (.after 10) (.take (.after 500000000) .nil)
  · exact Or.inr ⟨⟨10, by simp, by decide⟩, ⟨500000000, by simp, by decide⟩⟩

/-- Miniscript analogue of `cex_unsat`: `and_v(v:0, and_v(v:after(10),after(500000000)))`. -/
theorem cex_ms_false :
    msRejects (.andV (.verify .false_) (.andV (.verify (.after 10)) (.after 500000000))) = true ∧
    ∀ S, ¬ TSat (.andV (.verify .false_) (.andV (.verify (.after 10)) (.after 500000000))) S := by
  refine ⟨by decide, fun S h => ?_⟩
  cases h with
  | andV h _ => cases h with
    | verify h => exact (nomatch h)

end Timelock
