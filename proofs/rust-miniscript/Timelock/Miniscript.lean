/-
  Miniscript `Terminal` AST (src/miniscript/decode.rs:90-162) and the
  `ExtData::type_check` timelock fold (src/miniscript/types/extra_props.rs
  ~949-1018), with an independent satisfaction semantics. Theorem D: the
  detector's completeness (A) and exactness (B) carry over.

  Modeling notes
  * Every fragment is modeled, including ones the B/V/K/W type system would
    reject; the theorems therefore cover a superset of valid Miniscripts.
  * Satisfaction semantics counts the timelocks of the *satisfied* branches.
    Canonical dissatisfactions never satisfy `after`/`older` (they have no
    dissatisfaction, extra_props.rs `dissat_data: None`). Non-canonical
    (malleable) dissatisfactions such as `[sat X][dissat Y]` for `and_b` are not
    modeled; upstream's `timelock_info` does not consider them either.
  * `Multi`/`MultiA` carry a `Threshold` (1 ≤ k ≤ n enforced upstream); keys
    contribute no timelocks, so their satisfaction is `[]`.
-/
import Timelock.Policy

namespace Timelock

open TimelockInfo

/-- `enum Terminal` (decode.rs:90). Keys / hashes are uninterpreted. -/
inductive Terminal
  | true_
  | false_
  | pkK (pk : Nat)
  | pkH (pk : Nat)
  | rawPkH (h : Nat)
  | after (n : UInt32)
  | older (n : UInt32)
  | sha256 (h : Nat)
  | hash256 (h : Nat)
  | ripemd160 (h : Nat)
  | hash160 (h : Nat)
  | alt (t : Terminal)
  | swap (t : Terminal)
  | check (t : Terminal)
  | dupIf (t : Terminal)
  | verify (t : Terminal)
  | nonZero (t : Terminal)
  | zeroNotEqual (t : Terminal)
  | andV (a b : Terminal)
  | andB (a b : Terminal)
  | andOr (a b c : Terminal)
  | orB (a b : Terminal)
  | orD (a b : Terminal)
  | orC (a b : Terminal)
  | orI (a b : Terminal)
  | thresh (k : Nat) (ts : List Terminal)
  | multi (k : Nat) (pks : List Nat)
  | sortedMulti (k : Nat) (pks : List Nat)
  | multiA (k : Nat) (pks : List Nat)
  | sortedMultiA (k : Nat) (pks : List Nat)
  deriving Repr

mutual
/-- `ExtData::type_check(..).timelock_info`, case by case:
    `TRUE`/`FALSE`/keys/multi/hashes → `TimelockInfo::new()`;
    `after`/`older` → lock-classified info; `cast_*` wrappers pass through;
    `and_b`, `and_v` → `combine_and`; `or_b`, `or_d`, `or_c`, `or_i` → `combine_or`;
    `and_or(a,b,c)` → `combine_or(combine_and(a,b), c)`;
    `threshold(k, n, ..)` → `combine_threshold(k, children in order)`. -/
def msInfo : Terminal → TimelockInfo
  | .after n => afterInfo n
  | .older n => olderInfo n
  | .alt t | .swap t | .check t | .dupIf t | .verify t | .nonZero t | .zeroNotEqual t => msInfo t
  | .andV a b | .andB a b => combineAnd (msInfo a) (msInfo b)
  | .orB a b | .orD a b | .orC a b | .orI a b => combineOr (msInfo a) (msInfo b)
  | .andOr a b c => combineOr (combineAnd (msInfo a) (msInfo b)) (msInfo c)
  | .thresh k ts => combineThreshold k (msInfoList ts)
  | _ => TimelockInfo.new
def msInfoList : List Terminal → List TimelockInfo
  | [] => []
  | t :: ts => msInfo t :: msInfoList ts
end

mutual
/-- `TSat t S`: some satisfaction of `t` uses exactly the timelock leaves `S`. -/
inductive TSat : Terminal → List Lock → Prop
  | true_ : TSat .true_ []
  | pkK (pk : Nat) : TSat (.pkK pk) []
  | pkH (pk : Nat) : TSat (.pkH pk) []
  | rawPkH (h : Nat) : TSat (.rawPkH h) []
  | sha256 (h : Nat) : TSat (.sha256 h) []
  | hash256 (h : Nat) : TSat (.hash256 h) []
  | ripemd160 (h : Nat) : TSat (.ripemd160 h) []
  | hash160 (h : Nat) : TSat (.hash160 h) []
  | multi (k pks) : TSat (.multi k pks) []
  | sortedMulti (k pks) : TSat (.sortedMulti k pks) []
  | multiA (k pks) : TSat (.multiA k pks) []
  | sortedMultiA (k pks) : TSat (.sortedMultiA k pks) []
  | after (n : UInt32) : TSat (.after n) [.abs n]
  | older (n : UInt32) : TSat (.older n) [.rel n]
  | alt {t S} : TSat t S → TSat (.alt t) S
  | swap {t S} : TSat t S → TSat (.swap t) S
  | check {t S} : TSat t S → TSat (.check t) S
  | dupIf {t S} : TSat t S → TSat (.dupIf t) S
  | verify {t S} : TSat t S → TSat (.verify t) S
  | nonZero {t S} : TSat t S → TSat (.nonZero t) S
  | zeroNotEqual {t S} : TSat t S → TSat (.zeroNotEqual t) S
  | andV {a b S T} : TSat a S → TSat b T → TSat (.andV a b) (S ++ T)
  | andB {a b S T} : TSat a S → TSat b T → TSat (.andB a b) (S ++ T)
  | andOrL {a b c S T} : TSat a S → TSat b T → TSat (.andOr a b c) (S ++ T)
  | andOrR {a b c S} : TSat c S → TSat (.andOr a b c) S
  | orBL {a b S} : TSat a S → TSat (.orB a b) S
  | orBR {a b S} : TSat b S → TSat (.orB a b) S
  | orDL {a b S} : TSat a S → TSat (.orD a b) S
  | orDR {a b S} : TSat b S → TSat (.orD a b) S
  | orCL {a b S} : TSat a S → TSat (.orC a b) S
  | orCR {a b S} : TSat b S → TSat (.orC a b) S
  | orIL {a b S} : TSat a S → TSat (.orI a b) S
  | orIR {a b S} : TSat b S → TSat (.orI a b) S
  | thresh {k ts S} : TSatK k ts S → TSat (.thresh k ts) S
/-- Satisfy exactly `k` of the children. -/
inductive TSatK : Nat → List Terminal → List Lock → Prop
  | nil : TSatK 0 [] []
  | skip {k t ts S} : TSatK k ts S → TSatK k (t :: ts) S
  | take {k t ts S T} : TSat t S → TSatK k ts T → TSatK (k + 1) (t :: ts) (S ++ T)
end

/-! ## Translation to the concrete-policy model (proof device only) -/

mutual
def toPolicy : Terminal → Policy
  | .true_ => .trivial
  | .false_ => .unsat
  | .after n => .after n
  | .older n => .older n
  | .sha256 _ | .hash256 _ | .ripemd160 _ | .hash160 _ => .hash 0
  | .alt t | .swap t | .check t | .dupIf t | .verify t | .nonZero t | .zeroNotEqual t =>
    toPolicy t
  | .andV a b | .andB a b => .and [toPolicy a, toPolicy b]
  | .orB a b | .orD a b | .orC a b | .orI a b => .or [toPolicy a, toPolicy b]
  | .andOr a b c => .or [.and [toPolicy a, toPolicy b], toPolicy c]
  | .thresh k ts => .thresh k (toPolicyList ts)
  | _ => .key 0
def toPolicyList : List Terminal → List Policy
  | [] => []
  | t :: ts => toPolicy t :: toPolicyList ts
end

mutual
theorem msInfo_eq : ∀ t : Terminal, msInfo t = policyInfo (toPolicy t)
  | .true_ | .false_ | .pkK _ | .pkH _ | .rawPkH _ | .sha256 _ | .hash256 _ | .ripemd160 _
  | .hash160 _ | .multi _ _ | .sortedMulti _ _ | .multiA _ _ | .sortedMultiA _ _
  | .after _ | .older _ => rfl
  | .alt t | .swap t | .check t | .dupIf t | .verify t | .nonZero t | .zeroNotEqual t => by
    simp only [msInfo, toPolicy, msInfo_eq t]
  | .andV a b | .andB a b => by
    simp only [msInfo, toPolicy, policyInfo, infoList, combineAnd, msInfo_eq a, msInfo_eq b,
      List.length_cons, List.length_nil]
  | .orB a b | .orD a b | .orC a b | .orI a b => by
    simp only [msInfo, toPolicy, policyInfo, infoList, combineOr, msInfo_eq a, msInfo_eq b]
  | .andOr a b c => by
    simp only [msInfo, toPolicy, policyInfo, infoList, combineOr, combineAnd, msInfo_eq a,
      msInfo_eq b, msInfo_eq c, List.length_cons, List.length_nil]
  | .thresh k ts => by
    simp only [msInfo, toPolicy, policyInfo, msInfoList_eq ts]
theorem msInfoList_eq : ∀ ts : List Terminal, msInfoList ts = infoList (toPolicyList ts)
  | [] => rfl
  | t :: ts => by simp only [msInfoList, toPolicyList, infoList, msInfo_eq t, msInfoList_eq ts]
end

private theorem sat_pair {p q : Policy} {S T : List Lock} (hp : Sat p S) (hq : Sat q T) :
    Sat (.and [p, q]) (S ++ T) := by
  have := SatAll.cons hp (SatAll.cons hq .nil)
  rw [List.append_nil] at this
  exact .and this

mutual
theorem tsat_to_sat : ∀ {t : Terminal} {S : List Lock}, TSat t S → Sat (toPolicy t) S
  | _, _, .true_ => .trivial
  | _, _, .pkK _ | _, _, .pkH _ | _, _, .rawPkH _ | _, _, .multi _ _ | _, _, .sortedMulti _ _
  | _, _, .multiA _ _ | _, _, .sortedMultiA _ _ => .key 0
  | _, _, .sha256 _ | _, _, .hash256 _ | _, _, .ripemd160 _ | _, _, .hash160 _ => .hash 0
  | _, _, .after n => .after n
  | _, _, .older n => .older n
  | _, _, .alt h | _, _, .swap h | _, _, .check h | _, _, .dupIf h | _, _, .verify h
  | _, _, .nonZero h | _, _, .zeroNotEqual h => by have := tsat_to_sat h; exact this
  | _, _, .andV h1 h2 | _, _, .andB h1 h2 => sat_pair (tsat_to_sat h1) (tsat_to_sat h2)
  | _, _, .andOrL h1 h2 => .or (.here (sat_pair (tsat_to_sat h1) (tsat_to_sat h2)))
  | _, _, .andOrR h => .or (.there (.here (tsat_to_sat h)))
  | _, _, .orBL h | _, _, .orDL h | _, _, .orCL h | _, _, .orIL h => .or (.here (tsat_to_sat h))
  | _, _, .orBR h | _, _, .orDR h | _, _, .orCR h | _, _, .orIR h =>
    .or (.there (.here (tsat_to_sat h)))
  | _, _, .thresh h => .thresh (tsatK_to_satK h)
theorem tsatK_to_satK : ∀ {k : Nat} {ts : List Terminal} {S : List Lock},
    TSatK k ts S → SatK k (toPolicyList ts) S
  | _, _, _, .nil => .nil
  | _, _, _, .skip h => .skip (tsatK_to_satK h)
  | _, _, _, .take h1 h2 => .take (tsat_to_sat h1) (tsatK_to_satK h2)
end

private theorem sat_pair_inv {p q : Policy} {S : List Lock} (h : Sat (.and [p, q]) S) :
    ∃ S1 S2, S = S1 ++ S2 ∧ Sat p S1 ∧ Sat q S2 := by
  cases h with
  | and h =>
    cases h with
    | cons h1 h2 =>
      cases h2 with
      | cons h2 h3 =>
        cases h3
        exact ⟨_, _, by rw [List.append_nil], h1, h2⟩

private theorem sat_or2_inv {p q : Policy} {S : List Lock} (h : Sat (.or [p, q]) S) :
    Sat p S ∨ Sat q S := by
  cases h with
  | or h =>
    cases h with
    | here h => exact Or.inl h
    | there h =>
      cases h with
      | here h => exact Or.inr h
      | there h => cases h

mutual
theorem sat_to_tsat : ∀ (t : Terminal) {S : List Lock}, Sat (toPolicy t) S → TSat t S
  | .true_, _, h => by cases h; exact .true_
  | .false_, _, h => (nomatch h)
  | .pkK _, _, h => by cases h; exact .pkK _
  | .pkH _, _, h => by cases h; exact .pkH _
  | .rawPkH _, _, h => by cases h; exact .rawPkH _
  | .multi _ _, _, h => by cases h; exact .multi _ _
  | .sortedMulti _ _, _, h => by cases h; exact .sortedMulti _ _
  | .multiA _ _, _, h => by cases h; exact .multiA _ _
  | .sortedMultiA _ _, _, h => by cases h; exact .sortedMultiA _ _
  | .sha256 _, _, h => by cases h; exact .sha256 _
  | .hash256 _, _, h => by cases h; exact .hash256 _
  | .ripemd160 _, _, h => by cases h; exact .ripemd160 _
  | .hash160 _, _, h => by cases h; exact .hash160 _
  | .after _, _, h => by cases h; exact .after _
  | .older _, _, h => by cases h; exact .older _
  | .alt t, _, h => .alt (sat_to_tsat t h)
  | .swap t, _, h => .swap (sat_to_tsat t h)
  | .check t, _, h => .check (sat_to_tsat t h)
  | .dupIf t, _, h => .dupIf (sat_to_tsat t h)
  | .verify t, _, h => .verify (sat_to_tsat t h)
  | .nonZero t, _, h => .nonZero (sat_to_tsat t h)
  | .zeroNotEqual t, _, h => .zeroNotEqual (sat_to_tsat t h)
  | .andV a b, _, h => by
    obtain ⟨_, _, rfl, h1, h2⟩ := sat_pair_inv h
    exact .andV (sat_to_tsat a h1) (sat_to_tsat b h2)
  | .andB a b, _, h => by
    obtain ⟨_, _, rfl, h1, h2⟩ := sat_pair_inv h
    exact .andB (sat_to_tsat a h1) (sat_to_tsat b h2)
  | .orB a b, _, h => (sat_or2_inv h).elim (fun h => .orBL (sat_to_tsat a h))
      (fun h => .orBR (sat_to_tsat b h))
  | .orD a b, _, h => (sat_or2_inv h).elim (fun h => .orDL (sat_to_tsat a h))
      (fun h => .orDR (sat_to_tsat b h))
  | .orC a b, _, h => (sat_or2_inv h).elim (fun h => .orCL (sat_to_tsat a h))
      (fun h => .orCR (sat_to_tsat b h))
  | .orI a b, _, h => (sat_or2_inv h).elim (fun h => .orIL (sat_to_tsat a h))
      (fun h => .orIR (sat_to_tsat b h))
  | .andOr a b c, _, h => by
    rcases sat_or2_inv h with h | h
    · obtain ⟨_, _, rfl, h1, h2⟩ := sat_pair_inv h
      exact .andOrL (sat_to_tsat a h1) (sat_to_tsat b h2)
    · exact .andOrR (sat_to_tsat c h)
  | .thresh k ts, _, h => by
    cases h with
    | thresh h => exact .thresh (satK_to_tsatK ts h)
theorem satK_to_tsatK : ∀ (ts : List Terminal) {k : Nat} {S : List Lock},
    SatK k (toPolicyList ts) S → TSatK k ts S
  | [], _, _, h => by cases h; exact .nil
  | t :: ts, _, _, h => by
    cases h with
    | skip h => exact .skip (satK_to_tsatK ts h)
    | take h1 h2 => exact .take (sat_to_tsat t h1) (satK_to_tsatK ts h2)
end

theorem tsat_iff (t : Terminal) (S : List Lock) : TSat t S ↔ Sat (toPolicy t) S :=
  ⟨tsat_to_sat, sat_to_tsat t⟩

/-- `Miniscript` rejection (`ext.timelock_info.contains_unspendable_path()`). -/
def msRejects (t : Terminal) : Bool := (msInfo t).containsCombination

/-- **Theorem D-A (completeness, Miniscript).** -/
theorem ms_completeness (t : Terminal) (S : List Lock) (h : TSat t S) (hc : Conflict S) :
    msRejects t = true := by
  have := completeness (toPolicy t) S (tsat_to_sat h) hc
  rwa [msRejects, msInfo_eq]

mutual
/-- No `0` (`False`) fragment and every `thresh` has `1 ≤ k ≤ n`. -/
def TWF : Terminal → Prop
  | .false_ => False
  | .alt t | .swap t | .check t | .dupIf t | .verify t | .nonZero t | .zeroNotEqual t => TWF t
  | .andV a b | .andB a b | .orB a b | .orD a b | .orC a b | .orI a b => TWF a ∧ TWF b
  | .andOr a b c => TWF a ∧ TWF b ∧ TWF c
  | .thresh k ts => 1 ≤ k ∧ k ≤ ts.length ∧ TWFList ts
  | _ => True
def TWFList : List Terminal → Prop
  | [] => True
  | t :: ts => TWF t ∧ TWFList ts
end

theorem toPolicyList_length : ∀ ts : List Terminal, (toPolicyList ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [toPolicyList, toPolicyList_length ts]

mutual
theorem twf_wf : ∀ t : Terminal, TWF t → WF (toPolicy t)
  | .false_, h => (nomatch h)
  | .true_, _ | .pkK _, _ | .pkH _, _ | .rawPkH _, _ | .sha256 _, _ | .hash256 _, _
  | .ripemd160 _, _ | .hash160 _, _ | .multi _ _, _ | .sortedMulti _ _, _ | .multiA _ _, _
  | .sortedMultiA _ _, _ | .after _, _ | .older _, _ => trivial
  | .alt t, h | .swap t, h | .check t, h | .dupIf t, h | .verify t, h | .nonZero t, h
  | .zeroNotEqual t, h => twf_wf t h
  | .andV a b, ⟨ha, hb⟩ | .andB a b, ⟨ha, hb⟩ => ⟨twf_wf a ha, twf_wf b hb, trivial⟩
  | .orB a b, ⟨ha, hb⟩ | .orD a b, ⟨ha, hb⟩ | .orC a b, ⟨ha, hb⟩ | .orI a b, ⟨ha, hb⟩ =>
    ⟨List.cons_ne_nil _ _, twf_wf a ha, twf_wf b hb, trivial⟩
  | .andOr a b c, ⟨ha, hb, hc⟩ =>
    ⟨List.cons_ne_nil _ _, ⟨twf_wf a ha, twf_wf b hb, trivial⟩, twf_wf c hc, trivial⟩
  | .thresh k ts, ⟨h1, h2, h3⟩ =>
    ⟨h1, by rw [toPolicyList_length]; exact h2, twfList_wfList ts h3⟩
theorem twfList_wfList : ∀ ts : List Terminal, TWFList ts → WFList (toPolicyList ts)
  | [], _ => trivial
  | t :: ts, ⟨h1, h2⟩ => ⟨twf_wf t h1, twfList_wfList ts h2⟩
end

/-- **Theorem D-B (exactness, Miniscript).** For `False`-free Miniscripts with
    valid thresholds, every rejection is witnessed by a mixing satisfaction. -/
theorem ms_exactness (t : Terminal) (hwf : TWF t) (hr : msRejects t = true) :
    ∃ S, TSat t S ∧ Conflict S := by
  rw [msRejects, msInfo_eq] at hr
  obtain ⟨S, hS, hc⟩ := exactness (toPolicy t) (twf_wf t hwf) hr
  exact ⟨S, sat_to_tsat t hS, hc⟩

theorem ms_rejects_iff (t : Terminal) (hwf : TWF t) :
    msRejects t = true ↔ ∃ S, TSat t S ∧ Conflict S :=
  ⟨ms_exactness t hwf, fun ⟨S, hS, hc⟩ => ms_completeness t S hS hc⟩

end Timelock
