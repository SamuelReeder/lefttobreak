import Std

namespace WebPKI.DNS

abbrev Bytes := List UInt8

def fold (b : UInt8) : UInt8 := if 65 ≤ b && b ≤ 90 then b + 32 else b

def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

-- Input to the grammar and alignment functions is already ASCII-folded.
def labelOK (s : Bytes) : Bool :=
  !s.isEmpty && s.length ≤ 63 && s.head? != some 45 && s.getLast? != some 45 &&
    s.all (fun b => digit b || (97 ≤ b && b ≤ 122) || b == 95 || b == 45)

def valid (constraint : Bool) (s : Bytes) : Bool := Id.run do
  if s.length > 253 then return false
  if constraint && s.isEmpty then return true
  let wild := !constraint && s.head? == some 42
  if wild && s[1]? != some 46 then return false
  let body := if wild then s.drop 2
              else if constraint && s.head? == some 46 then s.drop 1 else s
  let labels := body.splitOn 46
  return labels.all labelOK && !(labels.getLast?.getD []).all digit &&
    (!wild || labels.length ≥ 2)

inductive Result where
  | matched (value : Bool)
  | malformedPresented
  | malformedConstraint
  deriving DecidableEq

def aligned (excluded : Bool) (p r : Bytes) : Bool :=
  if excluded && p.head? == some 42 then
    r.head? != some 46 && p.tail == r.dropWhile (· != 46)
  else p == r

def matchFolded (excluded : Bool) (p r : Bytes) : Bool := Id.run do
  if p.length > r.length then
    if r.isEmpty then return true
    let d := p.length - r.length
    if r.head? != some 46 && p[d-1]? != some 46 then return false
    return aligned excluded (p.drop d) r
  return aligned excluded p r

def check (excluded : Bool) (name base : Bytes) : Result :=
  let p := name.map fold
  let r := base.map fold
  if !valid false p then .malformedPresented
  else if !valid true r then .malformedConstraint
  else .matched (matchFolded excluded p r)

theorem foldEquivalence (ex : Bool) (p p' r r' : Bytes)
    (hp : p.map fold = p'.map fold) (hr : r.map fold = r'.map fold) :
    check ex p r = check ex p' r' := by simp only [check, hp, hr]

theorem literalComparison (p r : Bytes) (ex : Bool) (literal : p.head? ≠ some 42) :
    aligned ex p r = true ↔ p = r := by simp [aligned, literal]

theorem asciiCase (a b : UInt8) :
    fold a = fold b ↔ a = b ∨
      (65 ≤ a.toNat ∧ a.toNat ≤ 90 ∧ a.toNat + 32 = b.toNat) ∨
      (65 ≤ b.toNat ∧ b.toNat ≤ 90 ∧ b.toNat + 32 = a.toNat) := by
  simp only [fold, Bool.and_eq_true, decide_eq_true_eq]
  rw [← UInt8.toNat_inj]
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
  repeat' split
  all_goals simp only [UInt8.toNat_add, UInt8.reduceToNat, ← UInt8.toNat_inj]
  all_goals omega

theorem equalLengthLiteral (ex : Bool) (p r : Bytes) (len : p.length = r.length)
    (vp : valid false (p.map fold) = true) (vr : valid true (r.map fold) = true)
    (literal : (p.map fold).head? ≠ some 42) :
    check ex p r = .matched true ↔ p.map fold = r.map fold := by
  simp [check, vp, vr, matchFolded, len, literalComparison _ _ ex literal]

private theorem fold_dot : ∀ b : UInt8, fold b = 46 ↔ b = 46 := by
  rintro ⟨v⟩
  exact (by decide : ∀ w : BitVec 8, fold ⟨w⟩ = 46 ↔ (⟨w⟩ : UInt8) = 46) v

private theorem map_dot (b : Option UInt8) : b.map fold = some 46 ↔ b = some 46 := by
  cases b with
  | none => simp
  | some b => simp [fold_dot]

private theorem successful (ex : Bool) (p r : Bytes) (hit : check ex p r = .matched true) :
    matchFolded ex (p.map fold) (r.map fold) = true := by
  simp only [check] at hit
  split at hit <;> try contradiction
  split at hit <;> simp_all

theorem labelBoundary (ex : Bool) (p r : Bytes) (longer : r.length < p.length)
    (nonempty : r ≠ []) (plain : r.head? ≠ some 46) (hit : check ex p r = .matched true) :
    p[p.length - r.length - 1]? = some 46 := by
  apply Classical.byContradiction
  intro missing
  have a : (r.map fold).head? ≠ some 46 := by
    rw [List.head?_map]
    exact mt (map_dot _).mp plain
  have b : (p.map fold)[p.length - r.length - 1]? ≠ some 46 := by
    rw [List.getElem?_map]
    exact mt (map_dot _).mp missing
  have matched := successful _ _ _ hit
  simp at a b
  simp [matchFolded, longer, nonempty] at matched
  rw [if_pos ⟨a,b⟩] at matched
  contradiction

theorem dottedSuffix (ex : Bool) (p r : Bytes) (longer : r.length < p.length)
    (dot : r.head? = some 46) (hit : check ex p r = .matched true) :
    (p.map fold).drop (p.length - r.length) = r.map fold := by
  have dotted : (r.map fold).head? = some 46 := by
    rw [List.head?_map]
    exact (map_dot _).mpr dot
  have nonempty : r ≠ [] := by intro eq; simp [eq] at dot
  have matched := successful _ _ _ hit
  simp only [matchFolded, List.length_map, longer, ↓reduceIte] at matched
  have takeSuffix : aligned ex ((p.map fold).drop (p.length - r.length)) (r.map fold) = true := by
    simpa [nonempty, dotted, -List.head?_map] using matched
  unfold aligned at takeSuffix
  split at takeSuffix
  · simp [dotted, -List.head?_map] at takeSuffix
  · exact beq_iff_eq.mp takeSuffix

def ascii (s : String) : Bytes := s.toUTF8.data.toList

theorem examples : ∀ ex : Bool,
    check ex (ascii "evil-example.com") (ascii "example.com") = .matched false ∧
    check ex (ascii "evil-example.com") (ascii ".example.com") = .matched false ∧
    check ex (ascii "www.EXAMPLE.com") (ascii "eXample.COM") = .matched true ∧
    check ex (ascii "example.com") (ascii ".example.com") = .matched false ∧
    check ex (ascii "example.com.") (ascii "example.com") = .malformedPresented ∧
    check ex (ascii "example.com") (ascii "example.com.") = .malformedConstraint ∧
    check ex (ascii "*.b.c") (ascii "b.c") = .matched true ∧
    check ex (ascii "*.b.c") (ascii "a.b.c") = .matched ex ∧
    check ex (ascii "*.b.c") (ascii "a.d.b.c") = .matched false ∧
    check ex (ascii "a*.b.c") [] = .malformedPresented ∧
    check ex (ascii "_") (ascii "_") = .matched true := by decide

end WebPKI.DNS
