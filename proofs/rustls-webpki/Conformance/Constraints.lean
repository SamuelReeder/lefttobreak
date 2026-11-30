import Conformance.DNS
import Conformance.IP

namespace WebPKI.Constraints

inductive Error where
  | violation | budget | badDer | invalidMask | malformedPresented | malformedConstraint
  | subtreeParse (code : Nat)
  deriving DecidableEq

inductive Name where
  | dns (bytes : DNS.Bytes)
  | ip (bytes : List IP.Byte)
  | directory | uri
  | unsupported (tag : UInt8)

inductive Event where
  | skip | compare (matched : Bool) | fail (error : Error)
  deriving DecidableEq

def event (excluded : Bool) (name : Name) (base : Except Error Name) : Event :=
  match base with
  | .error e => .fail e
  | .ok b =>
    match name, b with
    | .dns p, .dns r =>
      match DNS.check excluded p r with
      | .matched v => .compare v
      | .malformedPresented => .fail .malformedPresented
      | .malformedConstraint => .fail .malformedConstraint
    | .ip p, .ip r =>
      match IP.check p r with
      | .matched v => .compare v
      | .invalidMask => .fail .invalidMask
      | .badDer => .fail .badDer
    | .directory, .directory | .uri, .uri => .compare excluded
    | .unsupported t, .unsupported u => if t == u then .fail .violation else .skip
    | _, _ => .skip

def permitted (hit miss : Bool) (budget : Nat) (events : List Event) : Except Error Nat :=
  match events, budget with
  | [], n => if miss && !hit then .error .violation else .ok n
  | _ :: _, 0 => .error .budget
  | e :: es, n+1 =>
    match e with
    | .skip => permitted hit miss n es
    | .compare true => permitted true miss n es
    | .compare false => permitted hit true n es
    | .fail err => .error err

def excluded (budget : Nat) (events : List Event) : Except Error Nat :=
  match events, budget with
  | [], n => .ok n
  | _ :: _, 0 => .error .budget
  | e :: es, n+1 =>
    match e with
    | .skip | .compare false => excluded n es
    | .compare true => .error .violation
    | .fail err => .error err

def check (name : Name) (p x : List (Except Error Name)) (budget : Nat) : Except Error Nat := do
  let left ← permitted false false budget (p.map (event false name))
  excluded left (x.map (event true name))

private theorem excluded_no_hit (es : List Event) (n left : Nat)
    (success : excluded n es = .ok left) : .compare true ∉ es := by
  induction es generalizing n with
  | nil => simp
  | cons e es ih =>
    cases n with
    | zero => simp [excluded] at success
    | succ n =>
      cases e with
      | skip => simpa using ih n success
      | fail => simp [excluded] at success
      | compare v =>
        cases v <;> simp_all [excluded]
        exact ih n success

private theorem permitted_needs_hit (es : List Event) (n left : Nat) (hit miss : Bool)
    (success : permitted hit miss n es = .ok left)
    (applies : miss = true ∨ ∃ e ∈ es, e ≠ .skip) :
    hit = true ∨ .compare true ∈ es := by
  induction es generalizing n hit miss with
  | nil => cases hit <;> cases miss <;> simp_all [permitted]
  | cons e es ih =>
    cases n with
    | zero => simp [permitted] at success
    | succ n =>
      cases e with
      | fail => simp [permitted] at success
      | compare v =>
        cases v with
        | true => simp
        | false => simpa using ih n hit true success (Or.inl rfl)
      | skip => apply Or.imp_right (List.mem_cons_of_mem _) (ih n hit miss success (by simpa using applies))

theorem excludedDominates (name : Name) (p x : List (Except Error Name)) (budget left : Nat)
    (hit : ∃ b ∈ x, event true name b = .compare true) : check name p x budget ≠ .ok left := by
  intro success
  unfold check at success
  cases h : permitted false false budget (p.map (event false name)) with
  | error => rw [h] at success; contradiction
  | ok n =>
    simp [h] at success
    exact excluded_no_hit _ _ _ success (List.mem_map.mpr hit)

theorem permittedRequiresMatch (name : Name) (p x : List (Except Error Name)) (budget left : Nat)
    (success : check name p x budget = .ok left) (applies : ∃ b ∈ p, event false name b ≠ .skip) :
    ∃ b ∈ p, event false name b = .compare true := by
  unfold check at success
  cases h : permitted false false budget (p.map (event false name)) with
  | error => rw [h] at success; contradiction
  | ok n =>
    obtain ⟨b,hb,ap⟩ := applies
    have := permitted_needs_hit _ _ _ _ _ h (Or.inr ⟨_, List.mem_map_of_mem hb, ap⟩)
    simpa using this

end WebPKI.Constraints
