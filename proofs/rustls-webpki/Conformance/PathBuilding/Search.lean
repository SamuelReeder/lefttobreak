namespace WebPKI.PathBuilding

/-- Error variants, ranks and fatality follow src/error.rs:255–354. Custom EKU
validators can return any variant. Diagnostic payloads are erased. -/
inductive Error where
  | unknownIssuer | distrusted | signature | expired | notYet | invalidValidity
  | emptyEku | requiredEku | pathLen | issuerNotSigner | caAsLeaf | leafAsCa | leafCanSign
  | invalidName | revoked | unknownRevocation | crlExpired | crlNotYet
  | crlSignature | signatureAlgorithmMismatch | nameConstraint | missingDigitalSignature
  | issuerNotCrlSigner | invalidNetworkMask | invalidSerial | invalidCrlNumber | missingCrlNumber
  | unsupportedCrlKeyAlgorithm | unsupportedKeyAlgorithm | unsupportedCrlAlgorithm
  | unsupportedAlgorithm | unsupportedCritical | unsupportedCertVersion | unsupportedCrlVersion
  | deltaCrl | indirectCrl | unsupportedNameType | unsupportedRevocationReason
  | revocationPartitioning | crlIssuingDistributionPoint | malformedDns | malformedConstraint
  | malformedExtensions | trailingData | extensionValue | badDerTime | badDer
  | depth | calls | signatures | examinations | nameComparisons
  deriving DecidableEq, Repr

def Error.rank : Error → Nat
  | .expired | .notYet => 290
  | .invalidName => 280
  | .distrusted | .revoked | .unknownRevocation | .crlExpired | .crlNotYet => 270
  | .signature | .crlSignature => 260
  | .signatureAlgorithmMismatch => 250
  | .emptyEku => 245
  | .requiredEku => 240
  | .nameConstraint => 230
  | .pathLen => 220
  | .issuerNotSigner => 215
  | .caAsLeaf | .leafAsCa => 210
  | .leafCanSign => 205
  | .missingDigitalSignature => 202
  | .issuerNotCrlSigner => 200
  | .invalidValidity => 190
  | .invalidNetworkMask => 180
  | .invalidSerial => 170
  | .invalidCrlNumber | .missingCrlNumber => 160
  | .unsupportedKeyAlgorithm | .unsupportedCrlKeyAlgorithm => 150
  | .unsupportedAlgorithm | .unsupportedCrlAlgorithm => 140
  | .unsupportedCritical | .unsupportedCertVersion => 130
  | .unsupportedCrlVersion => 120
  | .deltaCrl => 110
  | .indirectCrl => 100
  | .unsupportedNameType => 95
  | .unsupportedRevocationReason => 90
  | .revocationPartitioning => 80
  | .crlIssuingDistributionPoint => 70
  | .depth => 61
  | .malformedDns => 60
  | .malformedConstraint => 50
  | .malformedExtensions | .trailingData => 40
  | .extensionValue => 30
  | .badDerTime => 20
  | .badDer => 10
  | .calls | .signatures | .nameComparisons | .examinations | .unknownIssuer => 0

def Error.fatal : Error → Bool
  | .calls | .signatures | .examinations | .nameComparisons => true
  | _ => false

def Error.best (old new : Error) : Error :=
  if new.rank > old.rank then new else old

/-- A successful call charge can precede a failed push (src/verify_cert.rs:183–185,943–950). -/
inductive Work where
  | descend | full | signature | examine
  deriving DecidableEq

/-- Budgeted operations in src/verify_cert.rs:386–461. With no name constraints
there are zero comparisons against the upstream fourth allowance of 250,000. -/
structure Budget where
  calls : Nat := 200000
  signatures : Nat := 100
  examinations : Nat := 500000
  deriving DecidableEq, Repr

def Work.error : Work → Error
  | .descend | .full => .calls
  | .signature => .signatures
  | .examine => .examinations

def Work.available (w : Work) (b : Budget) : Nat :=
  match w with
  | .descend | .full => b.calls
  | .signature => b.signatures
  | .examine => b.examinations

def Work.debit (w : Work) (b : Budget) : Budget :=
  match w with
  | .descend | .full => { b with calls := b.calls - 1 }
  | .signature => { b with signatures := b.signatures - 1 }
  | .examine => { b with examinations := b.examinations - 1 }

/-- Delayed branches keep unvisited candidates unevaluated. The interpreter recurses
structurally on the search, including through the selected continuation. -/
inductive Search (α : Type) where
  | ok (value : α)
  | reject (error : Error)
  | charge (work : Work) (next : Unit → Search α)
  | choice (first second : Unit → Search α)

inductive Outcome (α : Type) where
  | ok (value : α)
  | retry (error : Error)
  | halt (error : Error)
  deriving DecidableEq

def Outcome.ofError (e : Error) : Outcome α :=
  if e.fatal then .halt e else .retry e

structure Run (α : Type) where
  result : Outcome α
  left : Budget
  /-- Chronological trace of operations whose checked subtraction succeeded. -/
  trace : List Work := []

/-- Ordered search and shared remaining budget (src/verify_cert.rs:120–166,898–915).
Only a recoverable failure enters the second branch. Ties preserve the earlier error. -/
def run : Search α → Budget → Run α
  | .ok v, b => ⟨.ok v, b, []⟩
  | .reject e, b => ⟨.ofError e, b, []⟩
  | .charge w next, b =>
    if w.available b = 0 then ⟨.halt w.error, b, []⟩ else
      let r := run (next ()) (w.debit b)
      { r with trace := w :: r.trace }
  | .choice first second, b =>
    let l := run (first ()) b
    match l.result with
    | .retry old =>
      let r := run (second ()) l.left
      let result := match r.result with
        | .retry new => .retry (old.best new)
        | other => other
      ⟨result, r.left, l.trace ++ r.trace⟩
    | _ => l

/-- Two searches with identical checks and charges may report different
recoverable errors at each rejection (src/verify_cert.rs:898–915). -/
inductive SameChecks : Search α → Search α → Prop where
  | ok (v : α) : SameChecks (.ok v) (.ok v)
  | reject {e f} (h : e = f ∨ (e.fatal = false ∧ f.fatal = false)) :
      SameChecks (.reject e) (.reject f)
  | charge (w : Work) {s t} (next : SameChecks (s ()) (t ())) :
      SameChecks (.charge w s) (.charge w t)
  | choice {s t u v} (first : SameChecks (s ()) (t ())) (second : SameChecks (u ()) (v ())) :
      SameChecks (.choice s u) (.choice t v)

/-- Keep the returned value or the fatal error. A recoverable rejection has no payload here. -/
def Outcome.classify : Outcome α → Option (Except Error α)
  | .ok v => some (.ok v)
  | .halt e => some (.error e)
  | .retry _ => none

theorem recoverableErrorsInvariant {s t : Search α} (same : SameChecks s t) (b : Budget) :
    (run s b).left = (run t b).left ∧ (run s b).trace = (run t b).trace ∧
    (run s b).result.classify = (run t b).result.classify := by
  induction same generalizing b with
  | ok => exact ⟨rfl, rfl, rfl⟩
  | reject h =>
    rcases h with rfl | ⟨he, hf⟩
    · exact ⟨rfl, rfl, rfl⟩
    · simp [run, Outcome.ofError, he, hf, Outcome.classify]
  | charge w _ ih =>
    simp only [run]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨hb, ht, hr⟩ := ih (w.debit b)
      exact ⟨hb, congrArg (w :: ·) ht, hr⟩
  | @choice s t u v _ _ ih₁ ih₂ =>
    obtain ⟨hb, ht, hr⟩ := ih₁ b
    simp only [run, hb, ht]
    cases hs : (run (s ()) b).result <;> cases ht₁ : (run (t ()) b).result <;>
      simp [hs, ht₁, Outcome.classify] at hr ⊢ <;> try simp_all
    obtain ⟨hb', ht', hr'⟩ := ih₂ (run (t ()) b).left
    cases hu : (run (u ()) (run (t ()) b).left).result <;>
      cases hv : (run (v ()) (run (t ()) b).left).result <;>
        simp_all [Outcome.classify]

theorem exhaustedStops (w : Work) (b : Budget) (next other : Unit → Search α)
    (h : w.available b = 0) :
    run (.choice (fun _ => .charge w next) other) b = ⟨.halt w.error, b, []⟩ ∧
    w.error.fatal = true := by
  constructor
  · simp [run, h]
  · cases w <;> rfl

/-- Number of actual recursive entries, separately from charged but failed pushes. -/
def entries (ws : List Work) := ws.count .descend

private def callCharges (ws : List Work) := entries ws + ws.count .full

private def Accounts (b : Budget) (r : Run α) : Prop :=
  callCharges r.trace + r.left.calls = b.calls ∧
  r.trace.count .signature + r.left.signatures = b.signatures ∧
  r.trace.count .examine + r.left.examinations = b.examinations

private theorem accounts (s : Search α) (b : Budget) : Accounts b (run s b) := by
  induction s generalizing b with
  | ok | reject => simp [run, Accounts, callCharges, entries]
  | charge w next ih =>
    simp only [run]
    split
    · simp [Accounts, callCharges, entries]
    · rename_i h
      have acc := ih () (w.debit b)
      cases w <;> simp [Accounts, callCharges, entries, Work.available, Work.debit] at acc h ⊢ <;> omega
  | choice first second ih₁ ih₂ =>
    have hl := ih₁ () b
    have hr := ih₂ () (run (first ()) b).left
    simp only [run]
    split <;> try exact hl
    simp only [Accounts, callCharges, entries, List.count_append] at *
    omega

/-- Each charged call either enters recursion or encounters a full path
(src/verify_cert.rs:183–185,943–946). -/
theorem callAccounting (s : Search α) (b : Budget) :
    let r := run s b
    entries r.trace + r.trace.count .full + r.left.calls = b.calls :=
  (accounts s b).1

theorem resourceBounds (s : Search α) (b : Budget) :
    entries (run s b).trace ≤ b.calls ∧
    (run s b).trace.count .signature ≤ b.signatures ∧
    (run s b).trace.count .examine ≤ b.examinations := by
  have := accounts s b
  unfold Accounts callCharges at this
  omega

/-- Budget-independent membership in the search alternatives. -/
def Offers (v : α) : Search α → Prop
  | .ok x => x = v
  | .reject _ => False
  | .charge _ next => Offers v (next ())
  | .choice first second => Offers v (first ()) ∨ Offers v (second ())

theorem runOffers (s : Search α) (b : Budget) (h : (run s b).result = .ok v) : Offers v s := by
  induction s generalizing b with
  | ok => exact Outcome.ok.inj h
  | reject e =>
    simp only [run, Outcome.ofError] at h
    split at h <;> contradiction
  | charge w next ih =>
    simp only [run] at h
    split at h
    · contradiction
    · exact ih () _ h
  | choice first second ih₁ ih₂ =>
    simp only [run] at h
    split at h
    · right
      split at h
      · contradiction
      · exact ih₂ _ _ h
    · exact Or.inl (ih₁ _ _ h)

/-- Dry run retaining only the prefix actually visited by ordered search. Its trace
gives a sufficient budget without charging for alternatives following the first success. -/
structure Plan (α : Type) where
  result : Outcome α
  trace : List Work := []

def plan : Search α → Plan α
  | .ok v => ⟨.ok v, []⟩
  | .reject e => ⟨.ofError e, []⟩
  | .charge w next =>
    let p := plan (next ())
    { p with trace := w :: p.trace }
  | .choice first second =>
    let l := plan (first ())
    match l.result with
    | .retry old =>
      let r := plan (second ())
      ⟨match r.result with
        | .retry new => .retry (old.best new)
        | other => other, l.trace ++ r.trace⟩
    | _ => l

def Covers (b : Budget) (ws : List Work) : Prop :=
  ws.count .descend + ws.count .full ≤ b.calls ∧
  ws.count .signature ≤ b.signatures ∧ ws.count .examine ≤ b.examinations

theorem replay (s : Search α) (b : Budget) (h : Covers b (plan s).trace) :
    (run s b).result = (plan s).result ∧ (run s b).trace = (plan s).trace := by
  induction s generalizing b with
  | ok | reject => exact ⟨rfl, rfl⟩
  | charge w next ih =>
    have step : w.available b ≠ 0 ∧ Covers (w.debit b) (plan (next ())).trace := by
      cases w <;> simp_all [plan, Covers, Work.available, Work.debit] <;> omega
    obtain ⟨hr, ht⟩ := ih () _ step.2
    simp [run, plan, step.1, hr, ht]
  | choice first second ih₁ ih₂ =>
    cases hl : (plan (first ())).result with
    | ok | halt =>
      simp [plan, hl] at h
      obtain ⟨hr, ht⟩ := ih₁ () b h
      simp [run, plan, hr, hl, ht]
    | retry old =>
      simp [plan, hl, Covers, List.count_append] at h
      obtain ⟨hr, ht⟩ := ih₁ () b (by unfold Covers; omega)
      have acc := accounts (first ()) b
      simp only [Accounts, callCharges, entries, ht] at acc
      obtain ⟨hr', ht'⟩ := ih₂ () (run (first ()) b).left (by unfold Covers; omega)
      simp [run, plan, hr, ht, hl, hr', ht']

/-- A fatal rejection from a caller-supplied check can preempt a later success.
The decoded built-in checks below only generate recoverable rejections. -/
theorem planComplete (s : Search α) (hv : Offers v s) :
    (∃ x, (plan s).result = .ok x) ∨ (∃ e, (plan s).result = .halt e) := by
  induction s with
  | ok x => exact Or.inl ⟨x, rfl⟩
  | reject => exact False.elim hv
  | charge w next ih => exact ih () hv
  | choice first second ih₁ ih₂ =>
    cases hl : (plan (first ())).result with
    | ok x => exact Or.inl ⟨x, by simp [plan, hl]⟩
    | halt e => exact Or.inr ⟨e, by simp [plan, hl]⟩
    | retry e =>
      rcases hv with left | right
      · rcases ih₁ () left with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
      · rcases ih₂ () right with ⟨x, h⟩ | ⟨err, h⟩
        · exact Or.inl ⟨x, by simp [plan, hl, h]⟩
        · exact Or.inr ⟨err, by simp [plan, hl, h]⟩

/-- Intrinsic rejections are independent of the resource checks performed by run. -/
def Recoverable : Search α → Prop
  | .ok _ => True
  | .reject e => e.fatal = false
  | .charge _ next => Recoverable (next ())
  | .choice first second => Recoverable (first ()) ∧ Recoverable (second ())

theorem planNoHalt (s : Search α) (safe : Recoverable s) (e : Error) :
    (plan s).result ≠ .halt e := by
  induction s generalizing e with
  | ok => simp [plan]
  | reject err => simp [plan, Outcome.ofError, (show err.fatal = false from safe)]
  | charge _ _ ih => exact ih () safe e
  | choice first second ih₁ ih₂ =>
    obtain ⟨hl, hr⟩ := safe
    cases h : (plan (first ())).result with
    | ok => simp [plan, h]
    | halt err => exact False.elim (ih₁ () hl err h)
    | retry =>
      cases h' : (plan (second ())).result with
      | halt err => exact False.elim (ih₂ () hr err h')
      | ok | retry => simp [plan, h, h']

end WebPKI.PathBuilding
