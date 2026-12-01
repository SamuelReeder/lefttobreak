import Conformance.PathBuilding.Search

namespace WebPKI.PathBuilding

/-- Decoded certificates. Names, SPKIs and purpose OIDs are equality-preserving
identifiers. Absent basic constraints decode to cA=false and no path limit
(src/verify_cert.rs:565–583). Key usage projects bit 5, preserving absence. -/
structure Cert where
  subject : Nat
  spki : Nat
  issuer : Nat
  notBefore : Nat := 0
  notAfter : Nat := 0
  ca : Bool := false
  pathLen : Option UInt8 := none
  keyCertSign : Option Bool := none
  eku : Option (List Nat) := none
  deriving DecidableEq, Repr

structure Anchor where
  subject : Nat
  spki : Nat
  deriving DecidableEq, Repr

inductive Role where
  | issuer | endEntity
  deriving DecidableEq

/-- Built-in Required and RequiredIfPresent policies on decoded OIDs
(src/verify_cert.rs:663–676,707–734). The same validator is used at both roles. -/
def purpose (oid : Nat) (required : Bool) (ids : List Nat) : Option Error :=
  if ids.contains oid || (ids.isEmpty && !required) then none else some .requiredEku

/-- src/verify_cert.rs:525–535. A present empty sequence bypasses the validator. -/
def checkEku (validate : List Nat → Option Error) : Option (List Nat) → Option Error
  | none => validate []
  | some [] => some .emptyEku
  | some (x :: xs) => validate (x :: xs)

/-- src/verify_cert.rs:483–497,504–523,539–557,585–592, in first-error order. -/
def checkProperties (time : Nat) (validate : List Nat → Option Error) (r : Role)
    (below : Nat) (c : Cert) : Option Error :=
  if c.notBefore > c.notAfter then some .invalidValidity
  else if time < c.notBefore then some .notYet
  else if time > c.notAfter then some .expired
  else if r = .endEntity ∧ c.ca then some .caAsLeaf
  else if r = .issuer ∧ !c.ca then some .leafAsCa
  else if r = .issuer ∧ c.pathLen.any (fun n => below > n.toNat) then some .pathLen
  else (checkEku validate c.eku).orElse fun _ =>
    match r, c.keyCertSign with
    | .issuer, some false => some .issuerNotSigner
    | .endEntity, some true => some .leafCanSign
    | _, _ => none

/-- Pointwise decoded meaning of the issuer-independent checks. A leaf's
pathLenConstraint is ignored (src/verify_cert.rs:570–574). -/
def Properties (time : Nat) (validate : List Nat → Option Error) (r : Role)
    (below : Nat) (c : Cert) : Prop :=
  c.notBefore ≤ time ∧ time ≤ c.notAfter ∧ checkEku validate c.eku = none ∧
  match r with
  | .issuer => c.ca = true ∧ (∀ n ∈ c.pathLen, below ≤ n.toNat) ∧ c.keyCertSign ≠ some false
  | .endEntity => c.ca = false ∧ c.keyCertSign ≠ some true

theorem properties_iff (time : Nat) (validate : List Nat → Option Error) (r : Role)
    (below : Nat) (c : Cert) :
    checkProperties time validate r below c = none ↔ Properties time validate r below c := by
  have guard (q : Prop) [Decidable q] (e : Error) (rest : Option Error) :
      (if q then some e else rest) = none ↔ ¬q ∧ rest = none := by split <;> simp_all
  cases r <;> cases hb : c.ca <;> cases hp : c.pathLen <;>
    rcases hk : c.keyCertSign with _ | (_ | _)
  all_goals cases he : checkEku validate c.eku <;>
    simp [checkProperties, Properties, guard, hb, hp, hk, he, Option.orElse, Option.any] <;> omega

/-- Parameters for src/verify_cert.rs:23–32,48–64. The input lists are decoded
and flattened. This lane selects absent revocation, name constraints and path
callbacks. A subject mismatch gives UnknownIssuer. Malformed DER is outside
the decoded pool. Its parse-rejection abstraction is a charged examination
ending immediately in UnknownIssuer. Rust can report parse errors of
ranks 250, 130, 40 or 10 (src/cert.rs:48–97, src/error.rs:255–329).
A failed signature predicate collapses recoverable verification errors to
InvalidSignatureForPublicKey (rank 260). With the same rejected candidates and
charges, these substitutions can change the final recoverable diagnostic.
Success and fatal outcomes are unaffected (recoverableErrorsInvariant). -/
structure Pool where
  intermediates : List Cert
  anchors : List Anchor
  matchesName : Nat → Nat → Bool
  signatureOK : Cert → Nat → Bool
  /-- The empty distrust default is test-only. PathBuilder::new uses the eight
  entries of DISTRUSTED_SPKIS (src/verify_cert.rs:63,1044–1054). -/
  distrusted : Nat → Bool := fun _ => false
  time : Nat := 0
  validate : List Nat → Option Error := purpose 0 false

/-- src/verify_cert.rs:917–931,963–988. Intermediates in this model are stored
head first, in the order used by PathNode.iter() for signature checks. -/
def maxSubCaCount := 6

structure Path where
  leaf : Cert
  issuers : List Cert
  anchor : Anchor
  deriving DecidableEq, Repr

def certs (leaf : Cert) (ms : List Cert) := ms ++ [leaf]
def identity (c : Cert) := (c.subject, c.spki)

private def role : List Cert → Role
  | [] => .endEntity
  | _ :: _ => .issuer

def headCheck (p : Pool) (leaf : Cert) (ms : List Cert) : Option Error :=
  let c := ms.headD leaf
  if p.distrusted c.spki then some .distrusted
  else checkProperties p.time p.validate (role ms) (ms.length - 1) c

/-- src/verify_cert.rs:194–226 and src/signed_data.rs:134–141. Each attempted
certificate signature is charged before consulting the predicate, even on failure. -/
private def checkSigned (p : Pool) (next : Unit → Search Path) (key : Nat) :
    List Cert → Search Path
  | [] => next ()
  | c :: cs => .charge .signature fun _ =>
    if p.signatureOK c key then checkSigned p next c.spki cs else .reject .signature

def Signed (p : Pool) (key : Nat) : List Cert → Prop
  | [] => True
  | c :: cs => p.signatureOK c key = true ∧ Signed p c.spki cs

/-- Left-to-right loop with the preceding phase's best error as the initial
alternative (src/verify_cert.rs:154–166,898–915). -/
private def scan (initial : Unit → Search Path) (f : α → Search Path) :
    List α → Search Path
  | [] => initial ()
  | x :: xs => .choice initial (fun _ => scan (fun _ => f x) f xs)

private def anchors (p : Pool) (leaf : Cert) (ms : List Cert) :=
  scan (fun _ => .reject .unknownIssuer) (fun a =>
    if !p.matchesName (ms.headD leaf).issuer a.subject then .reject .unknownIssuer
    else if p.distrusted a.spki then .reject .distrusted
    else checkSigned p (fun _ => .ok ⟨leaf, ms, a⟩) a.spki (certs leaf ms)) p.anchors

/-- src/verify_cert.rs:164–189 and src/cert.rs:48–53,90–94. Duplicate
identity compares both fields, including those of the original end entity. -/
private def eligible (p : Pool) (leaf : Cert) (ms : List Cert) (c : Cert) : Bool :=
  p.matchesName (ms.headD leaf).issuer c.subject &&
    !(certs leaf ms).any (fun old => identity old == identity c)

/-- src/verify_cert.rs:100–191,943–951. The structural argument is the number of
unused slots in PartialPath. Even at capacity anchors are tried, examinations
are charged, and a matching fresh issuer consumes a call before push fails. -/
def buildInner (p : Pool) (leaf : Cert) (ms : List Cert) (slots : Nat) : Search Path :=
  match headCheck p leaf ms with
  | some e => .reject e
  | none => scan (fun _ => anchors p leaf ms) (fun c => .charge .examine fun _ =>
      if eligible p leaf ms c then
        match slots with
        | 0 => .charge .full fun _ => .reject .depth
        | n+1 => .charge .descend fun _ => buildInner p leaf (c :: ms) n
      else .reject .unknownIssuer) p.intermediates
termination_by structural slots

/-- The initial entry is free (src/verify_cert.rs:88–97). -/
def build (p : Pool) (leaf : Cert) (b : Budget := {}) :=
  run (buildInner p leaf [] maxSubCaCount) b

theorem buildBounds (p : Pool) (leaf : Cert) (b : Budget) :
    let r := build p leaf b
    entries r.trace + r.trace.count .full + r.left.calls = b.calls ∧
    r.trace.count .signature ≤ b.signatures ∧ r.trace.count .examine ≤ b.examinations :=
  ⟨callAccounting _ b, (resourceBounds _ b).2⟩

/-- An independent path witness. Each step names a pool member and its local
conditions. It contains neither a budget nor a search result. -/
inductive Route (p : Pool) (leaf : Cert) : List Cert → Path → Prop where
  | anchor {ms a} (localOK : headCheck p leaf ms = none) (member : a ∈ p.anchors)
      (name : p.matchesName (ms.headD leaf).issuer a.subject = true)
      (trusted : p.distrusted a.spki = false) (signed : Signed p a.spki (certs leaf ms)) :
      Route p leaf ms ⟨leaf, ms, a⟩
  | issuer {ms c path} (localOK : headCheck p leaf ms = none) (member : c ∈ p.intermediates)
      (name : p.matchesName (ms.headD leaf).issuer c.subject = true)
      (fresh : identity c ∉ (certs leaf ms).map identity) (space : ms.length < maxSubCaCount)
      (rest : Route p leaf (c :: ms) path) : Route p leaf ms path

private theorem offersScan (v : Path) (d : Unit → Search Path) (f : α → Search Path) (xs : List α) :
    Offers v (scan d f xs) ↔ Offers v (d ()) ∨ ∃ x ∈ xs, Offers v (f x) := by
  induction xs generalizing d with
  | nil => simp [scan]
  | cons x xs ih => simp [scan, ih, Offers]

private theorem offersSigned (v : Path) (p : Pool) (next : Unit → Search Path) (key : Nat)
    (cs : List Cert) : Offers v (checkSigned p next key cs) ↔ Signed p key cs ∧ Offers v (next ()) := by
  induction cs generalizing key with
  | nil => simp [checkSigned, Signed]
  | cons c cs ih => cases h : p.signatureOK c key <;> simp [checkSigned, Signed, Offers, h, ih]

private theorem offersAnchors (v : Path) (p : Pool) (leaf : Cert) (ms : List Cert) :
    Offers v (anchors p leaf ms) ↔ ∃ a ∈ p.anchors,
      p.matchesName (ms.headD leaf).issuer a.subject = true ∧ p.distrusted a.spki = false ∧
      Signed p a.spki (certs leaf ms) ∧ (⟨leaf, ms, a⟩ : Path) = v := by
  simp only [anchors, offersScan, Offers, false_or]
  apply exists_congr
  intro a
  cases hn : p.matchesName (ms.headD leaf).issuer a.subject <;> cases hd : p.distrusted a.spki <;>
    simp [Offers, offersSigned]

private theorem eligible_iff (p : Pool) (leaf : Cert) (ms : List Cert) (c : Cert) :
    eligible p leaf ms c = true ↔ p.matchesName (ms.headD leaf).issuer c.subject = true ∧
    identity c ∉ (certs leaf ms).map identity := by
  simp [eligible]

theorem offersRoute (p : Pool) (leaf : Cert) (ms : List Cert) (slots : Nat)
    (capacity : ms.length + slots = maxSubCaCount) (v : Path) :
    Offers v (buildInner p leaf ms slots) ↔ Route p leaf ms v := by
  induction slots generalizing ms with
  | zero | succ n ih =>
    rw [buildInner]
    cases h : headCheck p leaf ms with
    | some e =>
      simp only [Offers, false_iff]
      intro route
      cases route <;> simp_all
    | none =>
      simp only [offersScan, offersAnchors, Offers]
      constructor
      · rintro (⟨a, ha, hn, ht, hs, rfl⟩ | ⟨c, hc, offer⟩)
        · exact .anchor h ha hn ht hs
        · split at offer
          · rename_i hel
            obtain ⟨hn, hf⟩ := (eligible_iff ..).mp hel
            first
            | exact False.elim offer
            | exact .issuer h hc hn hf (by omega) ((ih (c :: ms) (by simp; omega)).mp offer)
          · exact False.elim offer
      · intro route
        cases route with
        | anchor _ ha hn ht hs => exact Or.inl ⟨_, ha, hn, ht, hs, rfl⟩
        | @issuer _ c _ _ hc hn hf space rest =>
          first
          | omega
          | exact Or.inr ⟨c, hc, by
              rw [if_pos ((eligible_iff ..).mpr ⟨hn, hf⟩)]
              exact (ih (c :: ms) (by simp; omega)).mpr rest⟩

theorem returnedRoute (p : Pool) (leaf : Cert) (b : Budget) (v : Path)
    (ok : (build p leaf b).result = .ok v) : Route p leaf [] v :=
  (offersRoute p leaf [] maxSubCaCount rfl v).mp (runOffers _ b ok)

private theorem Route.headOK (route : Route p leaf ms v) : headCheck p leaf ms = none := by
  cases route <;> assumption

private theorem headProperties (h : headCheck p leaf ms = none) :
    p.distrusted (ms.headD leaf).spki = false ∧
    Properties p.time p.validate (role ms) (ms.length - 1) (ms.headD leaf) := by
  simp only [headCheck] at h
  split at h
  · contradiction
  · exact ⟨Bool.eq_false_iff.mpr ‹¬ _›, (properties_iff ..).mp h⟩

/-- Splitting above and below the intermediate exposes the exact subordinate
CA count used at that issuer (src/verify_cert.rs:178–185,585–592). -/
def IssuersChecked (p : Pool) (ms : List Cert) : Prop :=
  ∀ above c below, ms = above ++ c :: below →
    c ∈ p.intermediates ∧ Properties p.time p.validate .issuer below.length c

/-- Issuer-to-subject checks in signature-check order, starting at the anchor
(src/verify_cert.rs:121–125 and src/cert.rs:90–95). -/
def NameChain (matchesName : Nat → Nat → Bool) (subject : Nat) : List Cert → Prop
  | [] => True
  | c :: cs => matchesName c.issuer subject = true ∧ NameChain matchesName c.subject cs

structure Validated (p : Pool) (leaf : Cert) (v : Path) : Prop where
  endEntity : v.leaf = leaf
  depth : v.issuers.length ≤ maxSubCaCount
  noLoops : ((certs v.leaf v.issuers).map identity).Nodup
  leafChecked : Properties p.time p.validate .endEntity 0 v.leaf
  issuersChecked : IssuersChecked p v.issuers
  trustAnchor : v.anchor ∈ p.anchors
  signatures : Signed p v.anchor.spki (certs v.leaf v.issuers)
  names : NameChain p.matchesName v.anchor.subject (certs v.leaf v.issuers)
  allowedKeys : ∀ key ∈ v.anchor.spki :: (certs v.leaf v.issuers).map Cert.spki, p.distrusted key = false

private theorem routeValidated (route : Route p leaf ms v)
    (depth : ms.length ≤ maxSubCaCount) (unique : ((certs leaf ms).map identity).Nodup)
    (endEntity : Properties p.time p.validate .endEntity 0 leaf)
    (checked : IssuersChecked p ms)
    (names : ∀ subject, p.matchesName (ms.headD leaf).issuer subject = true →
      NameChain p.matchesName subject (certs leaf ms))
    (keys : ∀ key ∈ (certs leaf ms).map Cert.spki, p.distrusted key = false) : Validated p leaf v := by
  induction route with
  | anchor _ ha name trusted hs =>
    exact ⟨rfl, depth, unique, endEntity, checked, ha, hs, names _ name,
      List.forall_mem_cons.mpr ⟨trusted, keys⟩⟩
  | @issuer ms c _ _ hc name fresh space rest ih =>
    obtain ⟨trusted, properties⟩ := headProperties rest.headOK
    apply ih (by simp; omega) (List.nodup_cons.mpr ⟨fresh, unique⟩)
    · intro above issuer below splitPath
      cases above with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj splitPath
        exact ⟨hc, by simpa [role] using properties⟩
      | cons a as => exact checked as issuer below (List.cons.inj splitPath).2
    · exact fun _ parent => ⟨parent, names _ name⟩
    · exact List.forall_mem_cons.mpr ⟨trusted, keys⟩

theorem returnedPath (p : Pool) (leaf : Cert) (b : Budget) (v : Path)
    (ok : (build p leaf b).result = .ok v) : Validated p leaf v := by
  have route := returnedRoute p leaf b v ok
  obtain ⟨trusted, properties⟩ := headProperties route.headOK
  apply routeValidated route (by decide) (by simp [certs]) properties
  · intro above c below h
    simp at h
  · exact fun _ name => ⟨name, trivial⟩
  · simpa [certs] using trusted

/-- With enough credit for the ordered search, a route guarantees success or
an explicit fatal error supplied by a check, even for a custom EKU validator. -/
theorem completeOrFatal (p : Pool) (leaf : Cert) (b : Budget) (witness : Route p leaf [] v)
    (budget : Covers b (plan (buildInner p leaf [] maxSubCaCount)).trace) :
    (∃ path, (build p leaf b).result = .ok path) ∨ (∃ e, (build p leaf b).result = .halt e) := by
  unfold build
  rw [(replay _ b budget).1]
  exact planComplete _ ((offersRoute p leaf [] _ rfl v).mpr witness)

def ValidatorRecoverable (validate : List Nat → Option Error) : Prop :=
  ∀ ids e, validate ids = some e → e.fatal = false

theorem purposeRecoverable (oid : Nat) (required : Bool) :
    ValidatorRecoverable (purpose oid required) := by
  intro ids e h
  unfold purpose at h
  split at h <;> cases h
  rfl

private theorem headRecoverable (policy : ValidatorRecoverable p.validate)
    (h : headCheck p leaf ms = some e) : e.fatal = false := by
  cases he : checkEku p.validate (ms.headD leaf).eku with
  | none =>
    simp only [headCheck, checkProperties, he, Option.orElse] at h
    repeat first | split at h | contradiction | (cases h; rfl)
  | some err =>
    have heku : err.fatal = false := by
      unfold checkEku at he
      split at he
      · exact policy _ _ he
      · cases he; rfl
      · exact policy _ _ he
    simp only [headCheck, checkProperties, he, Option.orElse] at h
    repeat first | split at h | (cases h; first | rfl | exact heku)

private theorem scanRecoverable (d : Unit → Search Path) (f : α → Search Path) (xs : List α)
    (hd : Recoverable (d ())) (hf : ∀ x, Recoverable (f x)) : Recoverable (scan d f xs) := by
  induction xs generalizing d with
  | nil => exact hd
  | cons x xs ih => exact ⟨hd, ih _ (hf x)⟩

private theorem signedRecoverable (p : Pool) (v : Path) (key : Nat) (cs : List Cert) :
    Recoverable (checkSigned p (fun _ => .ok v) key cs) := by
  induction cs generalizing key with
  | nil => trivial
  | cons c cs ih =>
    simp only [checkSigned, Recoverable]
    split
    · exact ih _
    · rfl

private theorem buildRecoverable (p : Pool) (policy : ValidatorRecoverable p.validate)
    (leaf : Cert) (ms : List Cert) (slots : Nat) : Recoverable (buildInner p leaf ms slots) := by
  induction slots generalizing ms with
  | zero | succ n ih =>
    rw [buildInner]
    split
    · exact headRecoverable policy (by assumption)
    · apply scanRecoverable
      · unfold anchors
        apply scanRecoverable
        · rfl
        · intro a
          split
          · rfl
          · split
            · rfl
            · apply signedRecoverable
      · intro c
        simp only [Recoverable]
        split
        · first | rfl | exact ih _
        · rfl

/-- Sufficient credit includes earlier unsuccessful branches. Both built-in policies
satisfy the validator premise for every OID; other recoverable validators work too. -/
theorem complete (p : Pool) (leaf : Cert) (b : Budget) (witness : Route p leaf [] v)
    (policy : ValidatorRecoverable p.validate)
    (budget : Covers b (plan (buildInner p leaf [] maxSubCaCount)).trace) :
    ∃ path, (build p leaf b).result = .ok path := by
  rcases completeOrFatal p leaf b witness budget with ok | ⟨e, halt⟩
  · exact ok
  · rw [build, (replay _ b budget).1] at halt
    exact False.elim (planNoHalt _ (buildRecoverable p policy leaf [] _) e halt)

/-- Rust's byte-equality checks and SPKI-list membership on equality-preserving
identifiers (src/cert.rs:90–95 and src/verify_cert.rs:63,107–112,121–132).
The list parameter can be the eight upstream entries or any replacement list. -/
theorem rustConfiguration (p : Pool) (blocked : List Nat) (leaf : Cert) (b : Budget := {}) :
    let rust := { p with matchesName := (· == ·), distrusted := blocked.contains }
    let r := build rust leaf b
    (∀ v, r.result = .ok v → Validated rust leaf v) ∧
    (entries r.trace + r.trace.count .full + r.left.calls = b.calls ∧ r.trace.count .signature ≤ b.signatures ∧
      r.trace.count .examine ≤ b.examinations) ∧
    (∀ v, Route rust leaf [] v → ValidatorRecoverable p.validate →
      Covers b (plan (buildInner rust leaf [] maxSubCaCount)).trace → ∃ path, r.result = .ok path) :=
  ⟨returnedPath _ leaf b, buildBounds _ leaf b, fun _ => complete _ leaf b⟩

private def node (n : Nat) : Cert :=
  { subject := n, spki := n, issuer := n+1, ca := n != 0 }

private def linear (n : Nat) : Pool where
  intermediates := (List.range n).map fun i => node (i+1)
  anchors := [⟨n+1, n+1⟩]
  matchesName := (· == ·)
  signatureOK := fun c key => c.issuer == key

/-- src/verify_cert.rs:94,183–185. One actual entry with zero call allowance. -/
theorem initialCallFree :
    let b : Budget := { calls := 0 }
    let r := build (linear 0) (node 0) b
    r.result = .ok ⟨node 0, [], ⟨1, 1⟩⟩ ∧ 1 + entries r.trace > b.calls := by decide

/-- src/verify_cert.rs:121–136,170–176. A trust anchor is a name and key
outside the certificate list; extending the uniqueness claim to it is false. -/
theorem anchorCanShareIdentity :
    let leaf := { node 0 with issuer := 0 }
    let a : Anchor := ⟨0, 0⟩
    (build { linear 0 with anchors := [a] } leaf).result = .ok ⟨leaf, [], a⟩ ∧
      identity leaf = (a.subject, a.spki) := by decide

private def fatalPolicy : Pool :=
  { linear 1 with
    intermediates := [{ node 1 with eku := some [9] }, node 1]
    validate := fun ids => if ids == [9] then some .calls else none }

private def secondPath : Path := ⟨node 0, [node 1], ⟨2, 2⟩⟩

/-- src/verify_cert.rs:116,165–190,737–745 and src/error.rs:332–354. An EKU
validator can itself return a fatal error. A later valid route then goes unused
even if the global counters cover every operation the search requests. -/
theorem fatalValidatorCounterexample :
    Route fatalPolicy (node 0) [] secondPath ∧
    ∀ b, Covers b (plan (buildInner fatalPolicy (node 0) [] maxSubCaCount)).trace →
      (build fatalPolicy (node 0) b).result = .halt .calls := by
  constructor
  · apply Route.issuer (c := node 1) rfl (by decide) rfl (by decide) (by decide)
    exact .anchor rfl (by decide) rfl rfl ⟨rfl, rfl, trivial⟩
  · intro b cover
    rw [build, (replay _ b cover).1]
    rfl

/-- In pool order the earlier matching anchor costs a check even when its key is wrong
(src/verify_cert.rs:120–136,194–207). One signature covers the direct valid
path but does not cover this search. -/
theorem pathOnlyBudgetInsufficient :
    let a : Anchor := ⟨1, 1⟩
    let p := { linear 0 with anchors := [⟨1, 8⟩, a] }
    let leaf := node 0
    Route p leaf [] ⟨leaf, [], a⟩ ∧
      (build p leaf { signatures := 1 }).result = .halt .signatures ∧
      (build p leaf { signatures := 2 }).result = .ok ⟨leaf, [], a⟩ := by
  dsimp only
  exact ⟨.anchor rfl (by decide) rfl rfl ⟨rfl, trivial⟩, rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- Small instances of src/verify_cert.rs:1100–1123,1133–1180 and the KU
branches at 490–495,515–520. The seventh matched issuer is charged before
capacity failure. That failure is recoverable. -/
theorem regressionChecks :
    checkEku (purpose 1 true) none = some .requiredEku ∧
    checkEku (purpose 1 false) (some []) = some .emptyEku ∧
    checkEku (purpose 1 false) none = none ∧
    checkEku (purpose 1 true) (some [3, 1]) = none ∧
    checkProperties 0 (purpose 1 false) .issuer 0 { node 1 with keyCertSign := some false } =
      some .issuerNotSigner ∧
    checkProperties 0 (purpose 1 false) .endEntity 0 { node 0 with keyCertSign := some true } =
      some .leafCanSign ∧
    checkProperties 0 (purpose 1 false) .issuer 1 { node 1 with pathLen := some 0 } =
      some .pathLen ∧
    (build (linear 6) (node 0)).result =
      .ok ⟨node 0, (linear 6).intermediates.reverse, ⟨7, 7⟩⟩ ∧
    (build (linear 7) (node 0)).result = .retry .depth ∧
    (build (linear 7) (node 0) { calls := 6 }).result = .halt .calls ∧
    (build (linear 1) (node 0) { examinations := 0 }).result = .halt .examinations ∧
    Error.best .notYet .expired = .notYet ∧ Error.best .depth .pathLen = .pathLen := by decide

end WebPKI.PathBuilding
