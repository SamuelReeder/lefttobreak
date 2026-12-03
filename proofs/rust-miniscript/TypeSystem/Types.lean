/-
Faithful transcription of rust-miniscript's type rules at
adf262b349c2837d6e3368c3e057568710c442c8:

* `src/miniscript/types/correctness.rs` (`Base`, `Input`, `Correctness` and its constructors)
* `src/miniscript/types/malleability.rs` (`Dissat`, `Malleability` and its constructors)
* `src/miniscript/types/mod.rs` (`Type`, `Type::type_check`)

`Result<_, ErrorKind>` becomes `Option`. Rust `match` arms are first-match, as are Lean's.
-/
namespace TypeSystem

/-- `correctness.rs::Base`. -/
inductive Base | B | K | V | W
  deriving DecidableEq, Repr

/-- `correctness.rs::Input`: z = `zero`, o = `one`, on = `oneNonZero`, n = `anyNonZero`. -/
inductive Input | zero | one | any | oneNonZero | anyNonZero
  deriving DecidableEq, Repr

/-- `correctness.rs::Correctness` (d = `dissatisfiable`, u = `unit`). -/
structure Correctness where
  base : Base
  input : Input
  dissatisfiable : Bool
  unit : Bool
  deriving DecidableEq, Repr

namespace Correctness

def TRUE : Correctness := ⟨.B, .zero, false, true⟩
def FALSE : Correctness := ⟨.B, .zero, true, true⟩
def pkK : Correctness := ⟨.K, .oneNonZero, true, true⟩
def pkH : Correctness := ⟨.K, .anyNonZero, true, true⟩
def multi : Correctness := ⟨.B, .anyNonZero, true, true⟩
def multiA : Correctness := ⟨.B, .any, true, true⟩
def hash : Correctness := ⟨.B, .oneNonZero, true, true⟩
def time : Correctness := ⟨.B, .zero, false, false⟩

def castAlt (x : Correctness) : Option Correctness :=
  match x.base with
  | .B => some ⟨.W, .any, x.dissatisfiable, x.unit⟩
  | _ => none

def castSwap (x : Correctness) : Option Correctness :=
  match x.base with
  | .B =>
    match x.input with
    | .one | .oneNonZero => some ⟨.W, .any, x.dissatisfiable, x.unit⟩
    | _ => none
  | _ => none

def castCheck (x : Correctness) : Option Correctness :=
  match x.base with
  | .K => some ⟨.B, x.input, x.dissatisfiable, true⟩
  | _ => none

def castDupIf (x : Correctness) : Option Correctness :=
  match x.base with
  | .V =>
    match x.input with
    | .zero => some ⟨.B, .oneNonZero, true, false⟩
    | _ => none
  | _ => none

def castVerify (x : Correctness) : Option Correctness :=
  match x.base with
  | .B => some ⟨.V, x.input, false, false⟩
  | _ => none

def castNonZero (x : Correctness) : Option Correctness :=
  if x.input ≠ .oneNonZero ∧ x.input ≠ .anyNonZero then none else
  match x.base with
  | .B => some ⟨.B, x.input, true, x.unit⟩
  | _ => none

def castZeroNotEqual (x : Correctness) : Option Correctness :=
  match x.base with
  | .B => some ⟨.B, x.input, x.dissatisfiable, true⟩
  | _ => none

def castTrue (x : Correctness) : Option Correctness :=
  match x.base with
  | .V => some ⟨.B, x.input, false, true⟩
  | _ => none

def castOrIFalse (x : Correctness) : Option Correctness :=
  match x.base with
  | .B => some ⟨.B, (match x.input with | .zero => .one | _ => .any), true, x.unit⟩
  | _ => none

/-- The `input` table shared verbatim by `and_b` and `and_v`. -/
def andInput : Input → Input → Input
  | .zero, .zero => .zero
  | .zero, .one => .one
  | .one, .zero => .one
  | .zero, .oneNonZero => .oneNonZero
  | .oneNonZero, .zero => .oneNonZero
  | .oneNonZero, _ => .anyNonZero
  | .anyNonZero, _ => .anyNonZero
  | .zero, .anyNonZero => .anyNonZero
  | _, _ => .any

def andB (l r : Correctness) : Option Correctness :=
  match l.base, r.base with
  | .B, .W => some ⟨.B, andInput l.input r.input, l.dissatisfiable && r.dissatisfiable, true⟩
  | _, _ => none

def andV (l r : Correctness) : Option Correctness :=
  let b : Option Base :=
    match l.base, r.base with
    | .V, .B => some .B
    | .V, .K => some .K
    | .V, .V => some .V
    | _, _ => none
  b.map fun b => ⟨b, andInput l.input r.input, false, r.unit⟩

def orBInput : Input → Input → Input
  | .zero, .zero => .zero
  | .zero, .one => .one
  | .one, .zero => .one
  | .zero, .oneNonZero => .one
  | .oneNonZero, .zero => .one
  | _, _ => .any

def orB (l r : Correctness) : Option Correctness :=
  if !l.dissatisfiable then none else
  if !r.dissatisfiable then none else
  match l.base, r.base with
  | .B, .W => some ⟨.B, orBInput l.input r.input, true, true⟩
  | _, _ => none

/-- The `input` table shared verbatim by `or_d` and `or_c`. -/
def orDInput : Input → Input → Input
  | .zero, .zero => .zero
  | .one, .zero => .one
  | .oneNonZero, .zero => .one
  | _, _ => .any

def orD (l r : Correctness) : Option Correctness :=
  if !l.dissatisfiable then none else
  if !l.unit then none else
  match l.base, r.base with
  | .B, .B => some ⟨.B, orDInput l.input r.input, r.dissatisfiable, r.unit⟩
  | _, _ => none

def orC (l r : Correctness) : Option Correctness :=
  if !l.dissatisfiable then none else
  if !l.unit then none else
  match l.base, r.base with
  | .B, .V => some ⟨.V, orDInput l.input r.input, false, false⟩
  | _, _ => none

def orI (l r : Correctness) : Option Correctness :=
  let b : Option Base :=
    match l.base, r.base with
    | .B, .B => some .B
    | .V, .V => some .V
    | .K, .K => some .K
    | _, _ => none
  b.map fun b =>
    ⟨b, (match l.input, r.input with | .zero, .zero => .one | _, _ => .any),
      l.dissatisfiable || r.dissatisfiable, l.unit && r.unit⟩

def andOrInput : Input → Input → Input → Input
  | .zero, .zero, .zero => .zero
  | .zero, .one, .one => .one
  | .zero, .one, .oneNonZero => .one
  | .zero, .oneNonZero, .one => .one
  | .zero, .oneNonZero, .oneNonZero => .one
  | .one, .zero, .zero => .one
  | .oneNonZero, .zero, .zero => .one
  | _, _, _ => .any

def andOr (a b c : Correctness) : Option Correctness :=
  if !a.dissatisfiable then none else
  if !a.unit then none else
  let bs : Option Base :=
    match a.base, b.base, c.base with
    | .B, .B, .B => some .B
    | .B, .K, .K => some .K
    | .B, .V, .V => some .V
    | _, _, _ => none
  bs.map fun bs => ⟨bs, andOrInput a.input b.input c.input, c.dissatisfiable, b.unit && c.unit⟩

/-- `num_args` contribution of one `thresh` child. -/
def argCount (x : Correctness) : Nat :=
  match x.input with
  | .zero => 0
  | .one | .oneNonZero => 1
  | .any | .anyNonZero => 2

/-- Per-child checks of `Correctness::threshold` (`i == 0` must be `B`, others `W`; `u`; `d`). -/
def threshChildOk (first : Bool) (x : Correctness) : Bool :=
  (if first then x.base == .B else x.base == .W) && x.unit && x.dissatisfiable

def threshold (_k : Nat) (subs : List Correctness) : Option Correctness :=
  let ok := (subs.zipIdx.all fun (x, i) => threshChildOk (i == 0) x)
  if !ok then none else
  let numArgs := (subs.map argCount).sum
  some ⟨.B, (match numArgs with | 0 => .zero | 1 => .one | _ => .any), true, true⟩

end Correctness

/-- `malleability.rs::Dissat`: `none` = f, `unique` = e. -/
inductive Dissat | none | unique | unknown
  deriving DecidableEq, Repr

/-- `malleability.rs::Malleability` (the refactored enum of commit 7d10760). -/
inductive Malleability
  | malleable
  | nonMalleable (dissat : Dissat) (signed : Bool)
  deriving DecidableEq, Repr

namespace Malleability

def TRUE : Malleability := .nonMalleable .none false
def FALSE : Malleability := .nonMalleable .unique true
def pkK : Malleability := .nonMalleable .unique true
def pkH : Malleability := .nonMalleable .unique true
def multi : Malleability := .nonMalleable .unique true
def multiA : Malleability := .nonMalleable .unique true
def hash : Malleability := .nonMalleable .unknown false
def time : Malleability := .nonMalleable .none false

def withDissat (x : Malleability) (d : Dissat) : Malleability :=
  match x with
  | .malleable => .malleable
  | .nonMalleable _ s => .nonMalleable d s

def castDissatIfForced (x : Malleability) : Malleability :=
  match x with
  | .malleable => .malleable
  | .nonMalleable d s => .nonMalleable (if d = .none then .unique else .unknown) s

def castAlt (x : Malleability) : Malleability := x
def castSwap (x : Malleability) : Malleability := x
def castCheck (x : Malleability) : Malleability := x
def castDupIf (x : Malleability) : Malleability := x.castDissatIfForced
def castVerify (x : Malleability) : Malleability := x.withDissat .none
def castNonZero (x : Malleability) : Malleability := x.castDissatIfForced
def castZeroNotEqual (x : Malleability) : Malleability := x
def castTrue (x : Malleability) : Malleability := x.withDissat .none
def castOrIFalse (x : Malleability) : Malleability := x.castDissatIfForced

/-- The guarded `match` of `Malleability::and_b`; a failed `if` guard falls through to the next arm. -/
def andBDissat (ld rd : Dissat) (ls rs : Bool) : Dissat :=
  if ld = .none ∧ rd = .none then .none
  else if ld = .none ∧ ls then .none
  else if rd = .none ∧ rs then .none
  else if ld = .unique ∧ rd = .unique then (if ls && rs then .unique else .unknown)
  else .unknown

def andB (l r : Malleability) : Malleability :=
  match l, r with
  | .nonMalleable ld ls, .nonMalleable rd rs => .nonMalleable (andBDissat ld rd ls rs) (ls || rs)
  | _, _ => .malleable

def andV (l r : Malleability) : Malleability :=
  match l, r with
  | .nonMalleable _ ls, .nonMalleable rd rs =>
    .nonMalleable
      (match ls, rd with
       | _, .none => .none
       | true, _ => .none
       | _, _ => .unknown)
      (ls || rs)
  | _, _ => .malleable

def orB (l r : Malleability) : Malleability :=
  match l, r with
  | .nonMalleable ld ls, .nonMalleable rd rs =>
    if ld ≠ .unique ∨ rd ≠ .unique ∨ !(ls || rs) then .malleable
    else .nonMalleable .unique (ls && rs)
  | _, _ => .malleable

def orD (l r : Malleability) : Malleability :=
  match l, r with
  | .nonMalleable ld ls, .nonMalleable rd rs =>
    if ld ≠ .unique ∨ !(ls || rs) then .malleable
    else .nonMalleable rd (ls && rs)
  | _, _ => .malleable

def orC (l r : Malleability) : Malleability :=
  match l, r with
  | .nonMalleable ld ls, .nonMalleable _ rs =>
    if ld ≠ .unique ∨ !(ls || rs) then .malleable
    else .nonMalleable .none (ls && rs)
  | _, _ => .malleable

def orI (l r : Malleability) : Malleability :=
  match l, r with
  | .nonMalleable ld ls, .nonMalleable rd rs =>
    if !(ls || rs) then .malleable
    else .nonMalleable
      (match ld, rd with
       | .none, .none => .none
       | .unique, .none => .unique
       | .none, .unique => .unique
       | _, _ => .unknown)
      (ls && rs)
  | _, _ => .malleable

def andOr (a b c : Malleability) : Malleability :=
  match a, b, c with
  | .nonMalleable ad as_, .nonMalleable bd bs, .nonMalleable cd cs =>
    if ad ≠ .unique ∨ !(as_ || bs || cs) then .malleable
    else .nonMalleable
      (match as_, bd, cd with
       | _, .none, .unique => .unique
       | true, _, .unique => .unique
       | _, .none, .none => .none
       | true, _, .none => .none
       | _, _, _ => .unknown)
      ((as_ || bs) && cs)
  | _, _, _ => .malleable

/-- `Malleability::threshold`: the loop returns `Malleable` on the first malleable child. -/
def threshold (k : Nat) (subs : List Malleability) : Malleability :=
  let n := subs.length
  let step : Option (Nat × Bool) → Malleability → Option (Nat × Bool)
    | none, _ => none
    | some _, .malleable => none
    | some (c, u), .nonMalleable d s => some (c + (if s then 1 else 0), u && d == .unique)
  match subs.foldl step (some (0, true)) with
  | none => .malleable
  | some (signedCount, allUnique) =>
    if !allUnique || signedCount < n - k then .malleable
    else .nonMalleable (if signedCount == n then .unique else .unknown) (signedCount > n - k)

end Malleability

/-- `types/mod.rs::Type`. -/
structure Ty where
  corr : Correctness
  mall : Malleability
  deriving DecidableEq, Repr

namespace Ty

def TRUE : Ty := ⟨.TRUE, .TRUE⟩
def FALSE : Ty := ⟨.FALSE, .FALSE⟩
def pkK : Ty := ⟨.pkK, .pkK⟩
def pkH : Ty := ⟨.pkH, .pkH⟩
def multi : Ty := ⟨.multi, .multi⟩
def multiA : Ty := ⟨.multiA, .multiA⟩
def hash : Ty := ⟨.hash, .hash⟩
def time : Ty := ⟨.time, .time⟩

def lift1 (c : Correctness → Option Correctness) (m : Malleability → Malleability) (x : Ty) :
    Option Ty :=
  (c x.corr).map fun c' => ⟨c', m x.mall⟩

def castAlt := lift1 Correctness.castAlt Malleability.castAlt
def castSwap := lift1 Correctness.castSwap Malleability.castSwap
def castCheck := lift1 Correctness.castCheck Malleability.castCheck
def castDupIf := lift1 Correctness.castDupIf Malleability.castDupIf
def castVerify := lift1 Correctness.castVerify Malleability.castVerify
def castNonZero := lift1 Correctness.castNonZero Malleability.castNonZero
def castZeroNotEqual := lift1 Correctness.castZeroNotEqual Malleability.castZeroNotEqual
def castTrue := lift1 Correctness.castTrue Malleability.castTrue
def castLikely := lift1 Correctness.castOrIFalse Malleability.castOrIFalse
def castUnlikely := lift1 Correctness.castOrIFalse Malleability.castOrIFalse

def lift2 (c : Correctness → Correctness → Option Correctness)
    (m : Malleability → Malleability → Malleability) (x y : Ty) : Option Ty :=
  (c x.corr y.corr).map fun c' => ⟨c', m x.mall y.mall⟩

def andB := lift2 Correctness.andB Malleability.andB
def andV := lift2 Correctness.andV Malleability.andV
def orB := lift2 Correctness.orB Malleability.orB
def orD := lift2 Correctness.orD Malleability.orD
def orC := lift2 Correctness.orC Malleability.orC
def orI := lift2 Correctness.orI Malleability.orI

def andOr (a b c : Ty) : Option Ty :=
  (Correctness.andOr a.corr b.corr c.corr).map fun c' => ⟨c', Malleability.andOr a.mall b.mall c.mall⟩

def threshold (k : Nat) (subs : List Ty) : Option Ty :=
  (Correctness.threshold k (subs.map Ty.corr)).map fun c' =>
    ⟨c', Malleability.threshold k (subs.map Ty.mall)⟩

end Ty
end TypeSystem
