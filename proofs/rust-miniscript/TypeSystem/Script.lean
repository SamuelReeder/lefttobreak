import TypeSystem.Types
/-
Operational Bitcoin Script semantics of every Miniscript fragment, following the encoder
`src/miniscript/astelem.rs::Terminal::encode` opcode by opcode, and the Miniscript AST with
`Type::type_check` folded bottom-up as `Miniscript::from_ast` does.

* Stack elements are byte strings; the head of a `Stack` is the top of the stack.
* `CastToBool`, `CScriptNum` decoding (4-byte operand limit) and `CScriptNum::serialize` are
  transcribed from Bitcoin Core `interpreter.cpp` / `script.h`.
* Signatures, hashes and timelock checks are oracles in `Env`. `minimalIf`, `nullFail` and
  `nullDummy` select the MINIMALIF / NULLFAIL / NULLDUMMY rules (consensus in Tapscript,
  standardness in P2WSH), so every correctness result below holds with them on or off.
* A compiled fragment's opcodes are well bracketed, so `IF .. ELSE .. ENDIF` is the
  structured `branch`, and `TOALTSTACK X FROMALTSTACK` is "pop, run X, push back"
  (no fragment other than `a:` touches the alt stack).
* `v:X` is modelled as `X VERIFY`; `push_verify`'s fusion into `EQUALVERIFY`,
  `CHECKSIGVERIFY`, `CHECKMULTISIGVERIFY`, `NUMEQUALVERIFY` is the same function.
-/
namespace TypeSystem

abbrev Byte := Fin 256
abbrev Elem := List Byte
abbrev Stack := List Elem

/-- `CastToBool`: false iff every byte is zero, except that the last may be `0x80`. -/
def truthy : Elem → Bool
  | [] => false
  | [b] => b != 0 && b != 0x80
  | b :: c :: r => b != 0 || truthy (c :: r)

/-- Sign and magnitude of a little-endian sign-magnitude byte string. -/
def decSM : Elem → Bool × Nat
  | [] => (false, 0)
  | [b] => (decide (128 ≤ b.val), b.val % 128)
  | b :: c :: r => ((decSM (c :: r)).1, b.val + 256 * (decSM (c :: r)).2)

def decRaw (v : Elem) : Int :=
  if (decSM v).1 then -((decSM v).2 : Int) else (decSM v).2

/-- `CScriptNum(vch, fRequireMinimal = false, nMaxNumSize = 4)`. -/
def decodeNum (v : Elem) : Option Int :=
  if v.length ≤ 4 then some (decRaw v) else none

/-- Little-endian magnitude bytes of `n`, with explicit fuel (`n` bytes always suffice). -/
def magBytesAux : Nat → Nat → List Byte
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else ⟨n % 256, Nat.mod_lt _ (by decide)⟩ :: magBytesAux fuel (n / 256)

/-- Little-endian magnitude bytes of `n` (the `while (absvalue)` loop of `serialize`). -/
def magBytes (n : Nat) : List Byte := magBytesAux n n

/-- Sign byte handling of `CScriptNum::serialize`. -/
def signPad (m : List Byte) (neg : Bool) : Elem :=
  match m.getLast? with
  | none => []
  | some t =>
    if 128 ≤ t.val then m ++ [if neg then 0x80 else 0]
    else if neg then m.dropLast ++ [t + 128] else m

/-- `CScriptNum::serialize`. -/
def encodeNum (i : Int) : Elem := signPad (magBytes i.natAbs) (decide (i < 0))

inductive HashKind | sha256 | hash256 | ripemd160 | hash160
  deriving DecidableEq, Repr

/-- Verification environment: signature / hash / timelock oracles and script flags. -/
structure Env where
  /-- `sigOk pubkey sig`: `sig` is a valid signature for `pubkey` on this transaction. -/
  sigOk : Elem → Elem → Bool
  hashFn : HashKind → Elem → Elem
  /-- `CHECKLOCKTIMEVERIFY` / `CHECKSEQUENCEVERIFY` acceptance of the top element. -/
  afterOk : Elem → Bool
  olderOk : Elem → Bool
  minimalIf : Bool
  nullFail : Bool
  nullDummy : Bool

/-- `limits.rs`: `MAX_PUBKEYS_PER_MULTISIG = 20`, `MAX_PUBKEYS_IN_CHECKSIGADD = 999` (enforced by
`Threshold<_, MAX>`), used in `typeOf`. Miniscript AST (`Terminal`). `t:`, `l:`, `u:` and `and_n` are sugar for
`and_v(X,1)`, `or_i(0,X)`, `or_i(X,0)`, `andor(X,Y,0)`; `SortedMulti(A)` is `Multi(A)` on the
sorted key list; `RawPkH` has the type and script of `PkH`. -/
inductive Ms where
  | tru | fls
  | pkK (key : Elem) | pkH (key : Elem)
  | after (n : Nat) | older (n : Nat)
  | hash (kind : HashKind) (h : Elem)
  | multi (k : Nat) (keys : List Elem)
  | multiA (k : Nat) (keys : List Elem)
  | alt (x : Ms) | swap (x : Ms) | check (x : Ms) | dupIf (x : Ms)
  | verify (x : Ms) | nonZero (x : Ms) | zeroNotEqual (x : Ms)
  | andV (x y : Ms) | andB (x y : Ms)
  | orB (x z : Ms) | orD (x z : Ms) | orC (x z : Ms) | orI (x z : Ms)
  | andOr (x y z : Ms)
  | thresh (k : Nat) (xs : List Ms)

/-! ### Opcodes -/

def opDup : Stack → Option Stack
  | a :: s => some (a :: a :: s)
  | [] => none

def opSwap : Stack → Option Stack
  | a :: b :: s => some (b :: a :: s)
  | _ => none

def opVerify : Stack → Option Stack
  | a :: s => if truthy a then some s else none
  | [] => none

def opEqual : Stack → Option Stack
  | a :: b :: s => some ((if a = b then [1] else []) :: s)
  | _ => none

def opSize : Stack → Option Stack
  | a :: s => some (encodeNum a.length :: a :: s)
  | [] => none

def boolNum (p : Bool) : Int := if p then 1 else 0

def opNum1 (f : Int → Int) : Stack → Option Stack
  | a :: s => (decodeNum a).map fun x => encodeNum (f x) :: s
  | [] => none

/-- Binary numeric opcode: `x` is the second element, `y` the top. -/
def opNum2 (f : Int → Int → Int) : Stack → Option Stack
  | a :: b :: s =>
    match decodeNum b, decodeNum a with
    | some x, some y => some (encodeNum (f x y) :: s)
    | _, _ => none
  | _ => none

def op0NotEqual := opNum1 fun x => boolNum (x != 0)
def opBoolAnd := opNum2 fun x y => boolNum (x != 0 && y != 0)
def opBoolOr := opNum2 fun x y => boolNum (x != 0 || y != 0)
def opAdd := opNum2 (· + ·)
def opNumEqual := opNum2 fun x y => boolNum (x == y)

def opIfDup : Stack → Option Stack
  | a :: s => some (if truthy a then a :: a :: s else a :: s)
  | [] => none

def opHash (E : Env) (kind : HashKind) : Stack → Option Stack
  | a :: s => some (E.hashFn kind a :: s)
  | [] => none

def opCLTV (E : Env) : Stack → Option Stack
  | a :: s => if E.afterOk a then some (a :: s) else none
  | [] => none

def opCSV (E : Env) : Stack → Option Stack
  | a :: s => if E.olderOk a then some (a :: s) else none
  | [] => none

/-- `CHECKSIG`: pubkey on top, signature below. -/
def opCheckSig (E : Env) : Stack → Option Stack
  | k :: sig :: s =>
    if sig = [] then some ([] :: s)
    else if E.sigOk k sig then some ([1] :: s)
    else if E.nullFail then none else some ([] :: s)
  | _ => none

/-- `CHECKSIGADD` (BIP342): pubkey, then `n`, then signature. -/
def opCheckSigAdd (E : Env) : Stack → Option Stack
  | k :: n :: sig :: s =>
    match decodeNum n with
    | none => none
    | some x =>
      if sig = [] then some (encodeNum x :: s)
      else if E.sigOk k sig then some (encodeNum (x + 1) :: s)
      else if E.nullFail then none else some (encodeNum x :: s)
  | _ => none

/-- The signature/key matching loop of `CHECKMULTISIG`; both lists are top-first. -/
def msMatch (E : Env) : List Elem → List Elem → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: ss, k :: ks => if s ≠ [] ∧ E.sigOk k s then msMatch E ss ks else msMatch E (s :: ss) ks

/-- `k <keys> n CHECKMULTISIG` applied to its `k + 1` witness inputs `W` (signatures
top-first, then the dummy element): returns the pushed result. -/
def multisigCore (E : Env) (k : Nat) (keys W : List Elem) : Option Elem :=
  let sigs := W.take k
  let dummy := (W.drop k).headD []
  let ok := msMatch E sigs keys.reverse
  if E.nullDummy ∧ dummy ≠ [] then none
  else if !ok ∧ E.nullFail ∧ sigs.any (· ≠ []) then none
  else some (if ok then [1] else [])

def opCheckMultisig (E : Env) (k : Nat) (keys : List Elem) (s : Stack) : Option Stack :=
  if s.length < k + 1 then none
  else (multisigCore E k keys (s.take (k + 1))).map (· :: s.drop (k + 1))

def checkSigAdds (E : Env) : List Elem → Stack → Option Stack
  | [], s => some s
  | k :: ks, s => opCheckSigAdd E (k :: s) >>= checkSigAdds E ks

/-- `IF`/`NOTIF` with the MINIMALIF rule: pops the condition, runs `t` if true else `f`. -/
def branch (E : Env) (s : Stack) (t f : Stack → Option Stack) : Option Stack :=
  match s with
  | [] => none
  | c :: s' =>
    if E.minimalIf ∧ ¬(c = [] ∨ c = [1]) then none
    else if truthy c then t s' else f s'

/-! ### Fragment semantics (`astelem.rs`) -/

mutual
def exec (E : Env) : Ms → Stack → Option Stack
  | .tru, s => some ([1] :: s)
  | .fls, s => some ([] :: s)
  | .pkK k, s => some (k :: s)
  | .pkH k, s =>
    opDup s >>= opHash E .hash160 >>= (fun s => opEqual (E.hashFn .hash160 k :: s)) >>= opVerify
  | .after n, s => opCLTV E (encodeNum n :: s)
  | .older n, s => opCSV E (encodeNum n :: s)
  | .hash kind h, s =>
    opSize s >>= (fun s => opEqual (encodeNum 32 :: s)) >>= opVerify >>= opHash E kind
      >>= (fun s => opEqual (h :: s))
  | .multi k keys, s => opCheckMultisig E k keys s
  | .multiA k keys, s =>
    match keys with
    | [] => none
    | k1 :: ks =>
      opCheckSig E (k1 :: s) >>= checkSigAdds E ks >>= fun s => opNumEqual (encodeNum k :: s)
  | .alt x, s =>
    match s with
    | [] => none
    | a :: s' => (exec E x s').map (a :: ·)
  | .swap x, s => opSwap s >>= exec E x
  | .check x, s => exec E x s >>= opCheckSig E
  | .dupIf x, s => opDup s >>= fun s => branch E s (exec E x) some
  | .verify x, s => exec E x s >>= opVerify
  | .nonZero x, s => opSize s >>= op0NotEqual >>= fun s => branch E s (exec E x) some
  | .zeroNotEqual x, s => exec E x s >>= op0NotEqual
  | .andV x y, s => exec E x s >>= exec E y
  | .andB x y, s => exec E x s >>= exec E y >>= opBoolAnd
  | .orB x z, s => exec E x s >>= exec E z >>= opBoolOr
  | .orD x z, s => exec E x s >>= opIfDup >>= fun s => branch E s some (exec E z)
  | .orC x z, s => exec E x s >>= fun s => branch E s some (exec E z)
  | .orI x z, s => branch E s (exec E x) (exec E z)
  | .andOr x y z, s => exec E x s >>= fun s => branch E s (exec E y) (exec E z)
  | .thresh k xs, s => execThresh E xs s >>= fun s => opEqual (encodeNum k :: s)

/-- `[X1] ([Xi] ADD)*` -/
def execThresh (E : Env) : List Ms → Stack → Option Stack
  | [], _ => none
  | x :: rest, s => exec E x s >>= execAdds E rest

def execAdds (E : Env) : List Ms → Stack → Option Stack
  | [], s => some s
  | y :: ys, s => exec E y s >>= opAdd >>= execAdds E ys
end

/-! ### Type checking (`Type::type_check`, folded bottom-up by `Miniscript::from_ast`) -/

mutual
def typeOf : Ms → Option Ty
  | .tru => some .TRUE
  | .fls => some .FALSE
  | .pkK _ => some .pkK
  | .pkH _ => some .pkH
  | .after n => if 1 ≤ n ∧ n < 2 ^ 31 then some .time else none
  | .older n => if 1 ≤ n ∧ n < 2 ^ 31 then some .time else none
  | .hash _ _ => some .hash
  | .multi k keys => if 1 ≤ k ∧ k ≤ keys.length ∧ keys.length ≤ 20 then some .multi else none
  | .multiA k keys => if 1 ≤ k ∧ k ≤ keys.length ∧ keys.length ≤ 999 then some .multiA else none
  | .alt x => typeOf x >>= Ty.castAlt
  | .swap x => typeOf x >>= Ty.castSwap
  | .check x => typeOf x >>= Ty.castCheck
  | .dupIf x => typeOf x >>= Ty.castDupIf
  | .verify x => typeOf x >>= Ty.castVerify
  | .nonZero x => typeOf x >>= Ty.castNonZero
  | .zeroNotEqual x => typeOf x >>= Ty.castZeroNotEqual
  | .andV x y => typeOf x >>= fun tx => typeOf y >>= Ty.andV tx
  | .andB x y => typeOf x >>= fun tx => typeOf y >>= Ty.andB tx
  | .orB x z => typeOf x >>= fun tx => typeOf z >>= Ty.orB tx
  | .orD x z => typeOf x >>= fun tx => typeOf z >>= Ty.orD tx
  | .orC x z => typeOf x >>= fun tx => typeOf z >>= Ty.orC tx
  | .orI x z => typeOf x >>= fun tx => typeOf z >>= Ty.orI tx
  | .andOr x y z =>
    typeOf x >>= fun tx => typeOf y >>= fun ty => typeOf z >>= Ty.andOr tx ty
  | .thresh k xs =>
    typeOfList xs >>= fun ts => if 1 ≤ k ∧ k ≤ xs.length then Ty.threshold k ts else none

def typeOfList : List Ms → Option (List Ty)
  | [] => some []
  | x :: xs => typeOf x >>= fun t => typeOfList xs >>= fun ts => some (t :: ts)
end

/-! ### Lifted spending policy (`Liftable`): what a satisfaction must prove -/

/-- Number of `keys` with a valid signature among the elements `A`. -/
noncomputable def sigCount (E : Env) (A : Elem → Prop) (keys : List Elem) : Nat :=
  keys.countP fun key => @decide (∃ s, A s ∧ E.sigOk key s = true) (Classical.propDecidable _)

/-- At least `k` of `keys` have a valid signature in `A`. -/
def SigAtLeast (E : Env) (A : Elem → Prop) (k : Nat) (keys : List Elem) : Prop :=
  k ≤ sigCount E A keys

mutual
/-- `Sem E A φ`: the spending conditions of `φ` hold using witness elements in `A`. -/
def Sem (E : Env) (A : Elem → Prop) : Ms → Prop
  | .tru => True
  | .fls => False
  | .pkK k => ∃ s, A s ∧ E.sigOk k s
  | .pkH k => ∃ k' s, A s ∧ E.hashFn .hash160 k' = E.hashFn .hash160 k ∧ E.sigOk k' s
  | .after n => E.afterOk (encodeNum n)
  | .older n => E.olderOk (encodeNum n)
  | .hash kind h => ∃ e, A e ∧ e.length = 32 ∧ E.hashFn kind e = h
  | .multi k keys => SigAtLeast E A k keys
  | .multiA k keys => SigAtLeast E A k keys
  | .alt x | .swap x | .check x | .dupIf x | .verify x | .nonZero x | .zeroNotEqual x =>
    Sem E A x
  | .andV x y | .andB x y => Sem E A x ∧ Sem E A y
  | .orB x z | .orD x z | .orC x z | .orI x z => Sem E A x ∨ Sem E A z
  | .andOr x y z => (Sem E A x ∧ Sem E A y) ∨ Sem E A z
  | .thresh k xs => SemAtLeast E A k xs

/-- At least `k` of the sub-policies hold. -/
def SemAtLeast (E : Env) (A : Elem → Prop) : Nat → List Ms → Prop
  | 0, _ => True
  | _ + 1, [] => False
  | k + 1, x :: xs => (Sem E A x ∧ SemAtLeast E A k xs) ∨ SemAtLeast E A (k + 1) xs
end

end TypeSystem

namespace TypeSystem

mutual
/-- Public keys occurring in a fragment. -/
def keysOf : Ms → List Elem
  | .pkK k | .pkH k => [k]
  | .multi _ ks | .multiA _ ks => ks
  | .alt x | .swap x | .check x | .dupIf x | .verify x | .nonZero x | .zeroNotEqual x => keysOf x
  | .andV x y | .andB x y | .orB x y | .orD x y | .orC x y | .orI x y => keysOf x ++ keysOf y
  | .andOr x y z => keysOf x ++ keysOf y ++ keysOf z
  | .thresh _ xs => keysOfList xs
  | .tru | .fls | .after _ | .older _ | .hash _ _ => []

def keysOfList : List Ms → List Elem
  | [] => []
  | x :: xs => keysOf x ++ keysOfList xs
end

mutual
/-- Hash locks occurring in a fragment. -/
def hashesOf : Ms → List (HashKind × Elem)
  | .hash kind h => [(kind, h)]
  | .alt x | .swap x | .check x | .dupIf x | .verify x | .nonZero x | .zeroNotEqual x => hashesOf x
  | .andV x y | .andB x y | .orB x y | .orD x y | .orC x y | .orI x y => hashesOf x ++ hashesOf y
  | .andOr x y z => hashesOf x ++ hashesOf y ++ hashesOf z
  | .thresh _ xs => hashesOfList xs
  | .tru | .fls | .pkK _ | .pkH _ | .after _ | .older _ | .multi _ _ | .multiA _ _ => []

def hashesOfList : List Ms → List (HashKind × Elem)
  | [] => []
  | x :: xs => hashesOf x ++ hashesOfList xs
end

end TypeSystem
