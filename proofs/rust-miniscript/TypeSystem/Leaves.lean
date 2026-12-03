import TypeSystem.Correct
/-! Execution lemmas for the leaf fragments (their `Sound` proofs live in `Combinators`). -/
namespace TypeSystem

variable {E : Env}

theorem exec_pkH (k a : Elem) (r : Stack) :
    exec E (.pkH k) (a :: r) =
      if E.hashFn .hash160 k = E.hashFn .hash160 a then some (a :: r) else none := by
  by_cases h : E.hashFn .hash160 k = E.hashFn .hash160 a <;>
    simp [exec, opDup, opHash, opEqual, opVerify, h, truthy]

theorem exec_hash (kind : HashKind) (h e : Elem) (r : Stack) :
    exec E (.hash kind h) (e :: r) =
      if e.length = 32 then some ((if h = E.hashFn kind e then [1] else []) :: r) else none := by
  have h32 : (encodeNum 32 = encodeNum (e.length : Int)) ↔ e.length = 32 := by
    constructor
    · intro he
      have := encodeNat_inj (a := 32) (b := e.length) (by exact_mod_cast he)
      omega
    · intro he; rw [he]; rfl
  by_cases hl : e.length = 32
  · have : encodeNum 32 = encodeNum (e.length : Int) := h32.2 hl
    simp [exec, opSize, opEqual, opVerify, opHash, this, hl, truthy]
  · have : ¬ encodeNum 32 = encodeNum (e.length : Int) := fun h' => hl (h32.1 h')
    simp [exec, opSize, opEqual, opVerify, this, hl, truthy]

theorem truthy_encodeNat {n : Nat} (h : 1 ≤ n) : truthy (encodeNum n) = true :=
  truthy_of_decRaw_ne (by rw [decRaw_encodeNat]; omega)

end TypeSystem
