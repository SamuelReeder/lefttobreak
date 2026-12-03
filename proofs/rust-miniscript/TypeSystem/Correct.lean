import TypeSystem.Num
/-!
# Correctness soundness of the B/V/K/W + z/o/n/d/u rules

For every well-typed fragment the Script it compiles to behaves as its correctness type says:

* **B**: consumes some inputs `W` from the top and pushes one element `v` (frame property:
  the same happens on top of any other stack); **V** pushes nothing; **K** pushes a key `v`
  for which `CHECKSIG` with the element below decides satisfaction; **W** consumes inputs
  from below the top element `x` and pushes `v` directly below or above `x`.
* **z/o/n**: `W` is empty / has length 1 / is non-empty and a satisfaction never has an
  empty top input (what `j:` = `SIZE 0NOTEQUAL IF` relies on).
* **u**: a satisfied fragment pushes exactly `1`; under MINIMALIF a dissatisfied one pushes
  exactly `0` (the empty vector).
* **d**: a dissatisfaction built only from public data exists.
* **Consensus soundness**: a satisfied fragment proves its lifted spending policy `Sem`
  using only elements of its own inputs.
-/
namespace TypeSystem

/-- Running `φ` on `W ++ rest` leaves `out ++ rest`, for every `rest`. -/
def Frame (E : Env) (φ : Ms) (W out : List Elem) : Prop :=
  ∀ rest, exec E φ (W ++ rest) = some (out ++ rest)

/-- Output position of a `W` fragment: `side = true` keeps `x` on top. -/
def wOut (side : Bool) (x v : Elem) : List Elem := if side then [x, v] else [v, x]

def FrameW (E : Env) (φ : Ms) (W : List Elem) (side : Bool) (v : Elem) : Prop :=
  ∀ x rest, exec E φ (x :: (W ++ rest)) = some (wOut side x v ++ rest)

/-- `n`: if satisfied, the top input is non-empty. -/
def NZ (W : List Elem) (sat : Prop) : Prop := sat → ∃ e t, W = e :: t ∧ e ≠ []

/-- Meaning of `Input` for the consumed inputs `W` (`sat`: the fragment was satisfied). -/
def InputOK : Input → List Elem → Prop → Prop
  | .zero, W, _ => W = []
  | .one, W, _ => W.length = 1
  | .any, _, _ => True
  | .oneNonZero, W, sat => W.length = 1 ∧ NZ W sat
  | .anyNonZero, W, sat => W ≠ [] ∧ NZ W sat

/-- Public witness data: constants, public keys, 32-byte non-preimages. -/
def Pub (E : Env) (φ : Ms) (e : Elem) : Prop :=
  e = [] ∨ e = [1] ∨ e ∈ keysOf φ ∨ (e.length = 32 ∧ ∃ p ∈ hashesOf φ, E.hashFn p.1 e ≠ p.2)

structure BOk (E : Env) (φ : Ms) (c : Correctness) (W : List Elem) (v : Elem) : Prop where
  frame : Frame E φ W [v]
  inp : InputOK c.input W (truthy v = true)
  unit : c.unit = true → truthy v = true → v = [1]
  zero : E.minimalIf = true → truthy v = false → v = []
  sem : truthy v = true → Sem E (· ∈ W) φ

structure VOk (E : Env) (φ : Ms) (c : Correctness) (W : List Elem) : Prop where
  frame : Frame E φ W []
  inp : InputOK c.input W True
  sem : Sem E (· ∈ W) φ

structure KOk (E : Env) (φ : Ms) (c : Correctness) (W : List Elem) (v : Elem) : Prop where
  frame : Frame E φ W [v]
  inp : ∀ sig, InputOK c.input (W ++ [sig]) (E.sigOk v sig = true)
  sem : ∀ sig, E.sigOk v sig = true → Sem E (· ∈ W ++ [sig]) φ

structure WOk (E : Env) (φ : Ms) (c : Correctness) (W : List Elem) (side : Bool) (v : Elem) :
    Prop where
  frame : FrameW E φ W side v
  inp : InputOK c.input W (truthy v = true)
  unit : c.unit = true → truthy v = true → v = [1]
  zero : E.minimalIf = true → truthy v = false → v = []
  sem : truthy v = true → Sem E (· ∈ W) φ

structure SB (E : Env) (φ : Ms) (c : Correctness) : Prop where
  run : ∀ S S', exec E φ S = some S' → ∃ W v rest, S = W ++ rest ∧ BOk E φ c W v
  dis : c.dissatisfiable = true → ∃ W, (∀ e ∈ W, Pub E φ e) ∧ Frame E φ W [[]]

structure SV (E : Env) (φ : Ms) (c : Correctness) : Prop where
  run : ∀ S S', exec E φ S = some S' → ∃ W rest, S = W ++ rest ∧ VOk E φ c W

structure SK (E : Env) (φ : Ms) (c : Correctness) : Prop where
  run : ∀ S S', exec E φ S = some S' → ∃ W v rest, S = W ++ rest ∧ KOk E φ c W v
  dis : c.dissatisfiable = true → ∃ W v, (∀ e ∈ W, Pub E φ e) ∧ Frame E φ W [v]

structure SW (E : Env) (φ : Ms) (c : Correctness) : Prop where
  run : ∀ x S S', exec E φ (x :: S) = some S' →
    ∃ W side v rest, S = W ++ rest ∧ WOk E φ c W side v
  dis : c.dissatisfiable = true → ∃ W side, (∀ e ∈ W, Pub E φ e) ∧ FrameW E φ W side []

/-- The correctness type `c` is sound for `φ`. -/
def Sound (E : Env) (φ : Ms) (c : Correctness) : Prop :=
  match c.base with
  | .B => SB E φ c
  | .V => SV E φ c
  | .K => SK E φ c
  | .W => SW E φ c

/-- Oracle assumptions: valid signatures and their keys are `CastToBool`-true, and every
hash has a 32-byte non-preimage. -/
structure EnvC (E : Env) : Prop where
  sig_truthy : ∀ k s, E.sigOk k s = true → truthy s = true ∧ truthy k = true
  nonpre : ∀ kind h, ∃ e : Elem, e.length = 32 ∧ E.hashFn kind e ≠ h

theorem Sound.ofB {E φ c} (h : c.base = .B) (s : SB E φ c) : Sound E φ c := by
  unfold Sound; rw [h]; exact s
theorem Sound.ofV {E φ c} (h : c.base = .V) (s : SV E φ c) : Sound E φ c := by
  unfold Sound; rw [h]; exact s
theorem Sound.ofK {E φ c} (h : c.base = .K) (s : SK E φ c) : Sound E φ c := by
  unfold Sound; rw [h]; exact s
theorem Sound.ofW {E φ c} (h : c.base = .W) (s : SW E φ c) : Sound E φ c := by
  unfold Sound; rw [h]; exact s
theorem Sound.toB {E φ c} (h : c.base = .B) (s : Sound E φ c) : SB E φ c := by
  unfold Sound at s; rw [h] at s; exact s
theorem Sound.toV {E φ c} (h : c.base = .V) (s : Sound E φ c) : SV E φ c := by
  unfold Sound at s; rw [h] at s; exact s
theorem Sound.toK {E φ c} (h : c.base = .K) (s : Sound E φ c) : SK E φ c := by
  unfold Sound at s; rw [h] at s; exact s
theorem Sound.toW {E φ c} (h : c.base = .W) (s : Sound E φ c) : SW E φ c := by
  unfold Sound at s; rw [h] at s; exact s

/-! ### Generic lemmas -/

theorem Frame.out {E φ W out rest S'} (h : Frame E φ W out) (he : exec E φ (W ++ rest) = some S') :
    S' = out ++ rest := by
  rw [h rest] at he; exact (Option.some.inj he).symm

theorem FrameW.out {E φ W side v x rest S'} (h : FrameW E φ W side v)
    (he : exec E φ (x :: (W ++ rest)) = some S') : S' = wOut side x v ++ rest := by
  rw [h x rest] at he; exact (Option.some.inj he).symm

theorem truthy_ne_nil {e : Elem} (h : truthy e = true) : e ≠ [] := by
  rintro rfl; simp [truthy] at h

private theorem wOut_append (side : Bool) (x v : Elem) (r : List Elem) :
    wOut side x v ++ r = if side then x :: v :: r else v :: x :: r := by
  cases side <;> rfl

theorem decodeNum_some {v : Elem} {i : Int} (h : decodeNum v = some i) : decRaw v = i := by
  unfold decodeNum at h; split at h <;> simp_all

theorem truthy_of_decode {v : Elem} {i : Int} (h : decodeNum v = some i) (hi : i ≠ 0) :
    truthy v = true := truthy_of_decRaw_ne (by rw [decodeNum_some h]; exact hi)

theorem decode_of_falsy {v : Elem} {i : Int} (h : decodeNum v = some i) (hv : truthy v = false) :
    i = 0 := decodeNum_falsy hv h

theorem decodeNum_nil : decodeNum [] = some 0 := rfl
theorem decodeNum_one : decodeNum [1] = some 1 := rfl

/-- Result of a binary numeric opcode. -/
theorem opNum2_some {f : Int → Int → Int} {a b : Elem} {r S' : Stack}
    (h : opNum2 f (a :: b :: r) = some S') :
    ∃ x y, decodeNum b = some x ∧ decodeNum a = some y ∧ S' = encodeNum (f x y) :: r := by
  simp only [opNum2] at h
  cases hb : decodeNum b <;> cases ha : decodeNum a <;> simp [hb, ha] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

private theorem opNum2_comm {f : Int → Int → Int} (hf : ∀ x y, f x y = f y x) (a b : Elem) (r : Stack) :
    opNum2 f (a :: b :: r) = opNum2 f (b :: a :: r) := by
  simp only [opNum2]
  cases ha : decodeNum a <;> cases hb : decodeNum b <;> simp [hf]

theorem opNum2_wOut {f : Int → Int → Int} (hf : ∀ x y, f x y = f y x) (side : Bool)
    (x v : Elem) (r : Stack) :
    opNum2 f (wOut side x v ++ r) = opNum2 f (v :: x :: r) := by
  cases side
  · rfl
  · exact opNum2_comm hf _ _ _

theorem branch_some {E : Env} {s : Stack} {t f : Stack → Option Stack} {S' : Stack}
    (h : branch E s t f = some S') :
    ∃ c s', s = c :: s' ∧ (E.minimalIf = true → c = [] ∨ c = [1]) ∧
      (if truthy c then t s' else f s') = some S' := by
  unfold branch at h
  split at h
  · cases h
  · rename_i c s'
    split at h
    · cases h
    · rename_i hm
      exact ⟨c, s', rfl, fun h1 => Classical.byContradiction fun h2 => hm ⟨h1, h2⟩, h⟩

theorem branch_true {E : Env} {s : Stack} {t f : Stack → Option Stack} :
    branch E ([1] :: s) t f = t s := by
  simp [branch, truthy]

theorem branch_false {E : Env} {s : Stack} {t f : Stack → Option Stack} :
    branch E ([] :: s) t f = f s := by
  simp [branch, truthy]

/-- Under MINIMALIF a falsy `IF` argument is exactly `0`. -/
theorem minimal_falsy {E : Env} {c : Elem} (hm : E.minimalIf = true → c = [] ∨ c = [1])
    (hmi : E.minimalIf = true) (hc : truthy c = false) : c = [] := by
  rcases hm hmi with rfl | rfl
  · rfl
  · simp [truthy] at hc

theorem minimal_truthy {E : Env} {c : Elem} (hm : E.minimalIf = true → c = [] ∨ c = [1])
    (hmi : E.minimalIf = true) (hc : truthy c = true) : c = [1] := by
  rcases hm hmi with rfl | rfl
  · simp [truthy] at hc
  · rfl

theorem opCheckSig_some {E : Env} {k sig : Elem} {r S' : Stack}
    (h : opCheckSig E (k :: sig :: r) = some S') :
    S' = (if sig ≠ [] ∧ E.sigOk k sig = true then [1] else []) :: r := by
  unfold opCheckSig at h
  by_cases hs : sig = []
  · simp [hs] at h; simp [hs, h]
  · by_cases hk : E.sigOk k sig = true
    · simp [hs, hk] at h; simp [hs, hk, h]
    · simp [hs, hk] at h
      obtain ⟨_, rfl⟩ := h
      simp [hs, hk]

theorem opCheckSig_nil {E : Env} {k : Elem} {r : Stack} :
    opCheckSig E (k :: [] :: r) = some ([] :: r) := by simp [opCheckSig]

theorem encodeNum_bool_truthy (p : Bool) : truthy (encodeNum (boolNum p)) = p := by
  cases p <;> decide

theorem encodeNum_bool_unit (p : Bool) (h : truthy (encodeNum (boolNum p)) = true) :
    encodeNum (boolNum p) = [1] := by
  cases p <;> simp_all [encodeNum_bool_truthy] <;> decide

theorem encodeNum_bool_zero (p : Bool) (h : truthy (encodeNum (boolNum p)) = false) :
    encodeNum (boolNum p) = [] := by
  cases p <;> simp_all [encodeNum_bool_truthy] <;> decide

/-! ### Monotonicity of the lifted policy and of `Pub` -/

theorem SigAtLeast_mono {E : Env} {A B : Elem → Prop} (hAB : ∀ e, A e → B e) (k : Nat)
    (keys : List Elem) (h : SigAtLeast E A k keys) : SigAtLeast E B k keys := by
  unfold SigAtLeast sigCount at *
  refine Nat.le_trans h (List.countP_mono_left fun key _ hk => ?_)
  simp only [decide_eq_true_eq] at hk ⊢
  obtain ⟨s, hs, h1⟩ := hk
  exact ⟨s, hAB _ hs, h1⟩

mutual
theorem Sem_mono {E : Env} {A B : Elem → Prop} (hAB : ∀ e, A e → B e) :
    ∀ φ, Sem E A φ → Sem E B φ
  | .tru, h | .fls, h | .after _, h | .older _, h => h
  | .pkK _, ⟨s, hs, h⟩ => ⟨s, hAB _ hs, h⟩
  | .pkH _, ⟨k', s, hs, h1, h2⟩ => ⟨k', s, hAB _ hs, h1, h2⟩
  | .hash _ _, ⟨e, he, h1, h2⟩ => ⟨e, hAB _ he, h1, h2⟩
  | .multi k keys, h => SigAtLeast_mono hAB k keys h
  | .multiA k keys, h => SigAtLeast_mono hAB k keys h
  | .alt x, h | .swap x, h | .check x, h | .dupIf x, h | .verify x, h | .nonZero x, h
  | .zeroNotEqual x, h => Sem_mono hAB x h
  | .andV x y, ⟨h1, h2⟩ | .andB x y, ⟨h1, h2⟩ => ⟨Sem_mono hAB x h1, Sem_mono hAB y h2⟩
  | .orB x z, h | .orD x z, h | .orC x z, h | .orI x z, h =>
    h.elim (fun h => Or.inl (Sem_mono hAB x h)) (fun h => Or.inr (Sem_mono hAB z h))
  | .andOr x y z, h =>
    h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨Sem_mono hAB x h1, Sem_mono hAB y h2⟩)
      (fun h => Or.inr (Sem_mono hAB z h))
  | .thresh k xs, h => SemAtLeast_mono hAB k xs h

theorem SemAtLeast_mono {E : Env} {A B : Elem → Prop} (hAB : ∀ e, A e → B e) :
    ∀ k xs, SemAtLeast E A k xs → SemAtLeast E B k xs
  | 0, _, _ => by simp [SemAtLeast]
  | _ + 1, [], h => h
  | k + 1, x :: xs, h =>
    h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨Sem_mono hAB x h1, SemAtLeast_mono hAB k xs h2⟩)
      (fun h => Or.inr (SemAtLeast_mono hAB (k + 1) xs h))

end

theorem Sem_append_left {E : Env} {φ : Ms} {W W' : List Elem} (h : Sem E (· ∈ W) φ) :
    Sem E (· ∈ W ++ W') φ := Sem_mono (fun _ he => List.mem_append_left _ he) φ h

theorem Sem_append_right {E : Env} {φ : Ms} {W W' : List Elem} (h : Sem E (· ∈ W') φ) :
    Sem E (· ∈ W ++ W') φ := Sem_mono (fun _ he => List.mem_append_right _ he) φ h

theorem Pub.mono {E : Env} {x φ : Ms} (hk : ∀ k, k ∈ keysOf x → k ∈ keysOf φ)
    (hh : ∀ p, p ∈ hashesOf x → p ∈ hashesOf φ) {e : Elem} (h : Pub E x e) : Pub E φ e := by
  rcases h with h | h | h | ⟨h1, p, hp, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (hk _ h)))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, p, hh _ hp, h2⟩))

end TypeSystem
