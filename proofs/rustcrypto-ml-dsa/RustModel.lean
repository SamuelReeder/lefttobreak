/-!
# Hand-translated model of RustCrypto `ml-dsa` (`c361a24d2360fc07ba6b5107fbf5aa94c5251442`)
# and `module-lattice 0.2.4` (`define_field!`, `Elem` arithmetic)

Modelling conventions (see README TCB table for file/line mapping):

* Rust unsigned machine values (`u8`, `u32`, `u64`, `usize`) are modelled by `Nat` values that
  are always in range for their type.
* Every Rust arithmetic operator that can panic in a debug build (`+`, `-`, `*` overflow,
  `/` / `%` by zero, `>>` by `≥ bits`) returns `Option Nat`: `none` = **panic**. Code is written in
  the `Option` monad, so a theorem of the form `rustFn x = some v` proves simultaneously
  *no overflow / no panic* and *functional correctness*. In release builds, wrapping arithmetic
  coincides with the checked result whenever the checked result is `some`.
* Explicitly wrapping operations (`wrapping_sub`), truncating casts (`Truncate::truncate`,
  `as u32`) are modelled by `% 2^bits`.
* `ctutils` constant-time primitives are modelled by their functional semantics
  (`a.ct_select(&b, c)` = `if c then b else a`; `ct_eq`/`ct_lt`/`ct_gt` = `decide`).
  `ct_select` evaluates **both** arguments, so both are computed (and must not panic) before the
  selection, exactly as in Rust.
-/

namespace Rust

/-! ## Checked machine arithmetic (`none` = debug-build panic) -/

/-- `u32 + u32` (panics on overflow). -/
def add32 (a b : Nat) : Option Nat := if a + b < 2 ^ 32 then some (a + b) else none
/-- `u32 - u32` (panics on underflow). -/
def sub32 (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none
/-- `u32 / u32` (panics on division by zero). -/
def div32 (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)
/-- `u32 % u32` (panics on division by zero). -/
def rem32 (a b : Nat) : Option Nat := if b = 0 then none else some (a % b)
/-- `u32 >> s` (panics if `s ≥ 32`). -/
def shr32 (a s : Nat) : Option Nat := if s < 32 then some (a / 2 ^ s) else none
/-- `u64 * u64` (panics on overflow). -/
def mul64 (a b : Nat) : Option Nat := if a * b < 2 ^ 64 then some (a * b) else none
/-- `u64 - u64` (panics on underflow). -/
def sub64 (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none
/-- `u64 >> s` (panics if `s ≥ 64`). -/
def shr64 (a s : Nat) : Option Nat := if s < 64 then some (a / 2 ^ s) else none
/-- `u64::wrapping_sub` (never panics). -/
def wrappingSub64 (a b : Nat) : Nat := (a + 2 ^ 64 - b) % 2 ^ 64
/-- `Truncate<u64> for u32` / `x as u32` from `u64`: keep the low 32 bits. -/
def trunc32 (a : Nat) : Nat := a % 2 ^ 32
/-- `Truncate<usize> for u8`: keep the low 8 bits. -/
def trunc8 (a : Nat) : Nat := a % 2 ^ 8
/-- ctutils 0.4.8 `CtSelect::ct_select(&self, other, choice)`: `other` iff `choice`. -/
def ctSelect (a b : Nat) (c : Bool) : Nat := if c then b else a

/-! ## `module-lattice` 0.2.4 `define_field!(BaseField, u32, u64, u128, 8_380_417)` -/

/-- ml-dsa algebra.rs:9 — `BaseField::Q`. -/
def Q : Nat := 8380417

/-- module-lattice algebra.rs:74-77 `small_reduce`: `x - Q.ct_select(&0, x.ct_lt(&Q))`. -/
def smallReduce (x : Nat) : Option Nat := sub32 x (ctSelect Q 0 (decide (x < Q)))

/-- module-lattice algebra.rs:139-145 `Add for Elem`: `small_reduce(self.0 + rhs.0)`. -/
def elemAdd (a b : Nat) : Option Nat := do
  let s ← add32 a b
  smallReduce s

/-- module-lattice algebra.rs:147-153 `Sub for Elem`: `small_reduce(self.0 + F::Q - rhs.0)`. -/
def elemSub (a b : Nat) : Option Nat := do
  let s ← add32 a Q
  let t ← sub32 s b
  smallReduce t

/-! ## ml-dsa `algebra.rs` -/

/-- algebra.rs:62 `SHIFT = 2 * (M::U64.ilog2() + 1)`. -/
def barrettShift (M : Nat) : Nat := 2 * (Nat.log2 M + 1)
/-- algebra.rs:64 `MULTIPLIER = (1 << SHIFT) / M::U64`. -/
def barrettMultiplier (M : Nat) : Nat := 2 ^ barrettShift M / M

/-- algebra.rs:45-54 `BarrettReduce::reduce(x: u32) -> u32` for modulus `M`. -/
def barrettReduce (M x : Nat) : Option Nat := do
  let m := M                                          -- let m = Self::U64;
  let p ← mul64 x (barrettMultiplier M)               -- x * Self::MULTIPLIER
  let quotient ← shr64 p (barrettShift M)             -- ... >> Self::SHIFT
  let qm ← mul64 quotient m                           -- quotient * m
  let remainder ← sub64 x qm                          -- x - quotient * m
  let rSmall := trunc32 remainder                     -- Truncate::truncate(remainder)
  let rLarge := trunc32 (wrappingSub64 remainder m)   -- truncate(remainder.wrapping_sub(m))
  pure (ctSelect rLarge rSmall (decide (remainder < m)))

/-- algebra.rs:106 `CT_DIV_SHIFT = 48`. -/
def ctDivShift : Nat := 48
/-- algebra.rs:111 `CT_DIV_MULTIPLIER = (1u64 << 48).div_ceil(M::U64)`. -/
def ctDivMultiplier (M : Nat) : Nat := (2 ^ ctDivShift + M - 1) / M

/-- algebra.rs:86-96 `ConstantTimeDiv::ct_div(x: u32) -> u32`. -/
def ctDiv (M x : Nat) : Option Nat := do
  let p ← mul64 x (ctDivMultiplier M)       -- x64 * Self::CT_DIV_MULTIPLIER
  let quotient ← shr64 p ctDivShift          -- ... >> Self::CT_DIV_SHIFT
  pure (trunc32 quotient)                    -- quotient as u32

/-- algebra.rs:148-156 `mod_plus_minus::<M>`. -/
def modPlusMinus (M x : Nat) : Option Nat := do
  let rawMod ← barrettReduce M x                       -- Elem::new(M::reduce(self.0))
  let inLowerHalf := !(decide (rawMod > M / 2))        -- !raw_mod.0.ct_gt(&(M::U32 >> 1))
  let neg ← elemSub rawMod M                           -- (raw_mod - Elem::new(M::U32)).0
  pure (ctSelect neg rawMod inLowerHalf)

/-- algebra.rs:177-186 `power2round` (`D = U13`, `Pow2D = 1 << 13`). -/
def power2round (r : Nat) : Option (Nat × Nat) := do
  let r0 ← modPlusMinus (2 ^ 13) r                     -- r_plus.mod_plus_minus::<Pow2D>()
  let diff ← elemSub r r0                              -- r_plus - r0
  let r1 ← shr32 diff 13                               -- (..).0 >> D::USIZE
  pure (r1, r0)

/-- algebra.rs:120-135 `decompose::<TwoGamma2>`. -/
def decompose (TwoGamma2 r : Nat) : Option (Nat × Nat) := do
  let r0 ← modPlusMinus TwoGamma2 r                    -- r_plus.mod_plus_minus::<TwoGamma2>()
  let diff ← elemSub r r0                              -- r_plus - r0
  let isEdge := decide (diff = Q - 1)                  -- diff.0.ct_eq(&(BaseField::Q - 1))
  let edge0 ← elemSub r0 1                             -- r0 - Elem::new(1)
  let r1 ← ctDiv TwoGamma2 diff                        -- TwoGamma2::ct_div(diff.0)
  pure (ctSelect r1 0 isEdge, ctSelect r0 edge0 isEdge)

/-- algebra.rs:189-191 `high_bits`. -/
def highBits (TwoGamma2 r : Nat) : Option Nat := do
  let d ← decompose TwoGamma2 r
  pure d.1

/-- algebra.rs:194-196 `low_bits`. -/
def lowBits (TwoGamma2 r : Nat) : Option Nat := do
  let d ← decompose TwoGamma2 r
  pure d.2

/-! ## ml-dsa `hint.rs` — `make_hint` / `use_hint` -/

/-- hint.rs:14-18 `make_hint::<TwoGamma2>(z, r)`. -/
def makeHint (TwoGamma2 z r : Nat) : Option Bool := do
  let r1 ← highBits TwoGamma2 r                        -- r.high_bits()
  let s ← elemAdd r z                                  -- r + z
  let v1 ← highBits TwoGamma2 s                        -- (r + z).high_bits()
  pure (r1 != v1)

/-- hint.rs:25-44 `use_hint::<TwoGamma2>(h, r)`. -/
def useHint (TwoGamma2 : Nat) (h : Bool) (r : Nat) : Option Nat := do
  let qm1 ← sub32 Q 1
  let m ← div32 qm1 TwoGamma2                          -- (BaseField::Q - 1) / TwoGamma2::U32
  let d ← decompose TwoGamma2 r                        -- r.decompose()
  let r1 := d.1
  let r0 := d.2
  let gamma2 ← div32 TwoGamma2 2                       -- TwoGamma2::U32 / 2
  let a ← add32 r1 1
  let r1Inc ← rem32 a m                                -- (r1.0 + 1) % m
  let b ← add32 r1 m
  let c ← sub32 b 1
  let r1Dec ← rem32 c m                                -- (r1.0 + m - 1) % m
  let r0Positive := !(decide (r0 = 0)) && !(decide (r0 > gamma2))
  let hinted := ctSelect r1Dec r1Inc r0Positive
  pure (ctSelect r1 hinted h)                          -- Choice::from_u8_lsb(u8::from(h))

/-! ## Parameter sets (lib.rs:210-256) -/

/-- lib.rs:214-215 ML-DSA-44: `TwoGamma2 = 2 * ((Q-1)/88)`. -/
def twoGamma2_44 : Nat := 2 * ((Q - 1) / 88)
/-- lib.rs:234-235, 252-253 ML-DSA-65/87: `TwoGamma2 = 2 * ((Q-1)/32)`. -/
def twoGamma2_65_87 : Nat := 2 * ((Q - 1) / 32)

/-! ## ml-dsa `hint.rs` — `Hint::bit_pack` / `Hint::bit_unpack`

`Hint<P>` is `Array<Array<bool, U256>, K>`, modelled as `h : Nat → Nat → Bool` (`h i j` for
`i < K`, `j < 256`). `EncodedHint<P>` is `Array<u8, Omega + K>`, modelled as `y : Nat → Nat`
(`y p` for `p < ω + K`). Array element assignment is function update. -/

/-- Byte-array element assignment `y[p] = v`. -/
def upd (y : Nat → Nat) (p v : Nat) : Nat → Nat := fun x => if x = p then v else y x
/-- Hint element assignment `h.0[i][j] = b`. -/
def upd2 (h : Nat → Nat → Bool) (i j : Nat) (b : Bool) : Nat → Nat → Bool :=
  fun a c => if a = i ∧ c = j then b else h a c

/-- hint.rs:115-120 inner loop body (state `(y, index)`). -/
def packInnerStep (h : Nat → Nat → Bool) (i : Nat) (s : (Nat → Nat) × Nat) (j : Nat) :
    (Nat → Nat) × Nat :=
  if h i j then (upd s.1 s.2 (trunc8 j), s.2 + 1) else s

/-- hint.rs:113-123 outer loop body. -/
def packOuterStep (ω : Nat) (h : Nat → Nat → Bool) (s : (Nat → Nat) × Nat) (i : Nat) :
    (Nat → Nat) × Nat :=
  let s' := (List.range 256).foldl (packInnerStep h i) s   -- for j in 0..256 { .. }
  (upd s'.1 (ω + i) (trunc8 s'.2), s'.2)                  -- y[omega + i] = truncate(index)

/-- hint.rs:109-126 `Hint::bit_pack`. -/
def bitPack (ω K : Nat) (h : Nat → Nat → Bool) : Nat → Nat :=
  ((List.range K).foldl (packOuterStep ω h) (fun _ => 0, 0)).1

/-- `iter().copied().max()` with `unwrap_or(0)` / `expect` for nonempty input. -/
def listMax (l : List Nat) : Nat := l.foldl max 0

/-- hint.rs:145-158: one iteration of the reconstruction loop (state `(h, start)`). -/
def unpackStep (ω : Nat) (y : Nat → Nat) (s : (Nat → Nat → Bool) × Nat) (i : Nat) :
    Option ((Nat → Nat → Bool) × Nat) :=
  let start := s.2
  let e := y (ω + i)                                     -- end = cuts[i]
  -- indices[start..end].windows(2).all(|w| w[0] < w[1])
  if !(List.range' start (e - start - 1)).all (fun p => decide (y p < y (p + 1))) then none
  else
    -- for &j in indices[start..end] { h.0[i][j] = true; }
    some ((List.range' start (e - start)).foldl (fun h p => upd2 h i (y p) true) s.1, e)

/-- hint.rs:128-161 `Hint::bit_unpack` (`split_hint`, param.rs:408-410, splits `y` into
`indices = y[0..ω]` and `cuts = y[ω..ω+K]`). -/
def bitUnpack (ω K : Nat) (y : Nat → Nat) : Option (Nat → Nat → Bool) :=
  let cuts : Nat → Nat := fun i => y (ω + i)
  let maxCut := listMax ((List.range K).map cuts)
  -- cuts.windows(2).all(|w| w[0] <= w[1])
  let monotone := (List.range (K - 1)).all (fun i => decide (cuts i ≤ cuts (i + 1)))
  if !monotone || decide (maxCut > ω)
      || decide (listMax ((List.range' maxCut (ω - maxCut)).map y) > 0) then none
  else
    match (List.range K).foldlM (unpackStep ω y) (fun _ _ => false, 0) with
    | none => none
    | some s => some s.1

/-- ML-DSA-44/65/87 `(K, ω)` (lib.rs:210, 218, 230, 238, 248, 256). -/
def hintParams : List (Nat × Nat) := [(4, 80), (6, 55), (8, 75)]

end Rust
