/-!
# Hand-translated models of RustCrypto `ml-kem` / `module-lattice`

Pinned commit: `b26db85a9b44e532a0167333ce34743b6886e22c` (RustCrypto/KEMs).

* Unsigned Rust integers are modelled by Lean's machine types with identical wrapping
  semantics: `u8 ↦ UInt8`, `u16 ↦ UInt16`, `u32 ↦ UInt32`, `u64 ↦ UInt64`, `u128 ↦ BitVec 128`.
* Signed `i16`/`i32` code (`algebra/montgomery.rs`) is modelled over `Int`: Rust `wrapping_*`
  and `as i16` casts are modelled by explicit two's-complement truncation `wrap16`
  (proved equal to `BitVec.ofInt 16` in `Proofs.lean`); plain `+ - *` on `i16`/`i32` are modelled
  as unbounded and separately *proved* to stay in range (= no overflow / no debug panic);
  signed `>> k` is arithmetic shift = `Int` floor division by `2^k`.
-/

namespace Rust

/-! ## `module-lattice/src/truncate.rs` -/

/-- `Truncate<u64> for u16` (truncate.rs:17-19): `(x & u64::from(u16::MAX)) as u16`. -/
def trunc64to16 (x : UInt64) : UInt16 := (x &&& 0xFFFF).toUInt16
/-- `Truncate<u32> for u16` (truncate.rs:17-19). -/
def trunc32to16 (x : UInt32) : UInt16 := (x &&& 0xFFFF).toUInt16
/-- `Truncate<u128> for u16` (truncate.rs:17-19). -/
def trunc128to16 (x : BitVec 128) : UInt16 := UInt16.ofNat (x &&& 0xFFFF#128).toNat

/-! ## `module-lattice/src/algebra.rs` — `define_field!(BaseField, u16, u32, u64, 3329)` -/

def Q : UInt16 := 3329
def QL : UInt32 := 3329
def QLL : UInt64 := 3329

/-- algebra.rs:70 `BARRETT_SHIFT = 2 * (Q.ilog2() + 1)`. -/
def BARRETT_SHIFT : Nat := 2 * (Nat.log2 3329 + 1)
/-- algebra.rs:72 `BARRETT_MULTIPLIER = (1 << BARRETT_SHIFT) / QLL`. -/
def BARRETT_MULTIPLIER : UInt64 := ((1 : UInt64) <<< BARRETT_SHIFT.toUInt64) / QLL

/-- algebra.rs:74-77 `small_reduce`: `x - Q.ct_select(&0, x.ct_lt(&Q))`.
`a.ct_select(&b, c)` returns `b` iff `c` (ctutils 0.4.8 `CtSelect`). -/
def smallReduce (x : UInt16) : UInt16 := x - (if x < Q then 0 else Q)

/-- algebra.rs:79-85 `barrett_reduce(x: u32) -> u16`. -/
def barrettReduce (x : UInt32) : UInt16 :=
  let x : UInt64 := x.toUInt64
  let product := x * BARRETT_MULTIPLIER
  let quotient := product >>> BARRETT_SHIFT.toUInt64
  let remainder := x - quotient * QLL
  smallReduce (trunc64to16 remainder)

/-- algebra.rs:134-136 `Neg for Elem`. -/
def elemNeg (a : UInt16) : UInt16 := smallReduce (Q - a)
/-- algebra.rs:142-144 `Add for Elem`. -/
def elemAdd (a b : UInt16) : UInt16 := smallReduce (a + b)
/-- algebra.rs:150-152 `Sub for Elem`. -/
def elemSub (a b : UInt16) : UInt16 := smallReduce (a + Q - b)
/-- algebra.rs:158-163 `Mul for Elem`. -/
def elemMul (a b : UInt16) : UInt16 := barrettReduce (a.toUInt32 * b.toUInt32)

/-! ## `ml-kem/src/compress.rs` -/

/-- compress.rs:18 `POW2_HALF: u32 = 1 << (D - 1)`. -/
def POW2_HALF (d : Nat) : UInt32 := (1 : UInt32) <<< (d - 1).toUInt32
/-- compress.rs:19 `MASK: u16 = (1 << D) - 1`. -/
def MASK (d : Nat) : UInt16 := ((1 : UInt16) <<< d.toUInt16) - 1
/-- compress.rs:20 `DIV_SHIFT = 34`. -/
def DIV_SHIFT : Nat := 34
/-- compress.rs:22 `DIV_MUL: u64 = (1 << DIV_SHIFT) / QLL`. -/
def DIV_MUL : UInt64 := ((1 : UInt64) <<< DIV_SHIFT.toUInt64) / QLL
/-- compress.rs:39 `Q_HALF: u64 = (QLL + 1) >> 1`. -/
def Q_HALF : UInt64 := (QLL + 1) >>> 1

/-- The `u64` intermediate of compress.rs:41 before the final `>> DIV_SHIFT`. -/
def compressProd (d : Nat) (x : UInt16) : UInt64 :=
  ((x.toUInt64 <<< d.toUInt64) + Q_HALF) * DIV_MUL

/-- compress.rs:38-45 `Elem::compress::<D>`. -/
def compress (d : Nat) (x : UInt16) : UInt16 :=
  let y := compressProd d x >>> DIV_SHIFT.toUInt64
  let y : UInt16 := trunc64to16 y
  y &&& MASK d

/-- The `u32` intermediate of compress.rs:50 before `>> D`. -/
def decompressSum (d : Nat) (x : UInt16) : UInt32 := (x.toUInt32 * QL) + POW2_HALF d

/-- compress.rs:48-53 `Elem::decompress::<D>`. -/
def decompress (d : Nat) (x : UInt16) : UInt16 :=
  trunc32to16 (decompressSum d x >>> d.toUInt32)

/-! ## `module-lattice/src/encoding.rs` — `byte_encode` / `byte_decode` for `D = U12`
For `D = 12`: `ValueStep = lcm(12,8)/12 = 2`, `ByteStep = lcm(12,8)/8 = 3`, so each loop
iteration maps 2 coefficients ↔ 3 bytes. -/

/-- `u128::from_le_bytes(xb)` with `xb = [b0, b1, b2, 0, …, 0]` (encoding.rs:125-128). -/
def fromLeBytes3 (b0 b1 b2 : UInt8) : BitVec 128 :=
  BitVec.ofNat 128 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat)

/-- Byte `i` of `x.to_le_bytes()` (encoding.rs:106). -/
def leByte (x : BitVec 128) (i : Nat) : UInt8 := UInt8.ofNat (x >>> (8 * i)).toNat

/-- encoding.rs:118 `mask = (1 << D) - 1` in `F::Int = u16`. -/
def mask12 : UInt16 := ((1 : UInt16) <<< 12) - 1

/-- encoding.rs:129-139 inner loop body for `D = 12`, coefficient index `j`. -/
def decodeCoeff (x : BitVec 128) (j : Nat) : UInt16 :=
  let val := trunc128to16 (x >>> (12 * j))
  let v := val &&& mask12
  smallReduce v           -- `if D::USIZE == 12 { vj.0 = F::small_reduce(vj.0) }`

/-- encoding.rs:115-143 `byte_decode::<_, U12>` on one 3-byte chunk. -/
def byteDecode12 (b0 b1 b2 : UInt8) : UInt16 × UInt16 :=
  let x := fromLeBytes3 b0 b1 b2
  (decodeCoeff x 0, decodeCoeff x 1)

/-- encoding.rs:91-111 `byte_encode::<_, U12>` on one 2-coefficient chunk. -/
def byteEncode12 (v0 v1 : UInt16) : UInt8 × UInt8 × UInt8 :=
  let x : BitVec 128 := 0
  let x := x ||| (BitVec.ofNat 128 v0.toNat <<< (12 * 0))
  let x := x ||| (BitVec.ofNat 128 v1.toNat <<< (12 * 1))
  (leByte x 0, leByte x 1, leByte x 2)

/-- pke.rs:222-255 `EncryptionKey::from_bytes` modulus check, restricted to the `t_hat` part:
`P::encode_u12(&P::decode_u12(t_hat_enc)) != *t_hat_enc ⇒ Err(InvalidKey)`.
The encoded vector is the concatenation of its 3-byte groups (byte-array equality = groupwise). -/
def ekCheck (groups : List (UInt8 × UInt8 × UInt8)) : Bool :=
  groups.map (fun g => let (a, b) := byteDecode12 g.1 g.2.1 g.2.2; byteEncode12 a b) == groups

/-! ## `ml-kem/src/algebra/montgomery.rs` (signed, `Int` model) -/

/-- Two's-complement truncation to `i16` (Rust `as i16` / `wrapping_*` result). -/
def wrap16 (v : Int) : Int := (v + 32768) % 65536 - 32768

def QI : Int := 3329
/-- montgomery.rs:12 `QINV: i16 = -3327` (`q^-1 mod 2^16`). -/
def QINV : Int := -3327

/-- montgomery.rs:88-91 `montgomery_reduce(a: i32) -> i16`. -/
def montgomeryReduce (a : Int) : Int :=
  let t := wrap16 (wrap16 a * QINV)        -- (a as i16).wrapping_mul(QINV)
  wrap16 ((a - t * QI) / 2 ^ 16)           -- ((a - i32::from(t) * i32::from(Q)) >> 16) as i16

/-- montgomery.rs:105-107 `mulhi(a, b) = ((i32::from(a) * i32::from(b)) >> 16) as i16`. -/
def mulhi (a b : Int) : Int := wrap16 ((a * b) / 2 ^ 16)

/-- montgomery.rs:110-112 `qinv_multiple(b) = b.wrapping_mul(QINV)`. -/
def qinvMultiple (b : Int) : Int := wrap16 (b * QINV)

/-- montgomery.rs:117-119 `fqmul_const(a, b, b_qinv)`. (`-` on `i16`: non-wrapping.) -/
def fqmulConst (a b bQinv : Int) : Int := mulhi a b - mulhi (wrap16 (a * bQinv)) QI

/-- montgomery.rs:127 `V = ((1 << 26) + Q / 2) / Q`. -/
def V : Int := (2 ^ 26 + QI / 2) / QI

/-- montgomery.rs:125-130 `barrett_reduce(a: i16) -> i16`. -/
def barrettReduce16 (a : Int) : Int :=
  let t := (mulhi a V + 2 ^ 9) / 2 ^ 10    -- (mulhi(a, V) + (1 << 9)) >> 10
  wrap16 (a - wrap16 (t * QI))             -- a.wrapping_sub(t.wrapping_mul(Q))

/-- `i16 & i16` (two's complement bitwise and). -/
def and16 (a b : Int) : Int := (BitVec.ofInt 16 a &&& BitVec.ofInt 16 b).toInt

/-- montgomery.rs:138-142 `canonicalize`, one lane: `(f + ((f >> 15) & Q)) as u16`. -/
def canonicalize (f : Int) : Nat :=
  let mask := f / 2 ^ 15                   -- f >> 15
  let r := f + and16 mask QI               -- i16 `+` (non-wrapping)
  (r % 65536).toNat                        -- `as u16`

/-- montgomery.rs:160-162 `signed(x) = x.0 as i16`. -/
def signed (x : UInt16) : Int := wrap16 x.toNat

/-- montgomery.rs:145-149 `add`, one lane. -/
def mAdd (a b : UInt16) : Nat := canonicalize (signed a + signed b - QI)
/-- montgomery.rs:152-156 `sub`, one lane. -/
def mSub (a b : UInt16) : Nat := canonicalize (signed a - signed b)

/-- montgomery.rs:285-292 accumulation of `c0[i]` over `K` terms, one lane:
`c0 += a0 * b0 + a1 * b1_gamma` (`i32`, non-wrapping). Returns all partial sums. -/
def accPartials : List (Int × Int × Int × Int) → Int → List Int
  | [], acc => [acc]
  | (a0, b0, a1, b1) :: ts, acc => acc :: accPartials ts (acc + (a0 * b0 + a1 * b1))

end Rust
