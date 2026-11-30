namespace WebPKI.IP

abbrev Byte := BitVec 8

private theorem distribute (a b m : BitVec w) :
    (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> decide

theorem byteMasked (a b m : Byte) :
    (a ^^^ b) &&& m = 0 ↔ a &&& m = b &&& m := by
  rw [distribute]
  exact BitVec.xor_eq_zero_iff

theorem ipv4Masked (a b m : BitVec 32) :
    (a ^^^ b) &&& m = 0 ↔ a &&& m = b &&& m := by
  rw [distribute]
  exact BitVec.xor_eq_zero_iff

theorem ipv6Masked (a b m : BitVec 128) :
    (a ^^^ b) &&& m = 0 ↔ a &&& m = b &&& m := by
  rw [distribute]
  exact BitVec.xor_eq_zero_iff

def maskByteOK (seenZero : Bool) (m : Byte) : Bool :=
  (~~~m).clz.toNat + m.ctz.toNat == 8 && (!seenZero || m == 0)

theorem maskBytePrefixes : ∀ m : Byte, maskByteOK false m =
    [0,128,192,224,240,248,252,254,255].contains m := by decide

theorem afterZero : ∀ m : Byte, maskByteOK true m = (m == 0) := by decide

structure Octet where
  addr : Byte
  base : Byte
  mask : Byte

inductive Result where
  | matched (value : Bool)
  | invalidMask
  | badDer
  deriving DecidableEq

def scan (seenZero : Bool) : List Octet → Result
  | [] => .matched true
  | x :: xs =>
    if !maskByteOK seenZero x.mask then .invalidMask
    else if (x.addr ^^^ x.base) &&& x.mask != 0 then .matched false
    else scan (seenZero || x.mask != 255) xs

def canonical (seenZero : Bool) : List Octet → Bool
  | [] => true
  | x :: xs => maskByteOK seenZero x.mask && canonical (seenZero || x.mask != 255) xs

theorem matched_iff (xs : List Octet) (seen : Bool) :
    scan seen xs = .matched true ↔ canonical seen xs ∧
      ∀ x ∈ xs, x.addr &&& x.mask = x.base &&& x.mask := by
  induction xs generalizing seen with
  | nil => simp [scan, canonical]
  | cons x xs ih =>
    by_cases ok : maskByteOK seen x.mask = true
    · by_cases eq : (x.addr ^^^ x.base) &&& x.mask = 0#8
      · have masked := (byteMasked ..).mp eq
        simp [scan, canonical, ok, eq, masked, ih]
      · have different := mt (byteMasked ..).mpr eq
        simp [scan, canonical, ok, eq, different]
    · simp [scan, canonical, ok]

theorem scanCanonical (xs : List Octet) (seen : Bool) (ok : canonical seen xs) :
    scan seen xs = .matched (xs.all fun x => x.addr &&& x.mask == x.base &&& x.mask) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨valid, rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases eq : (x.addr ^^^ x.base) &&& x.mask = 0#8
    · have same := (byteMasked ..).mp eq
      simp [scan, valid, eq, same]
      exact ih _ rest
    · have different := mt (byteMasked ..).mpr eq
      simp [scan, valid, eq, different]

def octets (addr base mask : List Byte) : List Octet :=
  List.zipWith (fun a (b,m) => ⟨a,b,m⟩) addr (base.zip mask)

def check (addr constraint : List Byte) : Result :=
  let n := addr.length
  if n != 4 && n != 16 then .badDer
  else if constraint.length != 8 && constraint.length != 32 then .invalidMask
  else if constraint.length != 2*n then .matched false
  else scan false (octets addr (constraint.take n) (constraint.drop n))

private theorem zipMasked (a b m : List Byte) (hab : a.length = b.length)
    (ham : a.length = m.length) :
    (∀ x ∈ octets a b m, x.addr &&& x.mask = x.base &&& x.mask) ↔
      List.zipWith (· &&& ·) a m = List.zipWith (· &&& ·) b m := by
  induction a generalizing b m with
  | nil => cases b <;> simp_all [octets] <;> omega
  | cons v vs ih =>
    cases b <;> cases m <;> simp_all [octets]

theorem checkMatched (a b m : List Byte) (family : a.length = 4 ∨ a.length = 16)
    (hb : b.length = a.length) (hm : m.length = a.length) :
    check a (b ++ m) = .matched true ↔ canonical false (octets a b m) ∧
      List.zipWith (· &&& ·) a m = List.zipWith (· &&& ·) b m := by
  have halves : check a (b ++ m) = scan false (octets a b m) := by
    rcases family with v | v <;> simp [check, hb, hm, v]
  rw [halves, matched_iff, zipMasked a b m hb.symm hm.symm]

theorem invalidAtCursor (x : Octet) (xs : List Octet) (seen : Bool)
    (invalid : maskByteOK seen x.mask = false) : scan seen (x :: xs) = .invalidMask := by
  simp [scan, invalid]

theorem mismatchStops (x : Octet) (xs : List Octet) (seen : Bool)
    (ok : maskByteOK seen x.mask = true) (ne : x.addr &&& x.mask ≠ x.base &&& x.mask) :
    scan seen (x :: xs) = .matched false := by
  have h : (x.addr ^^^ x.base) &&& x.mask ≠ 0#8 := mt (byteMasked ..).mp ne
  simp [scan, ok, h]

theorem badAddressLength (a c : List Byte) (h₄ : a.length ≠ 4) (h₆ : a.length ≠ 16) :
    check a c = .badDer := by simp [check, h₄, h₆]

theorem badConstraintLength (a c : List Byte) (ha : a.length = 4 ∨ a.length = 16)
    (h₈ : c.length ≠ 8) (h₃₂ : c.length ≠ 32) : check a c = .invalidMask := by
  rcases ha with h | h <;> simp [check, h, h₈, h₃₂]

theorem familyMismatch (a c : List Byte)
    (h : (a.length = 4 ∧ c.length = 32) ∨ (a.length = 16 ∧ c.length = 8)) :
    check a c = .matched false := by
  rcases h with ⟨ha,hc⟩ | ⟨ha,hc⟩ <;> simp [check, ha, hc]

theorem hostBitsIgnored : check [0,0,0,0] [0,0,0,1,255,255,255,254] = .matched true := by decide

end WebPKI.IP
