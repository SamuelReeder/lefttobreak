import TypeSystem.MallLeaves
/-!
# Combinator non-malleability proofs and top-level soundness theorem

Proves `MallSound` for all 8 Miniscript combinators (`andV`, `andB`, `orB`, `orD`,
`orC`, `orI`, `andOr`, `thresh`), combines them with `MallLeaves` into
`malleability_sound`, and packages correctness, operational non-malleability
(`s / f / e / m`), and `Type::sanity_checks` into `miniscript_type_soundness`.
-/
namespace TypeSystem

/-! ### Key-disjointness helpers -/

private theorem decRaw_nil : decRaw [] = 0 := rfl

private theorem disjoint_of_nodup_append {α : Type} {xs ys : List α} (h : (xs ++ ys).Nodup) :
    xs.Nodup ∧ ys.Nodup ∧ (∀ a ∈ xs, a ∉ ys) ∧ (∀ a ∈ ys, a ∉ xs) := by
  have ⟨hx, hy, hxy⟩ := List.nodup_append.mp h
  exact ⟨hx, hy, fun a ha hb => hxy a ha a hb rfl, fun a hb ha => hxy a ha a hb rfl⟩

private theorem sat_congr_union_left {E : Env} (hE : EnvM E) {x y : Ms} {tx : Ty}
    (htx : typeOf x = some tx) {Bx By : Elem → Prop}
    (hBy : ∀ k, By k → k ∈ keysOf y) (hdisj : ∀ k ∈ keysOf x, k ∉ keysOf y) {W : List Elem} :
    Sat (restrictEnv E (fun k => Bx k ∨ By k)) x tx.corr.base W ↔
      Sat (restrictEnv E Bx) x tx.corr.base W :=
  Sat_congr hE htx fun k hk =>
    ⟨fun h => h.elim id (fun h2 => absurd (hBy k h2) (hdisj k hk)), Or.inl⟩

private theorem sat_congr_union_right {E : Env} (hE : EnvM E) {x y : Ms} {ty : Ty}
    (hty : typeOf y = some ty) {Bx By : Elem → Prop}
    (hBx : ∀ k, Bx k → k ∈ keysOf x) (hdisj : ∀ k ∈ keysOf y, k ∉ keysOf x) {W : List Elem} :
    Sat (restrictEnv E (fun k => Bx k ∨ By k)) y ty.corr.base W ↔
      Sat (restrictEnv E By) y ty.corr.base W :=
  Sat_congr hE hty fun k hk =>
    ⟨fun h => h.elim (fun h1 => absurd (hBx k h1) (hdisj k hk)) id, Or.inr⟩

/-! ### `and_v` -/

private theorem mall_andV {E : Env} (hE : EnvM E) {x y : Ms} {tx ty : Ty}
    (htx : typeOf x = some tx) (hty : typeOf y = some ty)
    (hbx : tx.corr.base = .V) (hby : ty.corr.base = .B ∨ ty.corr.base = .K ∨ ty.corr.base = .V)
    (hnd : (keysOf x ++ keysOf y).Nodup)
    {dx dy : Dissat} {sx sy : Bool}
    (mx : MallSound E x .V dx sx) (my : MallSound E y ty.corr.base dy sy) :
    MallSound E (.andV x y) ty.corr.base
      (match sx, dy with | _, .none => .none | true, _ => .none | _, _ => .unknown)
      (sx || sy) := by
  have ⟨_, _, hxy, hyx⟩ := disjoint_of_nodup_append hnd
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.andV x y) ty.corr.base W ↔
      ∃ Wx Wy, W = Wx ++ Wy ∧ Sat (restrictEnv E A) x .V Wx ∧
        Sat (restrictEnv E A) y ty.corr.base Wy := fun A W => by
    have sxC := (correctness_sound (hE.restrict A).toEnvC x tx htx).toV hbx
    rcases hby with h | h | h <;> rw [h]
    · have syC := (correctness_sound (hE.restrict A).toEnvC y ty hty).toB h
      constructor
      · rintro ⟨v, hfr, hv⟩
        have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
          Option.bind_eq_some_iff] at h0
        obtain ⟨R, h1, h2⟩ := h0
        obtain ⟨Wx, rest1, hW, hox⟩ := sxC.run W R h1
        have hR : R = rest1 := by simpa using hox.frame.out (by rw [← hW]; exact h1)
        subst hR
        obtain ⟨Wy, vy, rest, hR2, hoy⟩ := syC.run R [v] h2
        have hout := hoy.frame.out (by rw [← hR2]; exact h2)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hR2 hout
        subst hR2; subst hout
        exact ⟨Wx, R, hW, hox.frame, ⟨v, hoy.frame, hv⟩⟩
      · rintro ⟨Wx, Wy, rfl, hfx, v, hfy, hv⟩
        exact ⟨v, fun r => by simp [exec, List.append_assoc, hfx (Wy ++ r), hfy r], hv⟩
    · have syC := (correctness_sound (hE.restrict A).toEnvC y ty hty).toK h
      constructor
      · rintro ⟨Wk, sig, v, hEq, hfr, hne, hsig⟩
        have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
          Option.bind_eq_some_iff] at h0
        obtain ⟨R, h1, h2⟩ := h0
        obtain ⟨Wx, rest1, hW, hox⟩ := sxC.run Wk R h1
        have hR : R = rest1 := by simpa using hox.frame.out (by rw [← hW]; exact h1)
        subst hR
        obtain ⟨Wy, vy, rest, hR2, hoy⟩ := syC.run R [v] h2
        have hout := hoy.frame.out (by rw [← hR2]; exact h2)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hR2 hout
        subst hR2; subst hout
        exact ⟨Wx, R ++ [sig], by rw [hEq, hW, List.append_assoc], hox.frame,
          ⟨R, sig, v, rfl, hoy.frame, hne, hsig⟩⟩
      · rintro ⟨Wx, Wy, rfl, hfx, Wk, sig, v, rfl, hfy, hne, hsig⟩
        exact ⟨Wx ++ Wk, sig, v, by rw [List.append_assoc],
          fun r => by simp [exec, List.append_assoc, hfx (Wk ++ r), hfy r], hne, hsig⟩
    · have syC := (correctness_sound (hE.restrict A).toEnvC y ty hty).toV h
      constructor
      · intro hfr
        have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
          Option.bind_eq_some_iff] at h0
        obtain ⟨R, h1, h2⟩ := h0
        obtain ⟨Wx, rest1, hW, hox⟩ := sxC.run W R h1
        have hR : R = rest1 := by simpa using hox.frame.out (by rw [← hW]; exact h1)
        subst hR
        obtain ⟨Wy, rest, hR2, hoy⟩ := syC.run R [] h2
        have hout := hoy.frame.out (by rw [← hR2]; exact h2)
        have hr : rest = [] := by simpa using hout.symm
        subst hr; simp only [List.append_nil] at hR2; subst hR2
        exact ⟨Wx, R, hW, hox.frame, hoy.frame⟩
      · rintro ⟨Wx, Wy, rfl, hfx, hfy⟩ r
        simp [exec, List.append_assoc, hfx (Wy ++ r), hfy r]
  have dis_split : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.andV x y) ty.corr.base W →
      ∃ Wx Wy, W = Wx ++ Wy ∧ Sat (restrictEnv E A) x .V Wx ∧
        Dis (restrictEnv E A) y ty.corr.base Wy := fun A W hdis => by
    have sxC := (correctness_sound (hE.restrict A).toEnvC x tx htx).toV hbx
    rcases hby with h | h | h <;> rw [h] at hdis ⊢
    · have syC := (correctness_sound (hE.restrict A).toEnvC y ty hty).toB h
      have h0 := hdis []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R, h1, h2⟩ := h0
      obtain ⟨Wx, rest1, hW, hox⟩ := sxC.run W R h1
      have hR : R = rest1 := by simpa using hox.frame.out (by rw [← hW]; exact h1)
      subst hR
      obtain ⟨Wy, vy, rest, hR2, hoy⟩ := syC.run R [[]] h2
      have hout := hoy.frame.out (by rw [← hR2]; exact h2)
      have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
      subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hR2 hout
      subst hR2; subst hout
      exact ⟨Wx, R, hW, hox.frame, hoy.frame⟩
    · have syC := (correctness_sound (hE.restrict A).toEnvC y ty hty).toK h
      obtain ⟨Wk, v, rfl, hfr⟩ := hdis
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R, h1, h2⟩ := h0
      obtain ⟨Wx, rest1, hW, hox⟩ := sxC.run Wk R h1
      have hR : R = rest1 := by simpa using hox.frame.out (by rw [← hW]; exact h1)
      subst hR
      obtain ⟨Wy, vy, rest, hR2, hoy⟩ := syC.run R [v] h2
      have hout := hoy.frame.out (by rw [← hR2]; exact h2)
      have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
      subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hR2 hout
      subst hR2; subst hout
      exact ⟨Wx, R ++ [[]], by rw [hW, List.append_assoc], hox.frame, ⟨R, v, rfl, hoy.frame⟩⟩
    · exact False.elim hdis
  exact {
    signed := fun hs ⟨W, hW⟩ => by
      obtain ⟨Wx, Wy, _, hx, hy⟩ := (sat_iff _ W).mp hW
      rcases Bool.or_eq_true _ _ |>.mp hs with h | h
      · exact mx.signed h ⟨Wx, hx⟩
      · exact my.signed h ⟨Wy, hy⟩
    forced := fun hf ⟨W, hW⟩ => by
      obtain ⟨Wx, Wy, _, hx, hy⟩ := dis_split _ W hW
      cases sx <;> cases dy <;> simp at hf
      · exact my.forced rfl ⟨Wy, hy⟩
      · exact mx.signed rfl ⟨Wx, hx⟩
      · exact mx.signed rfl ⟨Wx, hx⟩
      · exact mx.signed rfl ⟨Wx, hx⟩
    unique := fun hu => by cases sx <;> cases dy <;> simp at hu
    nonMall := fun A ⟨W, hW⟩ => by
      obtain ⟨Wx, Wy, _, hx, hy⟩ := (sat_iff A W).mp hW
      obtain ⟨Bx, Wx0, hBx, hsx0, hux⟩ := mx.nonMall A ⟨Wx, hx⟩
      obtain ⟨By, Wy0, hBy, hsy0, huy⟩ := my.nonMall A ⟨Wy, hy⟩
      let B : Elem → Prop := fun k => Bx k ∨ By k
      have hcongrX : ∀ W', Sat (restrictEnv E B) x .V W' ↔ Sat (restrictEnv E Bx) x .V W' := by
        intro W'; rw [← hbx]
        exact sat_congr_union_left hE htx (fun k hk => (hBy k hk).2) hxy
      have hcongrY : ∀ W', Sat (restrictEnv E B) y ty.corr.base W' ↔
          Sat (restrictEnv E By) y ty.corr.base W' := fun W' =>
        sat_congr_union_right hE hty (fun k hk => (hBx k hk).2) hyx
      refine ⟨B, Wx0 ++ Wy0, fun k hk => ?_,
        (sat_iff B _).mpr ⟨Wx0, Wy0, rfl, (hcongrX Wx0).mpr hsx0, (hcongrY Wy0).mpr hsy0⟩, ?_⟩
      · rcases hk with h1 | h2
        · exact ⟨(hBx k h1).1, by simp [keysOf, (hBx k h1).2]⟩
        · exact ⟨(hBy k h2).1, by simp [keysOf, (hBy k h2).2]⟩
      · intro W' hW'
        obtain ⟨Wx', Wy', rfl, hx', hy'⟩ := (sat_iff B W').mp hW'
        rw [hux Wx' ((hcongrX Wx').mp hx'), huy Wy' ((hcongrY Wy').mp hy')] }

/-! ### `and_b` -/

private theorem opBoolAnd_exec {E : Env} (hE : EnvM E) {x y : Ms} {tx ty : Ty}
    (htx : typeOf x = some tx) (hty : typeOf y = some ty)
    (hbx : tx.corr.base = .B) (hby : ty.corr.base = .W)
    {Wx Wy : List Elem} {vx vy : Elem} {side : Bool}
    (hfx : Frame E x Wx [vx]) (hfy : FrameW E y Wy side vy) :
    ∀ r, exec E (.andB x y) (Wx ++ Wy ++ r) =
      some (encodeNum (boolNum (decRaw vx != 0 && decRaw vy != 0)) :: r) := by
  have hlx : vx.length ≤ 4 := (bw_len_le_4 hE x tx htx).1 hbx Wx vx hfx
  have hly : vy.length ≤ 4 := (bw_len_le_4 hE y ty hty).2 hby Wy side vy hfy
  have hdx : decodeNum vx = some (decRaw vx) := decodeNum_of_len4 hlx
  have hdy : decodeNum vy = some (decRaw vy) := decodeNum_of_len4 hly
  intro r
  simp only [exec, Option.bind_eq_bind, List.append_assoc, hfx (Wy ++ r), Option.bind_some,
    List.singleton_append, hfy vx r, Option.bind_some]
  cases side with
  | false => simp [wOut, opBoolAnd, opNum2, hdx, hdy]
  | true => simp [wOut, opBoolAnd, opNum2, hdx, hdy, Bool.and_comm]

private theorem opBoolOr_exec {E : Env} (hE : EnvM E) {x z : Ms} {tx tz : Ty}
    (htx : typeOf x = some tx) (htz : typeOf z = some tz)
    (hbx : tx.corr.base = .B) (hbz : tz.corr.base = .W)
    {Wx Wz : List Elem} {vx vz : Elem} {side : Bool}
    (hfx : Frame E x Wx [vx]) (hfz : FrameW E z Wz side vz) :
    ∀ r, exec E (.orB x z) (Wx ++ Wz ++ r) =
      some (encodeNum (boolNum (decRaw vx != 0 || decRaw vz != 0)) :: r) := by
  have hlx : vx.length ≤ 4 := (bw_len_le_4 hE x tx htx).1 hbx Wx vx hfx
  have hlz : vz.length ≤ 4 := (bw_len_le_4 hE z tz htz).2 hbz Wz side vz hfz
  have hdx : decodeNum vx = some (decRaw vx) := decodeNum_of_len4 hlx
  have hdz : decodeNum vz = some (decRaw vz) := decodeNum_of_len4 hlz
  intro r
  simp only [exec, Option.bind_eq_bind, List.append_assoc, hfx (Wz ++ r), Option.bind_some,
    List.singleton_append, hfz vx r, Option.bind_some]
  cases side with
  | false => simp [wOut, opBoolOr, opNum2, hdx, hdz]
  | true => simp [wOut, opBoolOr, opNum2, hdx, hdz, Bool.or_comm]

private theorem andB_split {E : Env} (hE : EnvM E) {x y : Ms} {tx ty : Ty}
    (htx : typeOf x = some tx) (hty : typeOf y = some ty)
    (hbx : tx.corr.base = .B) (hby : ty.corr.base = .W)
    {W : List Elem} {v : Elem} (hfr : Frame E (.andB x y) W [v]) :
    ∃ Wx Wy vx vy side, W = Wx ++ Wy ∧
      BOk E x tx.corr Wx vx ∧ WOk E y ty.corr Wy side vy ∧
      ∃ i j, decodeNum vx = some i ∧ decodeNum vy = some j ∧
        v = encodeNum (boolNum (i != 0 && j != 0)) := by
  have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h0
  obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h0
  have sxC := (correctness_sound hE.toEnvC x tx htx).toB hbx
  have syC := (correctness_sound hE.toEnvC y ty hty).toW hby
  obtain ⟨Wx, vx, rest1, hW, hox⟩ := sxC.run W R1 h1
  have hR1 : R1 = vx :: rest1 := hox.frame.out (by rw [← hW]; exact h1); subst hR1
  obtain ⟨Wy, side, vy, rest, hR2, hoy⟩ := syC.run vx rest1 R2 h2
  have hR2' : R2 = wOut side vx vy ++ rest := hoy.frame.out (by rw [← hR2]; exact h2); subst hR2'
  cases side with
  | false =>
    obtain ⟨a, b, ha, hb, hEq⟩ := opNum2_some (f := fun x y => boolNum (x != 0 && y != 0))
      (a := vy) (b := vx) (r := rest) h3
    simp only [List.cons.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    simp only [List.append_nil] at hR2; subst rest1
    exact ⟨Wx, Wy, vx, vy, false, hW, hox, hoy, a, b, ha, hb, rfl⟩
  | true =>
    obtain ⟨a, b, ha, hb, hEq⟩ := opNum2_some (f := fun x y => boolNum (x != 0 && y != 0))
      (a := vx) (b := vy) (r := rest) h3
    simp only [List.cons.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    simp only [List.append_nil] at hR2; subst rest1
    exact ⟨Wx, Wy, vx, vy, true, hW, hox, hoy, b, a, hb, ha, by rw [Bool.and_comm]⟩

private theorem orB_split {E : Env} (hE : EnvM E) {x z : Ms} {tx tz : Ty}
    (htx : typeOf x = some tx) (htz : typeOf z = some tz)
    (hbx : tx.corr.base = .B) (hbz : tz.corr.base = .W)
    {W : List Elem} {v : Elem} (hfr : Frame E (.orB x z) W [v]) :
    ∃ Wx Wz vx vz side, W = Wx ++ Wz ∧
      BOk E x tx.corr Wx vx ∧ WOk E z tz.corr Wz side vz ∧
      ∃ i j, decodeNum vx = some i ∧ decodeNum vz = some j ∧
        v = encodeNum (boolNum (i != 0 || j != 0)) := by
  have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h0
  obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h0
  have sxC := (correctness_sound hE.toEnvC x tx htx).toB hbx
  have szC := (correctness_sound hE.toEnvC z tz htz).toW hbz
  obtain ⟨Wx, vx, rest1, hW, hox⟩ := sxC.run W R1 h1
  have hR1 : R1 = vx :: rest1 := hox.frame.out (by rw [← hW]; exact h1); subst hR1
  obtain ⟨Wz, side, vz, rest, hR2, hoz⟩ := szC.run vx rest1 R2 h2
  have hR2' : R2 = wOut side vx vz ++ rest := hoz.frame.out (by rw [← hR2]; exact h2); subst hR2'
  cases side with
  | false =>
    obtain ⟨a, b, ha, hb, hEq⟩ := opNum2_some (f := fun x y => boolNum (x != 0 || y != 0))
      (a := vz) (b := vx) (r := rest) h3
    simp only [List.cons.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    simp only [List.append_nil] at hR2; subst rest1
    exact ⟨Wx, Wz, vx, vz, false, hW, hox, hoz, a, b, ha, hb, rfl⟩
  | true =>
    obtain ⟨a, b, ha, hb, hEq⟩ := opNum2_some (f := fun x y => boolNum (x != 0 || y != 0))
      (a := vx) (b := vz) (r := rest) h3
    simp only [List.cons.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    simp only [List.append_nil] at hR2; subst rest1
    exact ⟨Wx, Wz, vx, vz, true, hW, hox, hoz, b, a, hb, ha, by rw [Bool.or_comm]⟩

private theorem truthy_false_of_decode_zero {v : Elem} {i : Int}
    (hd : decodeNum v = some i) (hi : i = 0) : truthy v = false := by
  cases ht : truthy v with
  | false => rfl
  | true =>
    have hne := decRaw_ne_zero_of_truthy ht
    rw [decodeNum_some hd, hi] at hne; exact absurd rfl hne

private theorem mall_andB {E : Env} (hE : EnvM E) {x y : Ms} {tx ty : Ty}
    (htx : typeOf x = some tx) (hty : typeOf y = some ty)
    (hbx : tx.corr.base = .B) (hby : ty.corr.base = .W)
    (hnd : (keysOf x ++ keysOf y).Nodup)
    {dx dy : Dissat} {sx sy : Bool}
    (mx : MallSound E x .B dx sx) (my : MallSound E y .W dy sy) :
    MallSound E (.andB x y) .B (Malleability.andBDissat dx dy sx sy) (sx || sy) := by
  have ⟨_, _, hxy, hyx⟩ := disjoint_of_nodup_append hnd
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.andB x y) .B W ↔
      ∃ Wx Wy, W = Wx ++ Wy ∧ Sat (restrictEnv E A) x .B Wx ∧
        Sat (restrictEnv E A) y .W Wy := fun A W => by
    constructor
    · rintro ⟨v, hfr, hv⟩
      obtain ⟨Wx, Wy, vx, vy, side, hW, hox, hoy, i, j, hi, hj, rfl⟩ :=
        andB_split (hE.restrict A) htx hty hbx hby hfr
      rw [encodeNum_bool_truthy] at hv
      have ⟨hi', hj'⟩ : i ≠ 0 ∧ j ≠ 0 := by simpa using hv
      exact ⟨Wx, Wy, hW, ⟨vx, hox.frame, truthy_of_decode hi hi'⟩,
        ⟨side, vy, hoy.frame, truthy_of_decode hj hj'⟩⟩
    · rintro ⟨Wx, Wy, rfl, ⟨vx, hfx, hvx⟩, ⟨side, vy, hfy, hvy⟩⟩
      have hne1 : (decRaw vx != 0) = true := by simp [decRaw_ne_zero_of_truthy hvx]
      have hne2 : (decRaw vy != 0) = true := by simp [decRaw_ne_zero_of_truthy hvy]
      refine ⟨[1], fun r => ?_, by decide⟩
      have h := opBoolAnd_exec (hE.restrict A) htx hty hbx hby hfx hfy r
      simpa [hne1, hne2, boolNum, encodeNum_one] using h
  have dis_split : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.andB x y) .B W →
      ∃ Wx Wy, W = Wx ++ Wy ∧
        ((Dis (restrictEnv E A) x .B Wx ∧ Dis (restrictEnv E A) y .W Wy) ∨
         (Sat (restrictEnv E A) x .B Wx ∧ Dis (restrictEnv E A) y .W Wy) ∨
         (Dis (restrictEnv E A) x .B Wx ∧ Sat (restrictEnv E A) y .W Wy)) := fun A W hfr => by
    obtain ⟨Wx, Wy, vx, vy, side, hW, hox, hoy, i, j, hi, hj, hEq⟩ :=
      andB_split (hE.restrict A) htx hty hbx hby hfr
    have hij : i = 0 ∨ j = 0 := by
      have h := encodeNum_bool_truthy (i != 0 && j != 0)
      rw [← hEq] at h; simp [truthy] at h
      by_cases hi0 : i = 0
      · exact Or.inl hi0
      · exact Or.inr (h hi0)
    cases hvx : truthy vx with
    | false =>
      have hx0 : vx = [] := hox.zero (hE.restrict A).minIf hvx
      subst hx0
      cases hvy : truthy vy with
      | false =>
        have hy0 : vy = [] := hoy.zero (hE.restrict A).minIf hvy
        subst hy0
        exact ⟨Wx, Wy, hW, Or.inl ⟨hox.frame, ⟨side, hoy.frame⟩⟩⟩
      | true =>
        exact ⟨Wx, Wy, hW, Or.inr (Or.inr ⟨hox.frame, ⟨side, vy, hoy.frame, hvy⟩⟩)⟩
    | true =>
      have hi_ne : i ≠ 0 := by rw [← decodeNum_some hi]; exact decRaw_ne_zero_of_truthy hvx
      have hj0 : j = 0 := hij.resolve_left hi_ne
      have hvy : truthy vy = false := truthy_false_of_decode_zero hj hj0
      have hy0 : vy = [] := hoy.zero (hE.restrict A).minIf hvy
      subst hy0
      exact ⟨Wx, Wy, hW, Or.inr (Or.inl ⟨⟨vx, hox.frame, hvx⟩, ⟨side, hoy.frame⟩⟩)⟩
  have dis_of : ∀ (A : Elem → Prop) Wx Wy,
      Dis (restrictEnv E A) x .B Wx → Dis (restrictEnv E A) y .W Wy →
      Dis (restrictEnv E A) (.andB x y) .B (Wx ++ Wy) := fun A Wx Wy hfx ⟨side, hfy⟩ r => by
    have h := opBoolAnd_exec (hE.restrict A) htx hty hbx hby hfx hfy r
    simpa [decRaw_nil, boolNum, encodeNum_zero] using h
  exact {
    signed := fun hs ⟨W, hW⟩ => by
      obtain ⟨Wx, Wy, _, hx, hy⟩ := (sat_iff _ W).mp hW
      rcases Bool.or_eq_true _ _ |>.mp hs with h | h
      · exact mx.signed h ⟨Wx, hx⟩
      · exact my.signed h ⟨Wy, hy⟩
    forced := fun hf ⟨W, hW⟩ => by
      obtain ⟨Wx, Wy, _, hcases⟩ := dis_split _ W hW
      unfold Malleability.andBDissat at hf
      split at hf
      · rename_i h
        rcases hcases with ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨hx, _⟩
        · exact mx.forced h.1 ⟨Wx, hx⟩
        · exact my.forced h.2 ⟨Wy, hy⟩
        · exact mx.forced h.1 ⟨Wx, hx⟩
      · split at hf
        · rename_i h
          rcases hcases with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩
          · exact mx.forced h.1 ⟨Wx, hx⟩
          · exact mx.signed h.2 ⟨Wx, hx⟩
          · exact mx.forced h.1 ⟨Wx, hx⟩
        · split at hf
          · rename_i h
            rcases hcases with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩
            · exact my.forced h.1 ⟨Wy, hy⟩
            · exact my.forced h.1 ⟨Wy, hy⟩
            · exact my.signed h.2 ⟨Wy, hy⟩
          · split at hf
            · split at hf <;> simp at hf
            · simp at hf
    unique := fun hu => by
      have ⟨hdx, hdy, hsx, hsy⟩ : dx = .unique ∧ dy = .unique ∧ sx = true ∧ sy = true := by
        unfold Malleability.andBDissat at hu
        split at hu; · cases hu
        split at hu; · cases hu
        split at hu; · cases hu
        split at hu
        · rename_i hd
          split at hu
          · rename_i hs; simp only [Bool.and_eq_true] at hs; exact ⟨hd.1, hd.2, hs.1, hs.2⟩
          · cases hu
        · cases hu
      obtain ⟨Wx0, hdx0, hux⟩ := mx.unique hdx
      obtain ⟨Wy0, hdy0, huy⟩ := my.unique hdy
      refine ⟨Wx0 ++ Wy0, dis_of _ Wx0 Wy0 hdx0 hdy0, fun W' hW' => ?_⟩
      obtain ⟨Wx', Wy', rfl, hcases⟩ := dis_split _ W' hW'
      rcases hcases with ⟨hx', hy'⟩ | ⟨hx', _⟩ | ⟨_, hy'⟩
      · rw [hux Wx' hx', huy Wy' hy']
      · exact absurd ⟨Wx', hx'⟩ (mx.signed hsx)
      · exact absurd ⟨Wy', hy'⟩ (my.signed hsy)
    nonMall := fun A ⟨W, hW⟩ => by
      obtain ⟨Wx, Wy, _, hx, hy⟩ := (sat_iff A W).mp hW
      obtain ⟨Bx, Wx0, hBx, hsx0, hux⟩ := mx.nonMall A ⟨Wx, hx⟩
      obtain ⟨By, Wy0, hBy, hsy0, huy⟩ := my.nonMall A ⟨Wy, hy⟩
      let B : Elem → Prop := fun k => Bx k ∨ By k
      have hcongrX : ∀ W', Sat (restrictEnv E B) x .B W' ↔ Sat (restrictEnv E Bx) x .B W' := by
        intro W'; rw [← hbx]
        exact sat_congr_union_left hE htx (fun k hk => (hBy k hk).2) hxy
      have hcongrY : ∀ W', Sat (restrictEnv E B) y .W W' ↔ Sat (restrictEnv E By) y .W W' := by
        intro W'; rw [← hby]
        exact sat_congr_union_right hE hty (fun k hk => (hBx k hk).2) hyx
      refine ⟨B, Wx0 ++ Wy0, fun k hk => ?_,
        (sat_iff B _).mpr ⟨Wx0, Wy0, rfl, (hcongrX Wx0).mpr hsx0, (hcongrY Wy0).mpr hsy0⟩, ?_⟩
      · rcases hk with h1 | h2
        · exact ⟨(hBx k h1).1, by simp [keysOf, (hBx k h1).2]⟩
        · exact ⟨(hBy k h2).1, by simp [keysOf, (hBy k h2).2]⟩
      · intro W' hW'
        obtain ⟨Wx', Wy', rfl, hx', hy'⟩ := (sat_iff B W').mp hW'
        rw [hux Wx' ((hcongrX Wx').mp hx'), huy Wy' ((hcongrY Wy').mp hy')] }

/-! ### `or_b` -/

private theorem mall_orB {E : Env} (hE : EnvM E) {x z : Ms} {tx tz : Ty}
    (htx : typeOf x = some tx) (htz : typeOf z = some tz)
    (hbx : tx.corr.base = .B) (hbz : tz.corr.base = .W)
    (hnd : (keysOf x ++ keysOf z).Nodup)
    {sx sz : Bool} (hor : (sx || sz) = true)
    (mx : MallSound E x .B .unique sx) (mz : MallSound E z .W .unique sz) :
    MallSound E (.orB x z) .B .unique (sx && sz) := by
  have ⟨_, _, hxz, hzx⟩ := disjoint_of_nodup_append hnd
  have sat_split : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.orB x z) .B W →
      ∃ Wx Wz, W = Wx ++ Wz ∧
        ((Sat (restrictEnv E A) x .B Wx ∧ Dis (restrictEnv E A) z .W Wz) ∨
         (Dis (restrictEnv E A) x .B Wx ∧ Sat (restrictEnv E A) z .W Wz) ∨
         (Sat (restrictEnv E A) x .B Wx ∧ Sat (restrictEnv E A) z .W Wz)) := fun A W ⟨v, hfr, hv⟩ => by
    obtain ⟨Wx, Wz, vx, vz, side, hW, hox, hoz, i, j, hi, hj, rfl⟩ :=
      orB_split (hE.restrict A) htx htz hbx hbz hfr
    rw [encodeNum_bool_truthy] at hv
    have hij : i ≠ 0 ∨ j ≠ 0 := by simpa using hv
    cases hvx : truthy vx with
    | true =>
      cases hvz : truthy vz with
      | true => exact ⟨Wx, Wz, hW, Or.inr (Or.inr ⟨⟨vx, hox.frame, hvx⟩, ⟨side, vz, hoz.frame, hvz⟩⟩)⟩
      | false =>
        have hz0 : vz = [] := hoz.zero (hE.restrict A).minIf hvz
        subst hz0
        exact ⟨Wx, Wz, hW, Or.inl ⟨⟨vx, hox.frame, hvx⟩, ⟨side, hoz.frame⟩⟩⟩
    | false =>
      have hx0 : vx = [] := hox.zero (hE.restrict A).minIf hvx
      subst hx0
      have hi0 : i = 0 := by have := decodeNum_some hi; simp [decRaw_nil] at this; exact this.symm
      have hjne : j ≠ 0 := hij.resolve_left (by simp [hi0])
      exact ⟨Wx, Wz, hW, Or.inr (Or.inl ⟨hox.frame, ⟨side, vz, hoz.frame, truthy_of_decode hj hjne⟩⟩)⟩
  have sat_left : ∀ (A : Elem → Prop) Wx Wz,
      Sat (restrictEnv E A) x .B Wx → Dis (restrictEnv E A) z .W Wz →
      Sat (restrictEnv E A) (.orB x z) .B (Wx ++ Wz) := fun A Wx Wz ⟨vx, hfx, hvx⟩ ⟨side, hfz⟩ => by
    have hne : (decRaw vx != 0) = true := by simp [decRaw_ne_zero_of_truthy hvx]
    refine ⟨[1], fun r => ?_, by decide⟩
    have h := opBoolOr_exec (hE.restrict A) htx htz hbx hbz hfx hfz r
    simpa [hne, boolNum, encodeNum_one] using h
  have sat_right : ∀ (A : Elem → Prop) Wx Wz,
      Dis (restrictEnv E A) x .B Wx → Sat (restrictEnv E A) z .W Wz →
      Sat (restrictEnv E A) (.orB x z) .B (Wx ++ Wz) := fun A Wx Wz hfx ⟨side, vz, hfz, hvz⟩ => by
    have hne : (decRaw vz != 0) = true := by simp [decRaw_ne_zero_of_truthy hvz]
    refine ⟨[1], fun r => ?_, by decide⟩
    have h := opBoolOr_exec (hE.restrict A) htx htz hbx hbz hfx hfz r
    simpa [hne, boolNum, encodeNum_one] using h
  have dis_iff : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.orB x z) .B W ↔
      ∃ Wx Wz, W = Wx ++ Wz ∧ Dis (restrictEnv E A) x .B Wx ∧ Dis (restrictEnv E A) z .W Wz := fun A W => by
    constructor
    · intro hfr
      obtain ⟨Wx, Wz, vx, vz, side, hW, hox, hoz, i, j, hi, hj, hEq⟩ :=
        orB_split (hE.restrict A) htx htz hbx hbz hfr
      have ⟨hi0, hj0⟩ : i = 0 ∧ j = 0 := by
        have h := encodeNum_bool_truthy (i != 0 || j != 0)
        rw [← hEq] at h; simp [truthy] at h; exact h
      have hvx : truthy vx = false := truthy_false_of_decode_zero hi hi0
      have hvz : truthy vz = false := truthy_false_of_decode_zero hj hj0
      have hx0 : vx = [] := hox.zero (hE.restrict A).minIf hvx
      have hz0 : vz = [] := hoz.zero (hE.restrict A).minIf hvz
      subst hx0; subst hz0
      exact ⟨Wx, Wz, hW, hox.frame, ⟨side, hoz.frame⟩⟩
    · rintro ⟨Wx, Wz, rfl, hfx, ⟨side, hfz⟩⟩ r
      have h := opBoolOr_exec (hE.restrict A) htx htz hbx hbz hfx hfz r
      simpa [decRaw_nil, boolNum, encodeNum_zero] using h
  obtain ⟨Wx_dis, hdx_dis, hux_dis⟩ := mx.unique rfl
  obtain ⟨Wz_dis, hdz_dis, huz_dis⟩ := mz.unique rfl
  have use_left : ∀ (A : Elem → Prop),
      (∃ Wx, Sat (restrictEnv E A) x .B Wx) → (¬ ∃ Wz, Sat (zeroEnv E) z .W Wz) →
      ∃ B W, (∀ k, B k → A k ∧ k ∈ keysOf (.orB x z)) ∧
        Sat (restrictEnv E B) (.orB x z) .B W ∧
        ∀ W', Sat (restrictEnv E B) (.orB x z) .B W' → W' = W := fun A hsatx hnoz => by
    obtain ⟨Bx, Wx0, hBx, hsx0, hux⟩ := mx.nonMall A hsatx
    have hdisj : ∀ k ∈ keysOf z, ¬ Bx k := fun k hk hB => hzx k hk (hBx k hB).2
    have hzs : ∀ Wz, Sat (restrictEnv E Bx) z .W Wz ↔ Sat (zeroEnv E) z .W Wz := by
      intro Wz; rw [← hbz]; exact Sat_zero_of_disjoint hE htz hdisj
    have hzd : ∀ Wz, Dis (restrictEnv E Bx) z .W Wz ↔ Dis (zeroEnv E) z .W Wz := by
      intro Wz; rw [← hbz]; exact Dis_zero_of_disjoint hE htz hdisj
    refine ⟨Bx, Wx0 ++ Wz_dis, fun k hk => ⟨(hBx k hk).1, by simp [keysOf, (hBx k hk).2]⟩,
      sat_left Bx Wx0 Wz_dis hsx0 ((hzd Wz_dis).mpr hdz_dis), fun W' hW' => ?_⟩
    obtain ⟨Wx', Wz', rfl, hcases⟩ := sat_split Bx W' hW'
    rcases hcases with ⟨hx', hz'⟩ | ⟨_, hz'⟩ | ⟨_, hz'⟩
    · rw [hux Wx' hx', huz_dis Wz' ((hzd Wz').mp hz')]
    · exact absurd ⟨Wz', (hzs Wz').mp hz'⟩ hnoz
    · exact absurd ⟨Wz', (hzs Wz').mp hz'⟩ hnoz
  have use_right : ∀ (A : Elem → Prop),
      (∃ Wz, Sat (restrictEnv E A) z .W Wz) → (¬ ∃ Wx, Sat (zeroEnv E) x .B Wx) →
      ∃ B W, (∀ k, B k → A k ∧ k ∈ keysOf (.orB x z)) ∧
        Sat (restrictEnv E B) (.orB x z) .B W ∧
        ∀ W', Sat (restrictEnv E B) (.orB x z) .B W' → W' = W := fun A hsatz hnox => by
    obtain ⟨Bz, Wz0, hBz, hsz0, huz⟩ := mz.nonMall A hsatz
    have hdisj : ∀ k ∈ keysOf x, ¬ Bz k := fun k hk hB => hxz k hk (hBz k hB).2
    have hxs : ∀ Wx, Sat (restrictEnv E Bz) x .B Wx ↔ Sat (zeroEnv E) x .B Wx := by
      intro Wx; rw [← hbx]; exact Sat_zero_of_disjoint hE htx hdisj
    have hxd : ∀ Wx, Dis (restrictEnv E Bz) x .B Wx ↔ Dis (zeroEnv E) x .B Wx := by
      intro Wx; rw [← hbx]; exact Dis_zero_of_disjoint hE htx hdisj
    refine ⟨Bz, Wx_dis ++ Wz0, fun k hk => ⟨(hBz k hk).1, by simp [keysOf, (hBz k hk).2]⟩,
      sat_right Bz Wx_dis Wz0 ((hxd Wx_dis).mpr hdx_dis) hsz0, fun W' hW' => ?_⟩
    obtain ⟨Wx', Wz', rfl, hcases⟩ := sat_split Bz W' hW'
    rcases hcases with ⟨hx', _⟩ | ⟨hx', hz'⟩ | ⟨hx', _⟩
    · exact absurd ⟨Wx', (hxs Wx').mp hx'⟩ hnox
    · rw [hux_dis Wx' ((hxd Wx').mp hx'), huz Wz' hz']
    · exact absurd ⟨Wx', (hxs Wx').mp hx'⟩ hnox
  exact {
    signed := fun hs ⟨W, hW⟩ => by
      have ⟨hsx, hsz⟩ := Bool.and_eq_true _ _ |>.mp hs
      obtain ⟨Wx, Wz, _, hcases⟩ := sat_split _ W hW
      rcases hcases with ⟨hx, _⟩ | ⟨_, hz⟩ | ⟨hx, _⟩
      · exact mx.signed hsx ⟨Wx, hx⟩
      · exact mz.signed hsz ⟨Wz, hz⟩
      · exact mx.signed hsx ⟨Wx, hx⟩
    forced := fun hf => by cases hf
    unique := fun _ => ⟨Wx_dis ++ Wz_dis, (dis_iff _ _).mpr ⟨Wx_dis, Wz_dis, rfl, hdx_dis, hdz_dis⟩,
      fun W' hW' => by
        obtain ⟨Wx', Wz', rfl, hx', hz'⟩ := (dis_iff _ W').mp hW'
        rw [hux_dis Wx' hx', huz_dis Wz' hz']⟩
    nonMall := fun A ⟨W, hW⟩ => by
      by_cases hzx0 : ∃ Wx, Sat (zeroEnv E) x .B Wx
      · have hsz : sz = true := by
          cases hsx : sx with
          | true => exact absurd hzx0 (mx.signed hsx)
          | false => simpa [hsx] using hor
        obtain ⟨B, W0, hB, hsat, huniq⟩ := use_left (fun _ => False) hzx0 (mz.signed hsz)
        exact ⟨B, W0, fun k hk => False.elim (hB k hk).1, hsat, huniq⟩
      · by_cases hzz0 : ∃ Wz, Sat (zeroEnv E) z .W Wz
        · have hsx : sx = true := by
            cases hsz : sz with
            | true => exact absurd hzz0 (mz.signed hsz)
            | false => simpa [hsz] using hor
          obtain ⟨B, W0, hB, hsat, huniq⟩ := use_right (fun _ => False) hzz0 (mx.signed hsx)
          exact ⟨B, W0, fun k hk => False.elim (hB k hk).1, hsat, huniq⟩
        · obtain ⟨Wx, Wz, _, hcases⟩ := sat_split A W hW
          rcases hcases with ⟨hx, _⟩ | ⟨_, hz⟩ | ⟨hx, _⟩
          · exact use_left A ⟨Wx, hx⟩ hzz0
          · exact use_right A ⟨Wz, hz⟩ hzx0
          · exact use_left A ⟨Wx, hx⟩ hzz0 }

/-! ### `or_d` -/

private theorem mall_orD {E : Env} (hE : EnvM E) {x z : Ms} {tx tz : Ty}
    (htx : typeOf x = some tx) (htz : typeOf z = some tz)
    (hbx : tx.corr.base = .B) (hbz : tz.corr.base = .B) (hux : tx.corr.unit = true)
    (hnd : (keysOf x ++ keysOf z).Nodup)
    {dz : Dissat} {sx sz : Bool} (hor : (sx || sz) = true)
    (mx : MallSound E x .B .unique sx) (mz : MallSound E z .B dz sz) :
    MallSound E (.orD x z) .B dz (sx && sz) := by
  have ⟨_, _, hxz, hzx⟩ := disjoint_of_nodup_append hnd
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.orD x z) .B W ↔
      Sat (restrictEnv E A) x .B W ∨
      ∃ Wx Wz, W = Wx ++ Wz ∧ Dis (restrictEnv E A) x .B Wx ∧
        Sat (restrictEnv E A) z .B Wz := fun A W => by
    have sxC := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbx
    have szC := (correctness_sound (hE.restrict A).toEnvC z tz htz).toB hbz
    constructor
    · rintro ⟨v, hfr, hv⟩
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h0
      obtain ⟨Wx, vx, rest1, hW, hox⟩ := sxC.run W R1 h1
      have hR1 : R1 = vx :: rest1 := hox.frame.out (by rw [← hW]; exact h1); subst hR1
      cases hvx : truthy vx with
      | true =>
        simp only [opIfDup, hvx, ↓reduceIte, Option.some.injEq] at h2; subst h2
        have hv1 : vx = [1] := hox.unit hux hvx; subst hv1
        rw [branch_true] at h3
        simp only [Option.some.injEq] at h3
        have hr : rest1 = [] := by have := congrArg List.length h3; simp at this; exact this
        subst hr; rw [List.append_nil] at hW; subst hW
        exact Or.inl ⟨[1], hox.frame, hvx⟩
      | false =>
        have hx0 : vx = [] := hox.zero (hE.restrict A).minIf hvx; subst hx0
        simp only [opIfDup, hvx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2; subst h2
        rw [branch_false] at h3
        obtain ⟨Wz, vz, rest, hR2, hoz⟩ := szC.run rest1 [v] h3
        have hout := hoz.frame.out (by rw [← hR2]; exact h3)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hR2 hout
        subst hR2; subst hout
        exact Or.inr ⟨Wx, rest1, hW, hox.frame, ⟨v, hoz.frame, hv⟩⟩
    · rintro (⟨v, hfx, hv⟩ | ⟨Wx, Wz, rfl, hfx, ⟨v, hfz, hv⟩⟩)
      · have h0 := hfx []; rw [List.append_nil] at h0
        obtain ⟨Wx, vx, rest, hW, hox⟩ := sxC.run W [v] h0
        have hout := hox.frame.out (by rw [← hW]; exact h0)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hout
        subst hW; subst hout
        have hv1 : v = [1] := hox.unit hux hv; subst hv1
        exact ⟨[1], fun r => by simp [exec, hfx r, opIfDup, truthy, branch_true], by decide⟩
      · exact ⟨v, fun r => by
          simp [exec, List.append_assoc, hfx (Wz ++ r), opIfDup, truthy, branch_false, hfz r], hv⟩
  have dis_iff : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.orD x z) .B W ↔
      ∃ Wx Wz, W = Wx ++ Wz ∧ Dis (restrictEnv E A) x .B Wx ∧
        Dis (restrictEnv E A) z .B Wz := fun A W => by
    have sxC := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbx
    have szC := (correctness_sound (hE.restrict A).toEnvC z tz htz).toB hbz
    constructor
    · intro hfr
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h0
      obtain ⟨Wx, vx, rest1, hW, hox⟩ := sxC.run W R1 h1
      have hR1 : R1 = vx :: rest1 := hox.frame.out (by rw [← hW]; exact h1); subst hR1
      cases hvx : truthy vx with
      | true =>
        simp only [opIfDup, hvx, ↓reduceIte, Option.some.injEq] at h2; subst h2
        have hv1 : vx = [1] := hox.unit hux hvx; subst hv1
        rw [branch_true] at h3; simp at h3
      | false =>
        have hx0 : vx = [] := hox.zero (hE.restrict A).minIf hvx; subst hx0
        simp only [opIfDup, hvx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2; subst h2
        rw [branch_false] at h3
        obtain ⟨Wz, vz, rest, hR2, hoz⟩ := szC.run rest1 [[]] h3
        have hout := hoz.frame.out (by rw [← hR2]; exact h3)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hR2 hout
        subst hR2; subst hout
        exact ⟨Wx, rest1, hW, hox.frame, hoz.frame⟩
    · rintro ⟨Wx, Wz, rfl, hfx, hfz⟩ r
      simp [exec, List.append_assoc, hfx (Wz ++ r), opIfDup, truthy, branch_false, hfz r]
  obtain ⟨Wx_dis, hdx_dis, hux_dis⟩ := mx.unique rfl
  have use_left : ∀ (A : Elem → Prop),
      (∃ Wx, Sat (restrictEnv E A) x .B Wx) → (¬ ∃ Wz, Sat (zeroEnv E) z .B Wz) →
      ∃ B W, (∀ k, B k → A k ∧ k ∈ keysOf (.orD x z)) ∧
        Sat (restrictEnv E B) (.orD x z) .B W ∧
        ∀ W', Sat (restrictEnv E B) (.orD x z) .B W' → W' = W := fun A hsatx hnoz => by
    obtain ⟨Bx, Wx0, hBx, hsx0, hux⟩ := mx.nonMall A hsatx
    have hdisj : ∀ k ∈ keysOf z, ¬ Bx k := fun k hk hB => hzx k hk (hBx k hB).2
    have hzs : ∀ Wz, Sat (restrictEnv E Bx) z .B Wz ↔ Sat (zeroEnv E) z .B Wz := by
      intro Wz; rw [← hbz]; exact Sat_zero_of_disjoint hE htz hdisj
    refine ⟨Bx, Wx0, fun k hk => ⟨(hBx k hk).1, by simp [keysOf, (hBx k hk).2]⟩,
      (sat_iff Bx Wx0).mpr (Or.inl hsx0), fun W' hW' => ?_⟩
    rcases (sat_iff Bx W').mp hW' with hx' | ⟨_, Wz', _, _, hz'⟩
    · exact hux W' hx'
    · exact absurd ⟨Wz', (hzs Wz').mp hz'⟩ hnoz
  have use_right : ∀ (A : Elem → Prop),
      (∃ Wz, Sat (restrictEnv E A) z .B Wz) → (¬ ∃ Wx, Sat (zeroEnv E) x .B Wx) →
      ∃ B W, (∀ k, B k → A k ∧ k ∈ keysOf (.orD x z)) ∧
        Sat (restrictEnv E B) (.orD x z) .B W ∧
        ∀ W', Sat (restrictEnv E B) (.orD x z) .B W' → W' = W := fun A hsatz hnox => by
    obtain ⟨Bz, Wz0, hBz, hsz0, huz⟩ := mz.nonMall A hsatz
    have hdisj : ∀ k ∈ keysOf x, ¬ Bz k := fun k hk hB => hxz k hk (hBz k hB).2
    have hxs : ∀ Wx, Sat (restrictEnv E Bz) x .B Wx ↔ Sat (zeroEnv E) x .B Wx := by
      intro Wx; rw [← hbx]; exact Sat_zero_of_disjoint hE htx hdisj
    have hxd : ∀ Wx, Dis (restrictEnv E Bz) x .B Wx ↔ Dis (zeroEnv E) x .B Wx := by
      intro Wx; rw [← hbx]; exact Dis_zero_of_disjoint hE htx hdisj
    refine ⟨Bz, Wx_dis ++ Wz0, fun k hk => ⟨(hBz k hk).1, by simp [keysOf, (hBz k hk).2]⟩,
      (sat_iff Bz _).mpr (Or.inr ⟨Wx_dis, Wz0, rfl, (hxd Wx_dis).mpr hdx_dis, hsz0⟩), fun W' hW' => ?_⟩
    rcases (sat_iff Bz W').mp hW' with hx' | ⟨Wx', Wz', rfl, hx', hz'⟩
    · exact absurd ⟨W', (hxs W').mp hx'⟩ hnox
    · rw [hux_dis Wx' ((hxd Wx').mp hx'), huz Wz' hz']
  exact {
    signed := fun hs ⟨W, hW⟩ => by
      have ⟨hsx, hsz⟩ := Bool.and_eq_true _ _ |>.mp hs
      rcases (sat_iff _ W).mp hW with hx | ⟨_, Wz, _, _, hz⟩
      · exact mx.signed hsx ⟨W, hx⟩
      · exact mz.signed hsz ⟨Wz, hz⟩
    forced := fun hf ⟨W, hW⟩ => by
      obtain ⟨_, Wz, _, _, hz⟩ := (dis_iff _ W).mp hW
      exact mz.forced hf ⟨Wz, hz⟩
    unique := fun hu => by
      obtain ⟨Wz0, hdz0, huz⟩ := mz.unique hu
      refine ⟨Wx_dis ++ Wz0, (dis_iff _ _).mpr ⟨Wx_dis, Wz0, rfl, hdx_dis, hdz0⟩, fun W' hW' => ?_⟩
      obtain ⟨Wx', Wz', rfl, hx', hz'⟩ := (dis_iff _ W').mp hW'
      rw [hux_dis Wx' hx', huz Wz' hz']
    nonMall := fun A ⟨W, hW⟩ => by
      by_cases hzx0 : ∃ Wx, Sat (zeroEnv E) x .B Wx
      · have hsz : sz = true := by
          cases hsx : sx with
          | true => exact absurd hzx0 (mx.signed hsx)
          | false => simpa [hsx] using hor
        obtain ⟨B, W0, hB, hsat, huniq⟩ := use_left (fun _ => False) hzx0 (mz.signed hsz)
        exact ⟨B, W0, fun k hk => False.elim (hB k hk).1, hsat, huniq⟩
      · by_cases hzz0 : ∃ Wz, Sat (zeroEnv E) z .B Wz
        · have hsx : sx = true := by
            cases hsz : sz with
            | true => exact absurd hzz0 (mz.signed hsz)
            | false => simpa [hsz] using hor
          obtain ⟨B, W0, hB, hsat, huniq⟩ := use_right (fun _ => False) hzz0 (mx.signed hsx)
          exact ⟨B, W0, fun k hk => False.elim (hB k hk).1, hsat, huniq⟩
        · rcases (sat_iff A W).mp hW with hx | ⟨_, Wz, _, _, hz⟩
          · exact use_left A ⟨W, hx⟩ hzz0
          · exact use_right A ⟨Wz, hz⟩ hzx0 }

/-! ### `or_c` -/

private theorem mall_orC {E : Env} (hE : EnvM E) {x z : Ms} {tx tz : Ty}
    (htx : typeOf x = some tx) (htz : typeOf z = some tz)
    (hbx : tx.corr.base = .B) (hbz : tz.corr.base = .V) (hux : tx.corr.unit = true)
    (hnd : (keysOf x ++ keysOf z).Nodup)
    {dz : Dissat} {sx sz : Bool} (hor : (sx || sz) = true)
    (mx : MallSound E x .B .unique sx) (mz : MallSound E z .V dz sz) :
    MallSound E (.orC x z) .V .none (sx && sz) := by
  have ⟨_, _, hxz, hzx⟩ := disjoint_of_nodup_append hnd
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.orC x z) .V W ↔
      Sat (restrictEnv E A) x .B W ∨
      ∃ Wx Wz, W = Wx ++ Wz ∧ Dis (restrictEnv E A) x .B Wx ∧
        Sat (restrictEnv E A) z .V Wz := fun A W => by
    have sxC := (correctness_sound (hE.restrict A).toEnvC x tx htx).toB hbx
    have szC := (correctness_sound (hE.restrict A).toEnvC z tz htz).toV hbz
    constructor
    · intro hfr
      have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at h0
      obtain ⟨R1, h1, h2⟩ := h0
      obtain ⟨Wx, vx, rest1, hW, hox⟩ := sxC.run W R1 h1
      have hR1 : R1 = vx :: rest1 := hox.frame.out (by rw [← hW]; exact h1); subst hR1
      cases hvx : truthy vx with
      | true =>
        have hv1 : vx = [1] := hox.unit hux hvx; subst hv1
        rw [branch_true] at h2; simp only [Option.some.injEq] at h2; subst h2
        rw [List.append_nil] at hW; subst hW
        exact Or.inl ⟨[1], hox.frame, hvx⟩
      | false =>
        have hx0 : vx = [] := hox.zero (hE.restrict A).minIf hvx; subst hx0
        rw [branch_false] at h2
        obtain ⟨Wz, rest, hR2, hoz⟩ := szC.run rest1 [] h2
        have hout := hoz.frame.out (by rw [← hR2]; exact h2)
        have hr : rest = [] := by simpa using hout.symm
        subst hr; simp only [List.append_nil] at hR2; subst hR2
        exact Or.inr ⟨Wx, rest1, hW, hox.frame, hoz.frame⟩
    · rintro (⟨v, hfx, hv⟩ | ⟨Wx, Wz, rfl, hfx, hfz⟩)
      · have h0 := hfx []; rw [List.append_nil] at h0
        obtain ⟨Wx, vx, rest, hW, hox⟩ := sxC.run W [v] h0
        have hout := hox.frame.out (by rw [← hW]; exact h0)
        have hr : rest = [] := by have := congrArg List.length hout; simp at this; exact this
        subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW hout
        subst hW; subst hout
        have hv1 : v = [1] := hox.unit hux hv; subst hv1
        intro r; simp [exec, hfx r, branch_true]
      · intro r; simp [exec, List.append_assoc, hfx (Wz ++ r), branch_false, hfz r]
  obtain ⟨Wx_dis, hdx_dis, hux_dis⟩ := mx.unique rfl
  have use_left : ∀ (A : Elem → Prop),
      (∃ Wx, Sat (restrictEnv E A) x .B Wx) → (¬ ∃ Wz, Sat (zeroEnv E) z .V Wz) →
      ∃ B W, (∀ k, B k → A k ∧ k ∈ keysOf (.orC x z)) ∧
        Sat (restrictEnv E B) (.orC x z) .V W ∧
        ∀ W', Sat (restrictEnv E B) (.orC x z) .V W' → W' = W := fun A hsatx hnoz => by
    obtain ⟨Bx, Wx0, hBx, hsx0, hux⟩ := mx.nonMall A hsatx
    have hdisj : ∀ k ∈ keysOf z, ¬ Bx k := fun k hk hB => hzx k hk (hBx k hB).2
    have hzs : ∀ Wz, Sat (restrictEnv E Bx) z .V Wz ↔ Sat (zeroEnv E) z .V Wz := by
      intro Wz; rw [← hbz]; exact Sat_zero_of_disjoint hE htz hdisj
    refine ⟨Bx, Wx0, fun k hk => ⟨(hBx k hk).1, by simp [keysOf, (hBx k hk).2]⟩,
      (sat_iff Bx Wx0).mpr (Or.inl hsx0), fun W' hW' => ?_⟩
    rcases (sat_iff Bx W').mp hW' with hx' | ⟨_, Wz', _, _, hz'⟩
    · exact hux W' hx'
    · exact absurd ⟨Wz', (hzs Wz').mp hz'⟩ hnoz
  have use_right : ∀ (A : Elem → Prop),
      (∃ Wz, Sat (restrictEnv E A) z .V Wz) → (¬ ∃ Wx, Sat (zeroEnv E) x .B Wx) →
      ∃ B W, (∀ k, B k → A k ∧ k ∈ keysOf (.orC x z)) ∧
        Sat (restrictEnv E B) (.orC x z) .V W ∧
        ∀ W', Sat (restrictEnv E B) (.orC x z) .V W' → W' = W := fun A hsatz hnox => by
    obtain ⟨Bz, Wz0, hBz, hsz0, huz⟩ := mz.nonMall A hsatz
    have hdisj : ∀ k ∈ keysOf x, ¬ Bz k := fun k hk hB => hxz k hk (hBz k hB).2
    have hxs : ∀ Wx, Sat (restrictEnv E Bz) x .B Wx ↔ Sat (zeroEnv E) x .B Wx := by
      intro Wx; rw [← hbx]; exact Sat_zero_of_disjoint hE htx hdisj
    have hxd : ∀ Wx, Dis (restrictEnv E Bz) x .B Wx ↔ Dis (zeroEnv E) x .B Wx := by
      intro Wx; rw [← hbx]; exact Dis_zero_of_disjoint hE htx hdisj
    refine ⟨Bz, Wx_dis ++ Wz0, fun k hk => ⟨(hBz k hk).1, by simp [keysOf, (hBz k hk).2]⟩,
      (sat_iff Bz _).mpr (Or.inr ⟨Wx_dis, Wz0, rfl, (hxd Wx_dis).mpr hdx_dis, hsz0⟩), fun W' hW' => ?_⟩
    rcases (sat_iff Bz W').mp hW' with hx' | ⟨Wx', Wz', rfl, hx', hz'⟩
    · exact absurd ⟨W', (hxs W').mp hx'⟩ hnox
    · rw [hux_dis Wx' ((hxd Wx').mp hx'), huz Wz' hz']
  exact {
    signed := fun hs ⟨W, hW⟩ => by
      have ⟨hsx, hsz⟩ := Bool.and_eq_true _ _ |>.mp hs
      rcases (sat_iff _ W).mp hW with hx | ⟨_, Wz, _, _, hz⟩
      · exact mx.signed hsx ⟨W, hx⟩
      · exact mz.signed hsz ⟨Wz, hz⟩
    forced := fun _ ⟨_, h⟩ => h
    unique := fun hu => by cases hu
    nonMall := fun A ⟨W, hW⟩ => by
      by_cases hzx0 : ∃ Wx, Sat (zeroEnv E) x .B Wx
      · have hsz : sz = true := by
          cases hsx : sx with
          | true => exact absurd hzx0 (mx.signed hsx)
          | false => simpa [hsx] using hor
        obtain ⟨B, W0, hB, hsat, huniq⟩ := use_left (fun _ => False) hzx0 (mz.signed hsz)
        exact ⟨B, W0, fun k hk => False.elim (hB k hk).1, hsat, huniq⟩
      · by_cases hzz0 : ∃ Wz, Sat (zeroEnv E) z .V Wz
        · have hsx : sx = true := by
            cases hsz : sz with
            | true => exact absurd hzz0 (mz.signed hsz)
            | false => simpa [hsz] using hor
          obtain ⟨B, W0, hB, hsat, huniq⟩ := use_right (fun _ => False) hzz0 (mx.signed hsx)
          exact ⟨B, W0, fun k hk => False.elim (hB k hk).1, hsat, huniq⟩
        · rcases (sat_iff A W).mp hW with hx | ⟨_, Wz, _, _, hz⟩
          · exact use_left A ⟨W, hx⟩ hzz0
          · exact use_right A ⟨Wz, hz⟩ hzx0 }

/-! ### `or_i` -/

private theorem orI_frame_iff {E : Env} (hE : EnvM E) {x z : Ms} {W out : List Elem} :
    Frame E (.orI x z) W out ↔
      (∃ Wx, W = [1] :: Wx ∧ Frame E x Wx out) ∨
      (∃ Wz, W = [] :: Wz ∧ Frame E z Wz out) := by
  constructor
  · intro hfr
    have h0 := hfr []; rw [List.append_nil] at h0
    cases W with
    | nil => simp [exec, branch] at h0
    | cons c W' =>
      obtain ⟨_, _, hEq, hmi, _⟩ := branch_some h0
      simp only [List.cons.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
      rcases hmi hE.minIf with rfl | rfl
      · exact Or.inr ⟨W', rfl, fun r => by simpa [exec, branch_false] using hfr r⟩
      · exact Or.inl ⟨W', rfl, fun r => by simpa [exec, branch_true] using hfr r⟩
  · rintro (⟨Wx, rfl, hfx⟩ | ⟨Wz, rfl, hfz⟩) r
    · simp [exec, branch_true, hfx r]
    · simp [exec, branch_false, hfz r]

private theorem mall_orI {E : Env} (hE : EnvM E) {x z : Ms} {tx tz : Ty}
    (htx : typeOf x = some tx) (htz : typeOf z = some tz)
    (hb : tx.corr.base = tz.corr.base)
    (hbv : tx.corr.base = .B ∨ tx.corr.base = .K ∨ tx.corr.base = .V)
    (hnd : (keysOf x ++ keysOf z).Nodup)
    {dx dz : Dissat} {sx sz : Bool} (hor : (sx || sz) = true)
    (mx : MallSound E x tx.corr.base dx sx) (mz : MallSound E z tx.corr.base dz sz) :
    MallSound E (.orI x z) tx.corr.base
      (match dx, dz with
       | .none, .none => .none
       | .unique, .none => .unique
       | .none, .unique => .unique
       | _, _ => .unknown)
      (sx && sz) := by
  have ⟨_, _, hxz, hzx⟩ := disjoint_of_nodup_append hnd
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.orI x z) tx.corr.base W ↔
      (∃ Wx, W = [1] :: Wx ∧ Sat (restrictEnv E A) x tx.corr.base Wx) ∨
      (∃ Wz, W = [] :: Wz ∧ Sat (restrictEnv E A) z tx.corr.base Wz) := fun A W => by
    rcases hbv with h | h | h <;> rw [h]
    · constructor
      · rintro ⟨v, hfr, hv⟩
        rcases (orI_frame_iff (hE.restrict A)).mp hfr with ⟨Wx, rfl, hfx⟩ | ⟨Wz, rfl, hfz⟩
        · exact Or.inl ⟨Wx, rfl, v, hfx, hv⟩
        · exact Or.inr ⟨Wz, rfl, v, hfz, hv⟩
      · rintro (⟨Wx, rfl, v, hfx, hv⟩ | ⟨Wz, rfl, v, hfz, hv⟩)
        · exact ⟨v, (orI_frame_iff (hE.restrict A)).mpr (Or.inl ⟨Wx, rfl, hfx⟩), hv⟩
        · exact ⟨v, (orI_frame_iff (hE.restrict A)).mpr (Or.inr ⟨Wz, rfl, hfz⟩), hv⟩
    · constructor
      · rintro ⟨Wk, sig, v, rfl, hfr, hne, hsig⟩
        rcases (orI_frame_iff (hE.restrict A)).mp hfr with ⟨Wx, rfl, hfx⟩ | ⟨Wz, rfl, hfz⟩
        · exact Or.inl ⟨Wx ++ [sig], rfl, Wx, sig, v, rfl, hfx, hne, hsig⟩
        · exact Or.inr ⟨Wz ++ [sig], rfl, Wz, sig, v, rfl, hfz, hne, hsig⟩
      · rintro (⟨_, rfl, Wx, sig, v, rfl, hfx, hne, hsig⟩ | ⟨_, rfl, Wz, sig, v, rfl, hfz, hne, hsig⟩)
        · exact ⟨[1] :: Wx, sig, v, rfl,
            (orI_frame_iff (hE.restrict A)).mpr (Or.inl ⟨Wx, rfl, hfx⟩), hne, hsig⟩
        · exact ⟨[] :: Wz, sig, v, rfl,
            (orI_frame_iff (hE.restrict A)).mpr (Or.inr ⟨Wz, rfl, hfz⟩), hne, hsig⟩
    · exact orI_frame_iff (hE.restrict A)
  have dis_iff : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.orI x z) tx.corr.base W ↔
      (∃ Wx, W = [1] :: Wx ∧ Dis (restrictEnv E A) x tx.corr.base Wx) ∨
      (∃ Wz, W = [] :: Wz ∧ Dis (restrictEnv E A) z tx.corr.base Wz) := fun A W => by
    rcases hbv with h | h | h <;> rw [h]
    · exact orI_frame_iff (hE.restrict A)
    · constructor
      · rintro ⟨Wk, v, rfl, hfr⟩
        rcases (orI_frame_iff (hE.restrict A)).mp hfr with ⟨Wx, rfl, hfx⟩ | ⟨Wz, rfl, hfz⟩
        · exact Or.inl ⟨Wx ++ [[]], rfl, Wx, v, rfl, hfx⟩
        · exact Or.inr ⟨Wz ++ [[]], rfl, Wz, v, rfl, hfz⟩
      · rintro (⟨_, rfl, Wx, v, rfl, hfx⟩ | ⟨_, rfl, Wz, v, rfl, hfz⟩)
        · exact ⟨[1] :: Wx, v, rfl, (orI_frame_iff (hE.restrict A)).mpr (Or.inl ⟨Wx, rfl, hfx⟩)⟩
        · exact ⟨[] :: Wz, v, rfl, (orI_frame_iff (hE.restrict A)).mpr (Or.inr ⟨Wz, rfl, hfz⟩)⟩
    · simp [Dis]
  have use_left : ∀ (A : Elem → Prop),
      (∃ Wx, Sat (restrictEnv E A) x tx.corr.base Wx) →
      (¬ ∃ Wz, Sat (zeroEnv E) z tx.corr.base Wz) →
      ∃ B W, (∀ k, B k → A k ∧ k ∈ keysOf (.orI x z)) ∧
        Sat (restrictEnv E B) (.orI x z) tx.corr.base W ∧
        ∀ W', Sat (restrictEnv E B) (.orI x z) tx.corr.base W' → W' = W := fun A hsatx hnoz => by
    obtain ⟨Bx, Wx0, hBx, hsx0, hux⟩ := mx.nonMall A hsatx
    have hdisj : ∀ k ∈ keysOf z, ¬ Bx k := fun k hk hB => hzx k hk (hBx k hB).2
    have hzs : ∀ Wz, Sat (restrictEnv E Bx) z tx.corr.base Wz ↔
        Sat (zeroEnv E) z tx.corr.base Wz := by
      intro Wz; rw [hb]; exact Sat_zero_of_disjoint hE htz hdisj
    refine ⟨Bx, [1] :: Wx0, fun k hk => ⟨(hBx k hk).1, by simp [keysOf, (hBx k hk).2]⟩,
      (sat_iff Bx _).mpr (Or.inl ⟨Wx0, rfl, hsx0⟩), fun W' hW' => ?_⟩
    rcases (sat_iff Bx W').mp hW' with ⟨Wx', rfl, hx'⟩ | ⟨Wz', _, hz'⟩
    · rw [hux Wx' hx']
    · exact absurd ⟨Wz', (hzs Wz').mp hz'⟩ hnoz
  have use_right : ∀ (A : Elem → Prop),
      (∃ Wz, Sat (restrictEnv E A) z tx.corr.base Wz) →
      (¬ ∃ Wx, Sat (zeroEnv E) x tx.corr.base Wx) →
      ∃ B W, (∀ k, B k → A k ∧ k ∈ keysOf (.orI x z)) ∧
        Sat (restrictEnv E B) (.orI x z) tx.corr.base W ∧
        ∀ W', Sat (restrictEnv E B) (.orI x z) tx.corr.base W' → W' = W := fun A hsatz hnox => by
    obtain ⟨Bz, Wz0, hBz, hsz0, huz⟩ := mz.nonMall A hsatz
    have hdisj : ∀ k ∈ keysOf x, ¬ Bz k := fun k hk hB => hxz k hk (hBz k hB).2
    have hxs : ∀ Wx, Sat (restrictEnv E Bz) x tx.corr.base Wx ↔
        Sat (zeroEnv E) x tx.corr.base Wx := fun Wx => Sat_zero_of_disjoint hE htx hdisj
    refine ⟨Bz, [] :: Wz0, fun k hk => ⟨(hBz k hk).1, by simp [keysOf, (hBz k hk).2]⟩,
      (sat_iff Bz _).mpr (Or.inr ⟨Wz0, rfl, hsz0⟩), fun W' hW' => ?_⟩
    rcases (sat_iff Bz W').mp hW' with ⟨Wx', _, hx'⟩ | ⟨Wz', rfl, hz'⟩
    · exact absurd ⟨Wx', (hxs Wx').mp hx'⟩ hnox
    · rw [huz Wz' hz']
  exact {
    signed := fun hs ⟨W, hW⟩ => by
      have ⟨hsx, hsz⟩ := Bool.and_eq_true _ _ |>.mp hs
      rcases (sat_iff _ W).mp hW with ⟨Wx, _, hx⟩ | ⟨Wz, _, hz⟩
      · exact mx.signed hsx ⟨Wx, hx⟩
      · exact mz.signed hsz ⟨Wz, hz⟩
    forced := fun hf ⟨W, hW⟩ => by
      have ⟨hdx, hdz⟩ : dx = .none ∧ dz = .none := by
        cases dx <;> cases dz <;> simp at hf; exact ⟨rfl, rfl⟩
      rcases (dis_iff _ W).mp hW with ⟨Wx, _, hx⟩ | ⟨Wz, _, hz⟩
      · exact mx.forced hdx ⟨Wx, hx⟩
      · exact mz.forced hdz ⟨Wz, hz⟩
    unique := fun hu => by
      cases dx <;> cases dz <;> simp at hu
      · obtain ⟨Wz0, hdz0, huz⟩ := mz.unique rfl
        refine ⟨[] :: Wz0, (dis_iff _ _).mpr (Or.inr ⟨Wz0, rfl, hdz0⟩), fun W' hW' => ?_⟩
        rcases (dis_iff _ W').mp hW' with ⟨Wx', _, hx'⟩ | ⟨Wz', rfl, hz'⟩
        · exact absurd ⟨Wx', hx'⟩ (mx.forced rfl)
        · rw [huz Wz' hz']
      · obtain ⟨Wx0, hdx0, hux⟩ := mx.unique rfl
        refine ⟨[1] :: Wx0, (dis_iff _ _).mpr (Or.inl ⟨Wx0, rfl, hdx0⟩), fun W' hW' => ?_⟩
        rcases (dis_iff _ W').mp hW' with ⟨Wx', rfl, hx'⟩ | ⟨Wz', _, hz'⟩
        · rw [hux Wx' hx']
        · exact absurd ⟨Wz', hz'⟩ (mz.forced rfl)
    nonMall := fun A ⟨W, hW⟩ => by
      by_cases hzx0 : ∃ Wx, Sat (zeroEnv E) x tx.corr.base Wx
      · have hsz : sz = true := by
          cases hsx : sx with
          | true => exact absurd hzx0 (mx.signed hsx)
          | false => simpa [hsx] using hor
        obtain ⟨B, W0, hB, hsat, huniq⟩ := use_left (fun _ => False) hzx0 (mz.signed hsz)
        exact ⟨B, W0, fun k hk => False.elim (hB k hk).1, hsat, huniq⟩
      · by_cases hzz0 : ∃ Wz, Sat (zeroEnv E) z tx.corr.base Wz
        · have hsx : sx = true := by
            cases hsz : sz with
            | true => exact absurd hzz0 (mz.signed hsz)
            | false => simpa [hsz] using hor
          obtain ⟨B, W0, hB, hsat, huniq⟩ := use_right (fun _ => False) hzz0 (mx.signed hsx)
          exact ⟨B, W0, fun k hk => False.elim (hB k hk).1, hsat, huniq⟩
        · rcases (sat_iff A W).mp hW with ⟨Wx, _, hx⟩ | ⟨Wz, _, hz⟩
          · exact use_left A ⟨Wx, hx⟩ hzz0
          · exact use_right A ⟨Wz, hz⟩ hzx0 }

/-! ### `andor` -/

private theorem andOr_frame_iff {E : Env} (hE : EnvM E) {x y z : Ms} {tx ty tz : Ty}
    (htx : typeOf x = some tx) (hty : typeOf y = some ty) (htz : typeOf z = some tz)
    (hbx : tx.corr.base = .B) (hux : tx.corr.unit = true)
    (hby : ty.corr.base = tz.corr.base)
    (hbv : ty.corr.base = .B ∨ ty.corr.base = .K ∨ ty.corr.base = .V)
    {W out : List Elem} (hout : match ty.corr.base with | .V => out = [] | _ => ∃ v, out = [v]) :
    Frame E (.andOr x y z) W out ↔
      (∃ Wx Wy, W = Wx ++ Wy ∧ Sat E x .B Wx ∧ Frame E y Wy out) ∨
      (∃ Wx Wz, W = Wx ++ Wz ∧ Dis E x .B Wx ∧ Frame E z Wz out) := by
  have sxC := (correctness_sound hE.toEnvC x tx htx).toB hbx
  have run_branch : ∀ {φ : Ms} {tφ : Ty}, typeOf φ = some tφ → tφ.corr.base = ty.corr.base →
      ∀ {R : Stack}, exec E φ R = some out → Frame E φ R out := fun {φ tφ} htφ hbφ {R} hex => by
    rcases hbv with h | h | h
    · rw [h] at hbφ hout; obtain ⟨v, rfl⟩ := hout
      have sb := (correctness_sound hE.toEnvC φ tφ htφ).toB hbφ
      obtain ⟨W', v', rest, hR, hok⟩ := sb.run R [v] hex
      have ho := hok.frame.out (by rw [← hR]; exact hex)
      have hr : rest = [] := by have := congrArg List.length ho; simp at this; exact this
      subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hR ho
      subst hR; subst ho; exact hok.frame
    · rw [h] at hbφ hout; obtain ⟨v, rfl⟩ := hout
      have sk := (correctness_sound hE.toEnvC φ tφ htφ).toK hbφ
      obtain ⟨W', v', rest, hR, hok⟩ := sk.run R [v] hex
      have ho := hok.frame.out (by rw [← hR]; exact hex)
      have hr : rest = [] := by have := congrArg List.length ho; simp at this; exact this
      subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hR ho
      subst hR; subst ho; exact hok.frame
    · rw [h] at hbφ hout; subst hout
      have sv := (correctness_sound hE.toEnvC φ tφ htφ).toV hbφ
      obtain ⟨W', rest, hR, hok⟩ := sv.run R [] hex
      have ho := hok.frame.out (by rw [← hR]; exact hex)
      have hr : rest = [] := by simpa using ho.symm
      subst hr; simp only [List.append_nil] at hR; subst hR; exact hok.frame
  constructor
  · intro hfr
    have h0 := hfr []; simp only [exec, List.append_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h0
    obtain ⟨R1, h1, h2⟩ := h0
    obtain ⟨Wx, vx, rest1, hW, hox⟩ := sxC.run W R1 h1
    have hR1 : R1 = vx :: rest1 := hox.frame.out (by rw [← hW]; exact h1); subst hR1
    cases hvx : truthy vx with
    | true =>
      have hv1 : vx = [1] := hox.unit hux hvx; subst hv1
      rw [branch_true] at h2
      exact Or.inl ⟨Wx, rest1, hW, ⟨[1], hox.frame, hvx⟩, run_branch hty rfl h2⟩
    | false =>
      have hx0 : vx = [] := hox.zero hE.minIf hvx; subst hx0
      rw [branch_false] at h2
      exact Or.inr ⟨Wx, rest1, hW, hox.frame, run_branch htz hby.symm h2⟩
  · rintro (⟨Wx, Wy, rfl, ⟨vx, hfx, hvx⟩, hfy⟩ | ⟨Wx, Wz, rfl, hfx, hfz⟩)
    · have h0 := hfx []; rw [List.append_nil] at h0
      obtain ⟨Wx', vx', rest, hW, hox⟩ := sxC.run Wx [vx] h0
      have ho := hox.frame.out (by rw [← hW]; exact h0)
      have hr : rest = [] := by have := congrArg List.length ho; simp at this; exact this
      subst hr; simp only [List.append_nil, List.cons.injEq, and_true] at hW ho
      subst hW; subst ho
      have hv1 : vx = [1] := hox.unit hux hvx; subst hv1
      intro r; simp [exec, List.append_assoc, hfx (Wy ++ r), branch_true, hfy r]
    · intro r; simp [exec, List.append_assoc, hfx (Wz ++ r), branch_false, hfz r]

private theorem mall_andOr {E : Env} (hE : EnvM E) {x y z : Ms} {tx ty tz : Ty}
    (htx : typeOf x = some tx) (hty : typeOf y = some ty) (htz : typeOf z = some tz)
    (hbx : tx.corr.base = .B) (hux : tx.corr.unit = true)
    (hbyz : ty.corr.base = tz.corr.base)
    (hbv : ty.corr.base = .B ∨ ty.corr.base = .K ∨ ty.corr.base = .V)
    (hnd : (keysOf x ++ keysOf y ++ keysOf z).Nodup)
    {dy dz : Dissat} {sx sy sz : Bool} (hor : (sx || sy || sz) = true)
    (mx : MallSound E x .B .unique sx)
    (my : MallSound E y ty.corr.base dy sy) (mz : MallSound E z ty.corr.base dz sz) :
    MallSound E (.andOr x y z) ty.corr.base
      (match sx, dy, dz with
       | _, .none, .unique => .unique
       | true, _, .unique => .unique
       | _, .none, .none => .none
       | true, _, .none => .none
       | _, _, _ => .unknown)
      ((sx || sy) && sz) := by
  have ⟨hxy_nd, _, hxyz, hzxy⟩ := disjoint_of_nodup_append hnd
  have ⟨_, _, hxy, hyx⟩ := disjoint_of_nodup_append hxy_nd
  have hxz : ∀ k ∈ keysOf x, k ∉ keysOf z := fun k hk => hxyz k (by simp [hk])
  have hyz : ∀ k ∈ keysOf y, k ∉ keysOf z := fun k hk => hxyz k (by simp [hk])
  have hzx : ∀ k ∈ keysOf z, k ∉ keysOf x := fun k hk hx => hzxy k hk (by simp [hx])
  have hzy : ∀ k ∈ keysOf z, k ∉ keysOf y := fun k hk hy => hzxy k hk (by simp [hy])
  have sat_iff : ∀ (A : Elem → Prop) W,
      Sat (restrictEnv E A) (.andOr x y z) ty.corr.base W ↔
      (∃ Wx Wy, W = Wx ++ Wy ∧ Sat (restrictEnv E A) x .B Wx ∧
        Sat (restrictEnv E A) y ty.corr.base Wy) ∨
      (∃ Wx Wz, W = Wx ++ Wz ∧ Dis (restrictEnv E A) x .B Wx ∧
        Sat (restrictEnv E A) z ty.corr.base Wz) := fun A W => by
    rcases id hbv with h | h | h
    · rw [h]
      constructor
      · rintro ⟨v, hfr, hv⟩
        rcases (andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv
          (by rw [h]; exact ⟨v, rfl⟩)).mp hfr with ⟨Wx, Wy, rfl, hx, hfy⟩ | ⟨Wx, Wz, rfl, hx, hfz⟩
        · exact Or.inl ⟨Wx, Wy, rfl, hx, v, hfy, hv⟩
        · exact Or.inr ⟨Wx, Wz, rfl, hx, v, hfz, hv⟩
      · rintro (⟨Wx, Wy, rfl, hx, v, hfy, hv⟩ | ⟨Wx, Wz, rfl, hx, v, hfz, hv⟩)
        · exact ⟨v, (andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv
            (by rw [h]; exact ⟨v, rfl⟩)).mpr (Or.inl ⟨Wx, Wy, rfl, hx, hfy⟩), hv⟩
        · exact ⟨v, (andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv
            (by rw [h]; exact ⟨v, rfl⟩)).mpr (Or.inr ⟨Wx, Wz, rfl, hx, hfz⟩), hv⟩
    · rw [h]
      constructor
      · rintro ⟨Wk, sig, v, rfl, hfr, hne, hsig⟩
        rcases (andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv
          (by rw [h]; exact ⟨v, rfl⟩)).mp hfr with ⟨Wx, Wy, rfl, hx, hfy⟩ | ⟨Wx, Wz, rfl, hx, hfz⟩
        · exact Or.inl ⟨Wx, Wy ++ [sig], by rw [List.append_assoc], hx, Wy, sig, v, rfl, hfy, hne, hsig⟩
        · exact Or.inr ⟨Wx, Wz ++ [sig], by rw [List.append_assoc], hx, Wz, sig, v, rfl, hfz, hne, hsig⟩
      · rintro (⟨Wx, _, rfl, hx, Wy, sig, v, rfl, hfy, hne, hsig⟩ | ⟨Wx, _, rfl, hx, Wz, sig, v, rfl, hfz, hne, hsig⟩)
        · exact ⟨Wx ++ Wy, sig, v, by rw [List.append_assoc],
            (andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv
              (by rw [h]; exact ⟨v, rfl⟩)).mpr (Or.inl ⟨Wx, Wy, rfl, hx, hfy⟩), hne, hsig⟩
        · exact ⟨Wx ++ Wz, sig, v, by rw [List.append_assoc],
            (andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv
              (by rw [h]; exact ⟨v, rfl⟩)).mpr (Or.inr ⟨Wx, Wz, rfl, hx, hfz⟩), hne, hsig⟩
    · rw [h]
      exact andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv (by rw [h])
  have dis_iff : ∀ (A : Elem → Prop) W,
      Dis (restrictEnv E A) (.andOr x y z) ty.corr.base W ↔
      (∃ Wx Wy, W = Wx ++ Wy ∧ Sat (restrictEnv E A) x .B Wx ∧
        Dis (restrictEnv E A) y ty.corr.base Wy) ∨
      (∃ Wx Wz, W = Wx ++ Wz ∧ Dis (restrictEnv E A) x .B Wx ∧
        Dis (restrictEnv E A) z ty.corr.base Wz) := fun A W => by
    rcases id hbv with h | h | h
    · rw [h]
      exact andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv (by rw [h]; exact ⟨[], rfl⟩)
    · rw [h]
      constructor
      · rintro ⟨Wk, v, rfl, hfr⟩
        rcases (andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv
          (by rw [h]; exact ⟨v, rfl⟩)).mp hfr with ⟨Wx, Wy, rfl, hx, hfy⟩ | ⟨Wx, Wz, rfl, hx, hfz⟩
        · exact Or.inl ⟨Wx, Wy ++ [[]], by rw [List.append_assoc], hx, Wy, v, rfl, hfy⟩
        · exact Or.inr ⟨Wx, Wz ++ [[]], by rw [List.append_assoc], hx, Wz, v, rfl, hfz⟩
      · rintro (⟨Wx, _, rfl, hx, Wy, v, rfl, hfy⟩ | ⟨Wx, _, rfl, hx, Wz, v, rfl, hfz⟩)
        · exact ⟨Wx ++ Wy, v, by rw [List.append_assoc],
            (andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv
              (by rw [h]; exact ⟨v, rfl⟩)).mpr (Or.inl ⟨Wx, Wy, rfl, hx, hfy⟩)⟩
        · exact ⟨Wx ++ Wz, v, by rw [List.append_assoc],
            (andOr_frame_iff (hE.restrict A) htx hty htz hbx hux hbyz hbv
              (by rw [h]; exact ⟨v, rfl⟩)).mpr (Or.inr ⟨Wx, Wz, rfl, hx, hfz⟩)⟩
    · rw [h]; simp [Dis]
  obtain ⟨Wx_dis, hdx_dis, hux_dis⟩ := mx.unique rfl
  have use_left : ∀ (A : Elem → Prop),
      (∃ Wx, Sat (restrictEnv E A) x .B Wx) →
      (∃ Wy, Sat (restrictEnv E A) y ty.corr.base Wy) →
      (¬ ∃ Wz, Sat (zeroEnv E) z ty.corr.base Wz) →
      ∃ B W, (∀ k, B k → A k ∧ k ∈ keysOf (.andOr x y z)) ∧
        Sat (restrictEnv E B) (.andOr x y z) ty.corr.base W ∧
        ∀ W', Sat (restrictEnv E B) (.andOr x y z) ty.corr.base W' → W' = W :=
    fun A hsatx hsaty hnoz => by
      obtain ⟨Bx, Wx0, hBx, hsx0, hux⟩ := mx.nonMall A hsatx
      obtain ⟨By, Wy0, hBy, hsy0, huy⟩ := my.nonMall A hsaty
      let B : Elem → Prop := fun k => Bx k ∨ By k
      have hcongrX : ∀ W', Sat (restrictEnv E B) x .B W' ↔ Sat (restrictEnv E Bx) x .B W' := by
        intro W'; rw [← hbx]
        exact sat_congr_union_left hE htx (fun k hk => (hBy k hk).2) hxy
      have hcongrY : ∀ W', Sat (restrictEnv E B) y ty.corr.base W' ↔
          Sat (restrictEnv E By) y ty.corr.base W' := fun W' =>
        sat_congr_union_right hE hty (fun k hk => (hBx k hk).2) hyx
      have hdisjZ : ∀ k ∈ keysOf z, ¬ B k := fun k hk hB =>
        hB.elim (fun h1 => hzx k hk (hBx k h1).2) (fun h2 => hzy k hk (hBy k h2).2)
      have hzs : ∀ Wz, Sat (restrictEnv E B) z ty.corr.base Wz ↔
          Sat (zeroEnv E) z ty.corr.base Wz := by
        intro Wz; rw [hbyz]; exact Sat_zero_of_disjoint hE htz hdisjZ
      refine ⟨B, Wx0 ++ Wy0, fun k hk => ?_,
        (sat_iff B _).mpr (Or.inl ⟨Wx0, Wy0, rfl, (hcongrX Wx0).mpr hsx0, (hcongrY Wy0).mpr hsy0⟩), ?_⟩
      · rcases hk with h1 | h2
        · exact ⟨(hBx k h1).1, by simp [keysOf, (hBx k h1).2]⟩
        · exact ⟨(hBy k h2).1, by simp [keysOf, (hBy k h2).2]⟩
      · intro W' hW'
        rcases (sat_iff B W').mp hW' with ⟨Wx', Wy', rfl, hx', hy'⟩ | ⟨_, Wz', _, _, hz'⟩
        · rw [hux Wx' ((hcongrX Wx').mp hx'), huy Wy' ((hcongrY Wy').mp hy')]
        · exact absurd ⟨Wz', (hzs Wz').mp hz'⟩ hnoz
  have use_right : ∀ (A : Elem → Prop),
      (∃ Wz, Sat (restrictEnv E A) z ty.corr.base Wz) →
      (¬ ((∃ Wx, Sat (zeroEnv E) x .B Wx) ∧ (∃ Wy, Sat (zeroEnv E) y ty.corr.base Wy))) →
      ∃ B W, (∀ k, B k → A k ∧ k ∈ keysOf (.andOr x y z)) ∧
        Sat (restrictEnv E B) (.andOr x y z) ty.corr.base W ∧
        ∀ W', Sat (restrictEnv E B) (.andOr x y z) ty.corr.base W' → W' = W :=
    fun A hsatz hnoxy => by
      obtain ⟨Bz, Wz0, hBz, hsz0, huz⟩ := mz.nonMall A hsatz
      have hdisjX : ∀ k ∈ keysOf x, ¬ Bz k := fun k hk hB => hxz k hk (hBz k hB).2
      have hdisjY : ∀ k ∈ keysOf y, ¬ Bz k := fun k hk hB => hyz k hk (hBz k hB).2
      have hxs : ∀ Wx, Sat (restrictEnv E Bz) x .B Wx ↔ Sat (zeroEnv E) x .B Wx := by
        intro Wx; rw [← hbx]; exact Sat_zero_of_disjoint hE htx hdisjX
      have hxd : ∀ Wx, Dis (restrictEnv E Bz) x .B Wx ↔ Dis (zeroEnv E) x .B Wx := by
        intro Wx; rw [← hbx]; exact Dis_zero_of_disjoint hE htx hdisjX
      have hys : ∀ Wy, Sat (restrictEnv E Bz) y ty.corr.base Wy ↔
          Sat (zeroEnv E) y ty.corr.base Wy := fun Wy => Sat_zero_of_disjoint hE hty hdisjY
      refine ⟨Bz, Wx_dis ++ Wz0, fun k hk => ⟨(hBz k hk).1, by simp [keysOf, (hBz k hk).2]⟩,
        (sat_iff Bz _).mpr (Or.inr ⟨Wx_dis, Wz0, rfl, (hxd Wx_dis).mpr hdx_dis, hsz0⟩), fun W' hW' => ?_⟩
      rcases (sat_iff Bz W').mp hW' with ⟨Wx', Wy', _, hx', hy'⟩ | ⟨Wx', Wz', rfl, hx', hz'⟩
      · exact absurd ⟨⟨Wx', (hxs Wx').mp hx'⟩, ⟨Wy', (hys Wy').mp hy'⟩⟩ hnoxy
      · rw [hux_dis Wx' ((hxd Wx').mp hx'), huz Wz' hz']
  exact {
    signed := fun hs ⟨W, hW⟩ => by
      have ⟨hxy_s, hsz⟩ := Bool.and_eq_true _ _ |>.mp hs
      rcases (sat_iff _ W).mp hW with ⟨Wx, Wy, _, hx, hy⟩ | ⟨_, Wz, _, _, hz⟩
      · rcases Bool.or_eq_true _ _ |>.mp hxy_s with h | h
        · exact mx.signed h ⟨Wx, hx⟩
        · exact my.signed h ⟨Wy, hy⟩
      · exact mz.signed hsz ⟨Wz, hz⟩
    forced := fun hf ⟨W, hW⟩ => by
      have ⟨hnoxy, hdz⟩ : (sx = true ∨ dy = .none) ∧ dz = .none := by
        cases sx <;> cases dy <;> cases dz <;> simp at hf ⊢
      rcases (dis_iff _ W).mp hW with ⟨Wx, Wy, _, hx, hy⟩ | ⟨_, Wz, _, _, hz⟩
      · rcases hnoxy with h | h
        · exact mx.signed h ⟨Wx, hx⟩
        · exact my.forced h ⟨Wy, hy⟩
      · exact mz.forced hdz ⟨Wz, hz⟩
    unique := fun hu => by
      have ⟨hnoxy, hdz⟩ : (sx = true ∨ dy = .none) ∧ dz = .unique := by
        cases sx <;> cases dy <;> cases dz <;> simp at hu ⊢
      obtain ⟨Wz0, hdz0, huz⟩ := mz.unique hdz
      refine ⟨Wx_dis ++ Wz0, (dis_iff _ _).mpr (Or.inr ⟨Wx_dis, Wz0, rfl, hdx_dis, hdz0⟩),
        fun W' hW' => ?_⟩
      rcases (dis_iff _ W').mp hW' with ⟨Wx', Wy', _, hx', hy'⟩ | ⟨Wx', Wz', rfl, hx', hz'⟩
      · rcases hnoxy with h | h
        · exact absurd ⟨Wx', hx'⟩ (mx.signed h)
        · exact absurd ⟨Wy', hy'⟩ (my.forced h)
      · rw [hux_dis Wx' hx', huz Wz' hz']
    nonMall := fun A ⟨W, hW⟩ => by
      by_cases hxy0 : (∃ Wx, Sat (zeroEnv E) x .B Wx) ∧ (∃ Wy, Sat (zeroEnv E) y ty.corr.base Wy)
      · have hsz : sz = true := by
          cases hsx : sx with
          | true => exact absurd hxy0.1 (mx.signed hsx)
          | false =>
            cases hsy : sy with
            | true => exact absurd hxy0.2 (my.signed hsy)
            | false => simpa [hsx, hsy] using hor
        obtain ⟨B, W0, hB, hsat, huniq⟩ := use_left (fun _ => False) hxy0.1 hxy0.2 (mz.signed hsz)
        exact ⟨B, W0, fun k hk => False.elim (hB k hk).1, hsat, huniq⟩
      · by_cases hzz0 : ∃ Wz, Sat (zeroEnv E) z ty.corr.base Wz
        · have hnoxy : ¬ ((∃ Wx, Sat (zeroEnv E) x .B Wx) ∧
              (∃ Wy, Sat (zeroEnv E) y ty.corr.base Wy)) := hxy0
          obtain ⟨B, W0, hB, hsat, huniq⟩ := use_right (fun _ => False) hzz0 hnoxy
          exact ⟨B, W0, fun k hk => False.elim (hB k hk).1, hsat, huniq⟩
        · rcases (sat_iff A W).mp hW with ⟨Wx, Wy, _, hx, hy⟩ | ⟨_, Wz, _, _, hz⟩
          · exact use_left A ⟨Wx, hx⟩ ⟨Wy, hy⟩ hzz0
          · exact use_right A ⟨Wz, hz⟩ hxy0 }

/-! ### `thresh` -/

/-- Decomposition of a `thresh` witness into per-child satisfactions (`true`) and
dissatisfactions (`false`). -/
private inductive ThreshParts (E : Env) : List Ms → List Base → List Elem → List Bool → Prop
  | nil : ThreshParts E [] [] [] []
  | sat {x xs b bs Wx Wrest flags} : Sat E x b Wx → ThreshParts E xs bs Wrest flags →
      ThreshParts E (x :: xs) (b :: bs) (Wx ++ Wrest) (true :: flags)
  | dis {x xs b bs Wx Wrest flags} : Dis E x b Wx → ThreshParts E xs bs Wrest flags →
      ThreshParts E (x :: xs) (b :: bs) (Wx ++ Wrest) (false :: flags)

private theorem sat_B_unit {E : Env} (hE : EnvM E) {x : Ms} {tx : Ty} (htx : typeOf x = some tx)
    (hbx : tx.corr.base = .B) (hux : tx.corr.unit = true) {Wx : List Elem} {v : Elem}
    (hf : Frame E x Wx [v]) (hv : truthy v = true) : v = [1] := by
  have sxC := (correctness_sound hE.toEnvC x tx htx).toB hbx
  have h0 := hf []; simp only [List.append_nil] at h0
  obtain ⟨Wx', vx', rest, hW, hok⟩ := sxC.run Wx [v] h0
  have ho := hok.frame.out (by rw [← hW]; exact h0)
  cases rest with
  | nil => simp only [List.append_nil, List.cons.injEq, and_true] at ho; subst ho; exact hok.unit hux hv
  | cons _ _ => simp at ho

private theorem encodeNum_bit (b : Bool) :
    encodeNum (((if b then 1 else 0 : Nat)) : Int) = if b then [1] else [] := by
  cases b <;> decide

private theorem execAdds_split {E : Env} (hE : EnvM E) :
    ∀ (ys : List Ms) (ts : List Ty), typeOfList ys = some ts →
      (∀ t ∈ ts, t.corr.base = .W ∧ t.corr.unit = true) →
      ∀ (n0 : Nat) (W : List Elem) (out : Elem),
        execAdds E ys (encodeNum (n0 : Int) :: W) = some [out] →
        ∃ flags, ThreshParts E ys (List.replicate ys.length .W) W flags ∧
          out = encodeNum ((n0 + flags.count true : Nat) : Int)
  | [], ts, _, _, n0, W, out, hex => by
    simp only [execAdds, Option.some.injEq, List.cons.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    exact ⟨[], .nil, by simp⟩
  | y :: ys, ts, hts, hall, n0, W, out, hex => by
    simp only [typeOfList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hts
    obtain ⟨ty, hty, ts', hts', rfl⟩ := hts
    have ⟨hby, huy⟩ := hall ty (by simp)
    have hall' : ∀ t ∈ ts', t.corr.base = .W ∧ t.corr.unit = true :=
      fun t ht => hall t (List.mem_cons_of_mem _ ht)
    simp only [execAdds, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
    obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := hex
    have syC := (correctness_sound hE.toEnvC y ty hty).toW hby
    obtain ⟨Wy, side, vy, rest, rfl, hoy⟩ := syC.run _ W R1 h1
    have hR1 : R1 = wOut side (encodeNum (n0 : Int)) vy ++ rest := hoy.frame.out h1
    subst hR1
    have hacc : ∀ a, decodeNum (encodeNum (n0 : Int)) = some a → a = n0 := fun a ha => by
      rw [← decodeNum_some ha, decRaw_encodeNat]
    cases hvy : truthy vy with
    | true =>
      have hv1 : vy = [1] := hoy.unit huy hvy; subst hv1
      have hR2 : R2 = encodeNum ((n0 + 1 : Nat) : Int) :: rest := by
        cases side with
        | false =>
          obtain ⟨a, b, ha, hb, hEq⟩ := opNum2_some (f := (· + ·)) (a := [1])
            (b := encodeNum (n0 : Int)) (r := rest) h2
          rw [decodeNum_one, Option.some.injEq] at hb
          rw [hEq, hacc a ha, ← hb]; congr 2
        | true =>
          obtain ⟨a, b, ha, hb, hEq⟩ := opNum2_some (f := (· + ·)) (a := encodeNum (n0 : Int))
            (b := [1]) (r := rest) h2
          rw [decodeNum_one, Option.some.injEq] at ha
          rw [hEq, hacc b hb, ← ha]; congr 2; omega
      subst hR2
      obtain ⟨flags, htp, hout⟩ := execAdds_split hE ys ts' hts' hall' (n0 + 1) rest out h3
      refine ⟨true :: flags, .sat ⟨side, [1], hoy.frame, hvy⟩ htp, ?_⟩
      rw [hout, List.count_cons_self, show n0 + 1 + flags.count true =
        n0 + (flags.count true + 1) by omega]
    | false =>
      have hv0 : vy = [] := hoy.zero hE.minIf hvy; subst hv0
      have hR2 : R2 = encodeNum (n0 : Int) :: rest := by
        cases side with
        | false =>
          obtain ⟨a, b, ha, hb, hEq⟩ := opNum2_some (f := (· + ·)) (a := [])
            (b := encodeNum (n0 : Int)) (r := rest) h2
          rw [decodeNum_nil, Option.some.injEq] at hb
          rw [hEq, hacc a ha, ← hb]; congr 2
        | true =>
          obtain ⟨a, b, ha, hb, hEq⟩ := opNum2_some (f := (· + ·)) (a := encodeNum (n0 : Int))
            (b := []) (r := rest) h2
          rw [decodeNum_nil, Option.some.injEq] at ha
          rw [hEq, hacc b hb, ← ha]; congr 2; omega
      subst hR2
      obtain ⟨flags, htp, hout⟩ := execAdds_split hE ys ts' hts' hall' n0 rest out h3
      refine ⟨false :: flags, .dis ⟨side, hoy.frame⟩ htp, ?_⟩
      rw [hout]; simp

private theorem execAdds_of_parts {E : Env} (hE : EnvM E) :
    ∀ (ys : List Ms) (ts : List Ty), typeOfList ys = some ts →
      (∀ t ∈ ts, t.corr.base = .W ∧ t.corr.unit = true) →
      ∀ (W : List Elem) (flags : List Bool),
        ThreshParts E ys (List.replicate ys.length .W) W flags →
        ∀ (n0 : Nat), n0 + flags.count true < 256 ^ 3 →
        ∀ r, execAdds E ys (encodeNum (n0 : Int) :: (W ++ r)) =
          some (encodeNum ((n0 + flags.count true : Nat) : Int) :: r)
  | [], ts, _, _, W, flags, htp, n0, _, r => by
    cases htp; simp [execAdds]
  | y :: ys, ts, hts, hall, W, flags, htp, n0, hlt, r => by
    simp only [typeOfList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hts
    obtain ⟨ty, hty, ts', hts', rfl⟩ := hts
    have ⟨hby, huy⟩ := hall ty (by simp)
    have hall' : ∀ t ∈ ts', t.corr.base = .W ∧ t.corr.unit = true :=
      fun t ht => hall t (List.mem_cons_of_mem _ ht)
    have syC := (correctness_sound hE.toEnvC y ty hty).toW hby
    have hd0 : decodeNum (encodeNum (n0 : Int)) = some (n0 : Int) := by
      apply decodeNum_encodeNat
      cases htp <;> simp at hlt <;> omega
    cases htp with
    | @sat _ _ _ _ Wy Wrest flags' hhead htail =>
      obtain ⟨side, v, hfy, hv⟩ := hhead
      have h0 := hfy [] []; simp only [List.append_nil] at h0
      obtain ⟨Wy', side', v', rest', hWy, hoy⟩ := syC.run [] Wy (wOut side [] v) h0
      have ho := hoy.frame.out (by rw [← hWy]; exact h0)
      have hv1 : v = [1] := by
        cases rest' with
        | cons _ _ => cases side <;> cases side' <;> simp [wOut] at ho
        | nil =>
          cases side <;> cases side' <;> simp [wOut] at ho
          · subst ho; exact hoy.unit huy hv
          · obtain ⟨rfl, rfl⟩ := ho; simp [truthy] at hv
          · obtain ⟨rfl, rfl⟩ := ho; simp [truthy] at hv
          · subst ho; exact hoy.unit huy hv
      subst hv1
      simp only [execAdds, Option.bind_eq_bind, List.append_assoc]
      rw [hfy (encodeNum (n0 : Int)) (Wrest ++ r), Option.bind_some]
      have hadd : opAdd (wOut side (encodeNum (n0 : Int)) [1] ++ (Wrest ++ r)) =
          some (encodeNum ((n0 + 1 : Nat) : Int) :: (Wrest ++ r)) := by
        cases side <;> simp [wOut, opAdd, opNum2, hd0, decodeNum_one, Int.add_comm]
      rw [hadd, Option.bind_some]
      have hih := execAdds_of_parts hE ys ts' hts' hall' Wrest flags' htail (n0 + 1)
        (by simp at hlt; omega) r
      rw [hih, List.count_cons_self, show n0 + 1 + flags'.count true =
        n0 + (flags'.count true + 1) by omega]
    | @dis _ _ _ _ Wy Wrest flags' hhead htail =>
      obtain ⟨side, hfy⟩ := hhead
      simp only [execAdds, Option.bind_eq_bind, List.append_assoc]
      rw [hfy (encodeNum (n0 : Int)) (Wrest ++ r), Option.bind_some]
      have hadd : opAdd (wOut side (encodeNum (n0 : Int)) [] ++ (Wrest ++ r)) =
          some (encodeNum (n0 : Int) :: (Wrest ++ r)) := by
        cases side <;> simp [wOut, opAdd, opNum2, hd0, decodeNum_nil]
      rw [hadd, Option.bind_some]
      have hih := execAdds_of_parts hE ys ts' hts' hall' Wrest flags' htail n0
        (by simp at hlt; omega) r
      rw [hih]; simp

private theorem encodeNum_eq_iff {a b : Nat} : encodeNum (a : Int) = encodeNum (b : Int) ↔ a = b :=
  ⟨encodeNat_inj, fun h => h ▸ rfl⟩

/-- Every successful `thresh` frame decomposes into per-child parts. -/
private theorem thresh_split {E : Env} (hE : EnvM E) {k : Nat} {x : Ms} {xs : List Ms}
    {tx : Ty} {ts : List Ty} (htx : typeOf x = some tx) (hts : typeOfList xs = some ts)
    (hbx : tx.corr.base = .B) (hux : tx.corr.unit = true)
    (hall : ∀ t ∈ ts, t.corr.base = .W ∧ t.corr.unit = true)
    {W : List Elem} {v : Elem} (hfr : Frame E (.thresh k (x :: xs)) W [v]) :
    ∃ flags, ThreshParts E (x :: xs) (.B :: List.replicate xs.length .W) W flags ∧
      v = if k = flags.count true then [1] else [] := by
  have h0 := hfr []
  simp only [exec, execThresh, List.append_nil, Option.bind_eq_bind, Option.bind_eq_some_iff] at h0
  obtain ⟨R2, ⟨R1, h1, h2⟩, h3⟩ := h0
  have sxC := (correctness_sound hE.toEnvC x tx htx).toB hbx
  obtain ⟨Wx, vx, rest1, rfl, hox⟩ := sxC.run W R1 h1
  have hR1 : R1 = vx :: rest1 := hox.frame.out h1
  subst hR1
  cases R2 with
  | nil => simp [opEqual] at h3
  | cons out R2' =>
    simp only [opEqual, Option.some.injEq, List.cons.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    have hbit : ∃ b : Bool, vx = encodeNum (((if b then 1 else 0 : Nat)) : Int) ∧
        ∀ Wr fl, ThreshParts E xs (List.replicate xs.length .W) Wr fl →
          ThreshParts E (x :: xs) (.B :: List.replicate xs.length .W) (Wx ++ Wr) (b :: fl) := by
      cases htv : truthy vx with
      | true =>
        have hv1 : vx = [1] := hox.unit hux htv; subst hv1
        exact ⟨true, by decide, fun Wr fl h => .sat ⟨[1], hox.frame, htv⟩ h⟩
      | false =>
        have hv0 : vx = [] := hox.zero hE.minIf htv; subst hv0
        exact ⟨false, by decide, fun Wr fl h => .dis hox.frame h⟩
    obtain ⟨b, hvb, hmk⟩ := hbit
    rw [hvb] at h2
    obtain ⟨flags, htp, hout⟩ := execAdds_split hE xs ts hts hall _ rest1 out h2
    refine ⟨b :: flags, hmk _ _ htp, ?_⟩
    subst hout
    have hc : (if b then 1 else 0) + flags.count true = (b :: flags).count true := by
      cases b <;> simp; omega
    rw [hc]
    by_cases hk : k = (b :: flags).count true
    · rw [if_pos (encodeNum_eq_iff.mpr hk), if_pos hk]
    · rw [if_neg (fun h => hk (encodeNum_eq_iff.mp h)), if_neg hk]

/-- Conversely, per-child parts with a small count assemble into a `thresh` frame. -/
private theorem thresh_frame_of_parts {E : Env} (hE : EnvM E) {k : Nat} {x : Ms} {xs : List Ms}
    {tx : Ty} {ts : List Ty} (htx : typeOf x = some tx) (hts : typeOfList xs = some ts)
    (hbx : tx.corr.base = .B) (hux : tx.corr.unit = true)
    (hall : ∀ t ∈ ts, t.corr.base = .W ∧ t.corr.unit = true)
    {W : List Elem} {flags : List Bool}
    (htp : ThreshParts E (x :: xs) (.B :: List.replicate xs.length .W) W flags)
    (hlt : flags.count true < 256 ^ 3) :
    Frame E (.thresh k (x :: xs)) W [if k = flags.count true then [1] else []] := by
  have key : ∀ (b : Bool) (Wx Wr : List Elem) (fl : List Bool),
      Frame E x Wx [encodeNum (((if b then 1 else 0 : Nat)) : Int)] →
      ThreshParts E xs (List.replicate xs.length .W) Wr fl →
      (b :: fl).count true < 256 ^ 3 →
      Frame E (.thresh k (x :: xs)) (Wx ++ Wr) [if k = (b :: fl).count true then [1] else []] := by
    intro b Wx Wr fl hfx htl hlt' r
    have hlt'' : (if b then 1 else 0) + fl.count true < 256 ^ 3 := by
      cases b <;> simp at hlt' ⊢ <;> omega
    simp only [exec, execThresh, Option.bind_eq_bind, List.append_assoc, hfx (Wr ++ r),
      List.singleton_append, Option.bind_some,
      execAdds_of_parts hE xs ts hts hall Wr fl htl _ hlt'' r, opEqual]
    have hc : (if b then 1 else 0) + fl.count true = (b :: fl).count true := by
      cases b <;> simp; omega
    rw [hc]
    by_cases hk : k = (b :: fl).count true
    · rw [if_pos (encodeNum_eq_iff.mpr hk), if_pos hk]
    · rw [if_neg (fun h => hk (encodeNum_eq_iff.mp h)), if_neg hk]
  cases htp with
  | @sat _ _ _ _ Wx Wr fl hh ht =>
    obtain ⟨v, hfv, hv⟩ := hh
    have hv1 := sat_B_unit hE htx hbx hux hfv hv; subst hv1
    exact key true Wx Wr fl (by rw [encodeNum_bit]; exact hfv) ht hlt
  | @dis _ _ _ _ Wx Wr fl hh ht =>
    exact key false Wx Wr fl (by rw [encodeNum_bit]; exact hh) ht hlt

/-! #### Per-child bookkeeping -/

/-- Each child is well typed with the given base and is non-malleable with unique
dissatisfaction (`e`), signed flag `s`. -/
private def Kids (E : Env) : List Ms → List Base → List Bool → Prop
  | [], [], [] => True
  | x :: xs, b :: bs, s :: ss =>
    (∃ tx, typeOf x = some tx ∧ tx.corr.base = b) ∧ MallSound E x b .unique s ∧ Kids E xs bs ss
  | _, _, _ => False

private def FlagLe : List Bool → List Bool → Prop
  | [], [] => True
  | a :: as, b :: bs => (a = true → b = true) ∧ FlagLe as bs
  | _, _ => False

private theorem flagLe_count : ∀ {a b : List Bool}, FlagLe a b → a.count true ≤ b.count true
  | [], [], _ => Nat.le_refl _
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id
  | x :: a, y :: b, ⟨h0, h⟩ => by
    have := flagLe_count h
    cases x <;> cases y <;> simp at h0 ⊢ <;> omega

private theorem threshParts_congr {E : Env} (hE : EnvM E) {A B : Elem → Prop}
    {xs : List Ms} {bs : List Base} {W : List Elem} {fl : List Bool}
    (htp : ThreshParts (restrictEnv E A) xs bs W fl) :
    ∀ {ss : List Bool}, Kids E xs bs ss → (∀ k ∈ keysOfList xs, A k ↔ B k) →
      ThreshParts (restrictEnv E B) xs bs W fl := by
  induction htp with
  | nil => intro _ _ _; exact .nil
  | @sat x xs b bs Wx Wr fl hh _ ih =>
    intro ss hk hAB
    cases ss with
    | nil => exact absurd hk id
    | cons s ss =>
      obtain ⟨⟨tx, htx, rfl⟩, _, hk⟩ := hk
      exact .sat ((Sat_congr hE htx fun k h => hAB k (by simp [keysOfList, h])).mp hh)
        (ih hk fun k h => hAB k (by simp [keysOfList, h]))
  | @dis x xs b bs Wx Wr fl hh _ ih =>
    intro ss hk hAB
    cases ss with
    | nil => exact absurd hk id
    | cons s ss =>
      obtain ⟨⟨tx, htx, rfl⟩, _, hk⟩ := hk
      exact .dis ((Dis_congr hE htx fun k h => hAB k (by simp [keysOfList, h])).mp hh)
        (ih hk fun k h => hAB k (by simp [keysOfList, h]))

private theorem kids_zero_count {E : Env} {xs : List Ms} {bs : List Base} {W : List Elem}
    {fl : List Bool} (htp : ThreshParts (zeroEnv E) xs bs W fl) :
    ∀ {ss : List Bool}, Kids E xs bs ss → fl.count true + ss.count true ≤ xs.length := by
  induction htp with
  | nil =>
    intro ss hk
    cases ss with
    | nil => simp
    | cons _ _ => exact absurd hk id
  | @sat x xs b bs Wx Wr fl hh _ ih =>
    intro ss hk
    cases ss with
    | nil => exact absurd hk id
    | cons s ss =>
      obtain ⟨_, mx, hk⟩ := hk
      have := ih hk
      cases s with
      | true => exact absurd ⟨Wx, hh⟩ (mx.signed rfl)
      | false => simp; omega
  | @dis x xs b bs Wx Wr fl _ _ ih =>
    intro ss hk
    cases ss with
    | nil => exact absurd hk id
    | cons s ss =>
      obtain ⟨_, _, hk⟩ := hk
      have := ih hk
      cases s <;> simp <;> omega

private theorem kids_unique_zero {E : Env} {xs : List Ms} {bs : List Base} {W1 : List Elem}
    {f1 : List Bool} (h1 : ThreshParts (zeroEnv E) xs bs W1 f1) :
    ∀ {W2 f2 ss}, ThreshParts (zeroEnv E) xs bs W2 f2 → Kids E xs bs ss →
      f1.count true = 0 → f2.count true = 0 → W1 = W2 := by
  induction h1 with
  | nil => intro W2 f2 ss h2 _ _ _; cases h2; rfl
  | sat _ _ _ => intro _ _ _ _ _ hc; simp at hc
  | @dis x xs b bs Wx Wr fl hh _ ih =>
    intro W2 f2 ss h2 hk hc1 hc2
    cases h2 with
    | sat _ _ => simp at hc2
    | @dis _ _ _ _ Wx2 Wr2 fl2 hh2 ht2 =>
      cases ss with
      | nil => exact absurd hk id
      | cons s ss =>
        obtain ⟨_, mx, hk⟩ := hk
        obtain ⟨W0, _, hu⟩ := mx.unique rfl
        rw [hu _ hh, hu _ hh2, ih ht2 hk (by simpa using hc1) (by simpa using hc2)]

private theorem kids_build_dis {E : Env} :
    ∀ (xs : List Ms) (bs : List Base) (ss : List Bool), Kids E xs bs ss →
      ∃ W fl, ThreshParts (zeroEnv E) xs bs W fl ∧ fl.count true = 0
  | [], [], [], _ => ⟨[], [], .nil, rfl⟩
  | x :: xs, b :: bs, s :: ss, ⟨_, mx, hk⟩ => by
    obtain ⟨Wx, hdx, _⟩ := mx.unique rfl
    obtain ⟨W, fl, htp, hc⟩ := kids_build_dis xs bs ss hk
    exact ⟨Wx ++ W, false :: fl, .dis hdx htp, by simpa using hc⟩
  | [], [], _ :: _, h => absurd h id
  | [], _ :: _, _, h => absurd h id
  | _ :: _, [], _, h => absurd h id
  | _ :: _, _ :: _, [], h => absurd h id

open Classical in
/-- Number of children satisfiable without any signature. -/
private noncomputable def zcnt (E : Env) : List Ms → List Base → Nat
  | x :: xs, b :: bs => (if ∃ W, Sat (zeroEnv E) x b W then 1 else 0) + zcnt E xs bs
  | _, _ => 0

open Classical in
/-- Number of children not satisfiable without signatures but satisfiable with keys `A`. -/
private noncomputable def acnt (E : Env) (A : Elem → Prop) : List Ms → List Base → Nat
  | x :: xs, b :: bs =>
    (if (¬ ∃ W, Sat (zeroEnv E) x b W) ∧ (∃ W, Sat (restrictEnv E A) x b W) then 1 else 0) +
      acnt E A xs bs
  | _, _ => 0

/-- A choice of satisfied children for the canonical satisfaction. -/
private def ChoiceOK (E : Env) (A : Elem → Prop) : List Ms → List Base → List Bool → Prop
  | [], [], [] => True
  | x :: xs, b :: bs, c :: cs =>
    (c = true → (∃ W, Sat (zeroEnv E) x b W) ∨ (∃ W, Sat (restrictEnv E A) x b W)) ∧
    (c = false → ¬ ∃ W, Sat (zeroEnv E) x b W) ∧ ChoiceOK E A xs bs cs
  | _, _, _ => False

private theorem kids_zcnt {E : Env} :
    ∀ (xs : List Ms) (bs : List Base) (ss : List Bool), Kids E xs bs ss →
      zcnt E xs bs + ss.count true ≤ xs.length
  | [], [], [], _ => by simp [zcnt]
  | x :: xs, b :: bs, s :: ss, ⟨_, mx, hk⟩ => by
    have ih := kids_zcnt xs bs ss hk
    simp only [zcnt]
    cases s with
    | true =>
      rw [if_neg (mx.signed rfl)]; simp; omega
    | false =>
      split <;> simp <;> omega
  | [], [], _ :: _, h => absurd h id
  | [], _ :: _, _, h => absurd h id
  | _ :: _, [], _, h => absurd h id
  | _ :: _, _ :: _, [], h => absurd h id

private theorem tp_count_le {E : Env} {A : Elem → Prop} {xs : List Ms} {bs : List Base}
    {W : List Elem} {fl : List Bool} (htp : ThreshParts (restrictEnv E A) xs bs W fl) :
    fl.count true ≤ zcnt E xs bs + acnt E A xs bs := by
  induction htp with
  | nil => simp
  | @sat x xs b bs Wx Wr fl hh _ ih =>
    simp only [zcnt, acnt, List.count_cons_self]
    by_cases hz : ∃ W, Sat (zeroEnv E) x b W
    · rw [if_pos hz, if_neg (fun h => h.1 hz)]; omega
    · rw [if_neg hz, if_pos ⟨hz, Wx, hh⟩]; omega
  | @dis x xs b bs Wx Wr fl _ _ ih =>
    simp only [zcnt, acnt]
    simp only [List.count_cons, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    split <;> split <;> omega

private theorem choose_flags {E : Env} (A : Elem → Prop) :
    ∀ (xs : List Ms) (bs : List Base), xs.length = bs.length →
      ∀ d, d ≤ acnt E A xs bs →
        ∃ cs, ChoiceOK E A xs bs cs ∧ cs.count true = zcnt E xs bs + d
  | [], [], _, d, hd => ⟨[], trivial, by simp [acnt] at hd; simp [zcnt, hd]⟩
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | x :: xs, b :: bs, hl, d, hd => by
    have hl' : xs.length = bs.length := by simpa using hl
    simp only [acnt] at hd
    simp only [zcnt]
    by_cases hz : ∃ W, Sat (zeroEnv E) x b W
    · rw [if_neg (fun h => h.1 hz)] at hd
      obtain ⟨cs, hcs, hc⟩ := choose_flags (E := E) A xs bs hl' d (by omega)
      refine ⟨true :: cs, ⟨fun _ => Or.inl hz, (fun h => nomatch h), hcs⟩, ?_⟩
      rw [if_pos hz, List.count_cons_self, hc]; omega
    · rw [if_neg hz]
      by_cases ha : ∃ W, Sat (restrictEnv E A) x b W
      · rw [if_pos ⟨hz, ha⟩] at hd
        cases d with
        | zero =>
          obtain ⟨cs, hcs, hc⟩ := choose_flags (E := E) A xs bs hl' 0 (Nat.zero_le _)
          exact ⟨false :: cs, ⟨(fun h => nomatch h), fun _ => hz, hcs⟩, by simpa using hc⟩
        | succ d =>
          obtain ⟨cs, hcs, hc⟩ := choose_flags (E := E) A xs bs hl' d (by omega)
          refine ⟨true :: cs, ⟨fun _ => Or.inr ha, (fun h => nomatch h), hcs⟩, ?_⟩
          rw [List.count_cons_self, hc]; omega
      · rw [if_neg (fun h => ha h.2)] at hd
        obtain ⟨cs, hcs, hc⟩ := choose_flags (E := E) A xs bs hl' d (by omega)
        exact ⟨false :: cs, ⟨(fun h => nomatch h), fun _ => hz, hcs⟩, by simpa using hc⟩

/-- Canonical satisfaction for a valid choice of satisfied children: a key set `B ⊆ A` and a
witness that is the unique `B`-witness among all witnesses with the same number of satisfied
children. -/
private theorem thresh_build {E : Env} (hE : EnvM E) (A : Elem → Prop) :
    ∀ (xs : List Ms) (bs : List Base) (ss cs : List Bool),
      Kids E xs bs ss → (keysOfList xs).Nodup → ChoiceOK E A xs bs cs →
      ∃ (B : Elem → Prop) (W : List Elem),
        (∀ k, B k → A k ∧ k ∈ keysOfList xs) ∧
        ThreshParts (restrictEnv E B) xs bs W cs ∧
        (∀ W' fl, ThreshParts (restrictEnv E B) xs bs W' fl →
          FlagLe fl cs ∧ (fl.count true = cs.count true → W' = W))
  | [], [], [], [], _, _, _ =>
    ⟨fun _ => False, [], fun _ h => h.elim, .nil, fun W' fl htp => by
      cases htp; exact ⟨trivial, fun _ => rfl⟩⟩
  | x :: xs, b :: bs, s :: ss, c :: cs, ⟨⟨tx, htx, hbx⟩, mx, hk⟩, hnd, ⟨hc1, hc0, hch⟩ => by
    subst hbx
    have ⟨_, hnd', hxy, hyx⟩ := disjoint_of_nodup_append (xs := keysOf x) (ys := keysOfList xs)
      (by simpa [keysOfList] using hnd)
    obtain ⟨Br, Wr, hBr, htpr, huniqr⟩ := thresh_build hE A xs _ ss cs hk hnd' hch
    have hdisjR : ∀ (Bx : Elem → Prop), (∀ k, Bx k → k ∈ keysOf x) →
        ∀ k ∈ keysOfList xs, (Bx k ∨ Br k) ↔ Br k := fun Bx hBx k hk' =>
      ⟨fun h => h.elim (fun h1 => absurd (hBx k h1) (hyx k hk')) id, Or.inr⟩
    have hdisjX : ∀ (Bx : Elem → Prop), ∀ k ∈ keysOf x, (Bx k ∨ Br k) ↔ Bx k := fun Bx k hk' =>
      ⟨fun h => h.elim id (fun h2 => absurd (hBr k h2).2 (hxy k hk')), Or.inl⟩
    have hmem : ∀ (Bx : Elem → Prop), (∀ k, Bx k → A k ∧ k ∈ keysOf x) →
        ∀ k, (Bx k ∨ Br k) → A k ∧ k ∈ keysOfList (x :: xs) := fun Bx hBx k h => by
      rcases h with h | h
      · exact ⟨(hBx k h).1, by simp [keysOfList, (hBx k h).2]⟩
      · exact ⟨(hBr k h).1, by simp [keysOfList, (hBr k h).2]⟩
    cases c with
    | true =>
      have hsx : ∃ (Bx : Elem → Prop) (Wx : List Elem), (∀ k, Bx k → A k ∧ k ∈ keysOf x) ∧
          Sat (restrictEnv E Bx) x tx.corr.base Wx ∧
          (∀ W', Sat (restrictEnv E Bx) x tx.corr.base W' → W' = Wx) := by
        rcases hc1 rfl with h0 | hA
        · obtain ⟨Bx, Wx, hBx, hsx, hux⟩ := mx.nonMall (fun _ => False) h0
          exact ⟨Bx, Wx, fun k hk => (hBx k hk).1.elim, hsx, hux⟩
        · exact mx.nonMall A hA
      obtain ⟨Bx, Wx, hBx, hsx, hux⟩ := hsx
      have hBx' : ∀ k, Bx k → k ∈ keysOf x := fun k h => (hBx k h).2
      refine ⟨fun k => Bx k ∨ Br k, Wx ++ Wr, hmem Bx hBx,
        .sat ((Sat_congr hE htx (hdisjX Bx)).mpr hsx)
          (threshParts_congr hE htpr hk fun k h => (hdisjR Bx hBx' k h).symm), ?_⟩
      intro W' fl htp
      cases htp with
      | @sat _ _ _ _ Wx' Wr' fl' hh ht =>
        have ht' := threshParts_congr hE ht hk (hdisjR Bx hBx')
        obtain ⟨hle, hu⟩ := huniqr _ _ ht'
        refine ⟨⟨fun _ => rfl, hle⟩, fun hcnt => ?_⟩
        rw [hux _ ((Sat_congr hE htx (hdisjX Bx)).mp hh), hu (by simpa using hcnt)]
      | @dis _ _ _ _ Wx' Wr' fl' hh ht =>
        have ht' := threshParts_congr hE ht hk (hdisjR Bx hBx')
        obtain ⟨hle, _⟩ := huniqr _ _ ht'
        refine ⟨⟨(fun h => nomatch h), hle⟩, fun hcnt => ?_⟩
        have := flagLe_count hle
        simp at hcnt; omega
    | false =>
      have hnz := hc0 rfl
      obtain ⟨Wx, hdx, hux⟩ := mx.unique rfl
      have hz : ∀ k ∈ keysOf x, ((fun _ => False) k ∨ Br k) ↔ False := fun k hk' =>
        (hdisjX (fun _ => False) k hk')
      refine ⟨fun k => False ∨ Br k, Wx ++ Wr, hmem (fun _ => False) (fun _ h => h.elim),
        .dis ((Dis_congr hE htx hz).mpr hdx)
          (threshParts_congr hE htpr hk fun k h => (hdisjR (fun _ => False) (fun _ h => h.elim) k h).symm), ?_⟩
      intro W' fl htp
      cases htp with
      | @sat _ _ _ _ Wx' Wr' fl' hh ht =>
        exact absurd ⟨Wx', (Sat_congr hE htx hz).mp hh⟩ hnz
      | @dis _ _ _ _ Wx' Wr' fl' hh ht =>
        have ht' := threshParts_congr hE ht hk (hdisjR (fun _ => False) (fun _ h => h.elim))
        obtain ⟨hle, hu⟩ := huniqr _ _ ht'
        refine ⟨⟨(fun h => nomatch h), hle⟩, fun hcnt => ?_⟩
        rw [hux _ ((Dis_congr hE htx hz).mp hh), hu (by simpa using hcnt)]
  | [], [], [], _ :: _, _, _, h => absurd h id
  | [], [], _ :: _, _, h, _, _ => absurd h id
  | [], _ :: _, _, _, h, _, _ => absurd h id
  | _ :: _, [], _, _, h, _, _ => absurd h id
  | _ :: _, _ :: _, [], _, h, _, _ => absurd h id
  | _ :: _, _ :: _, _ :: _, [], _, _, h => absurd h id


/-! #### Reading off the `thresh` type rules -/

private theorem fold_step_spec {step : Option (Nat × Bool) → Malleability → Option (Nat × Bool)}
    (h1 : ∀ m, step none m = none) (h2 : ∀ p, step (some p) .malleable = none)
    (h3 : ∀ c u d s, step (some (c, u)) (.nonMalleable d s) =
      some (c + (if s then 1 else 0), u && d == .unique)) :
    ∀ (ms : List Malleability) (c0 : Nat) (u0 : Bool) (c : Nat) (u : Bool),
      ms.foldl step (some (c0, u0)) = some (c, u) →
      ∃ ss : List Bool, ss.length = ms.length ∧ c = c0 + ss.count true ∧
        (u = true → u0 = true ∧ ms = ss.map (fun s => .nonMalleable .unique s))
  | [], c0, u0, c, u, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, by simp, fun hu => ⟨hu, rfl⟩⟩
  | m :: ms, c0, u0, c, u, h => by
    have hnone : ∀ l : List Malleability, l.foldl step none = none := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.foldl_cons, h1, ih]
    simp only [List.foldl_cons] at h
    cases m with
    | malleable => rw [h2, hnone] at h; cases h
    | nonMalleable d s =>
      rw [h3] at h
      obtain ⟨ss, hl, hc, hu⟩ := fold_step_spec h1 h2 h3 ms _ _ c u h
      refine ⟨s :: ss, by simp [hl], ?_, fun hu' => ?_⟩
      · rw [hc]; cases s <;> simp <;> omega
      · obtain ⟨h0, hms⟩ := hu hu'
        rw [Bool.and_eq_true] at h0
        refine ⟨h0.1, ?_⟩
        have hd : d = .unique := by simpa using h0.2
        rw [hd, hms]; rfl

private theorem mall_threshold_spec {k : Nat} {ms : List Malleability} {d : Dissat} {s : Bool}
    (h : Malleability.threshold k ms = .nonMalleable d s) :
    ∃ ss : List Bool, ms = ss.map (fun s => .nonMalleable .unique s) ∧
      ms.length - k ≤ ss.count true ∧ d ≠ .none ∧
      (d = .unique → ss.count true = ms.length) ∧ (s = true → ms.length - k < ss.count true) := by
  dsimp only [Malleability.threshold] at h
  split at h
  · cases h
  · rename_i c u hfold
    obtain ⟨ss, hl, hc, hu⟩ := fold_step_spec (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
      ms 0 true c u hfold
    split at h
    · cases h
    · rename_i hcond
      simp only [Malleability.nonMalleable.injEq] at h
      obtain ⟨hd, hs⟩ := h
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
        not_or] at hcond
      have hu' : u = true := by cases u <;> simp_all
      obtain ⟨_, hms⟩ := hu hu'
      simp only [Nat.zero_add] at hc
      subst hc
      refine ⟨ss, hms, by omega, ?_, fun hdu => ?_, fun hst => ?_⟩
      · rw [← hd]; split <;> simp
      · rw [← hd] at hdu; split at hdu
        · rename_i hh; simpa using hh
        · cases hdu
      · rw [← hs] at hst; simpa using hst

private theorem corr_threshold_spec {k : Nat} {cx : Correctness} {cs : List Correctness}
    {c : Correctness} (h : Correctness.threshold k (cx :: cs) = some c) :
    c.base = .B ∧ cx.base = .B ∧ cx.unit = true ∧ ∀ c' ∈ cs, c'.base = .W ∧ c'.unit = true := by
  have hall : ∀ (n : Nat) (l : List Correctness), 1 ≤ n →
      (l.zipIdx n).all (fun x => Correctness.threshChildOk (x.snd == 0) x.fst) = true →
      ∀ c' ∈ l, c'.base = .W ∧ c'.unit = true := by
    intro n l hn hl
    induction l generalizing n with
    | nil => intro c' hc'; cases hc'
    | cons a l ih =>
      change (Correctness.threshChildOk ((n == 0)) a &&
        (l.zipIdx (n + 1)).all (fun x => Correctness.threshChildOk (x.snd == 0) x.fst)) = true at hl
      rw [Bool.and_eq_true] at hl
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · have h0 : (n == 0) = false := by simp; omega
        have h1 := hl.1
        simp only [Correctness.threshChildOk, h0, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨h1.1.1, h1.1.2⟩
      · exact ih (n + 1) (by omega) hl.2 c' hc'
  unfold Correctness.threshold at h
  by_cases hok : (Correctness.threshChildOk true cx &&
      (cs.zipIdx 1).all fun x => Correctness.threshChildOk (x.snd == 0) x.fst) = true
  · simp [hok] at h
    subst h
    rw [Bool.and_eq_true] at hok
    have h1 := hok.1
    simp only [Correctness.threshChildOk, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨rfl, h1.1.1, h1.1.2, hall 1 cs (Nat.le_refl 1) hok.2⟩
  · simp [hok] at h

private theorem kids_of {E : Env} :
    ∀ (xs : List Ms) (ts : List Ty) (ss : List Bool), typeOfList xs = some ts →
      ts.map Ty.mall = ss.map (fun s => .nonMalleable .unique s) →
      (∀ x ∈ xs, ∀ t, typeOf x = some t → ∀ d s, t.mall = .nonMalleable d s →
        MallSound E x t.corr.base d s) →
      Kids E xs (ts.map fun t => t.corr.base) ss
  | [], ts, ss, hts, hm, _ => by
    simp only [typeOfList, Option.some.injEq] at hts; subst hts
    cases ss with
    | nil => trivial
    | cons _ _ => simp at hm
  | x :: xs, ts, ss, hts, hm, hih => by
    simp only [typeOfList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hts
    obtain ⟨tx, htx, ts', hts', rfl⟩ := hts
    cases ss with
    | nil => simp at hm
    | cons s ss =>
      simp only [List.map_cons, List.cons.injEq] at hm
      exact ⟨⟨tx, htx, rfl⟩, hih x (by simp) tx htx _ _ hm.1,
        kids_of xs ts' ss hts' hm.2 (fun y hy => hih y (by simp [hy]))⟩

private theorem replicate_of_all {ts : List Ty} (h : ∀ t ∈ ts, t.corr.base = .W ∧ t.corr.unit = true) :
    ts.map (fun t => t.corr.base) = List.replicate ts.length .W := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, (h t (by simp)).1,
      ih (fun t' ht' => h t' (by simp [ht']))]

/-- `thresh`: with `e` children and at least `n - k` signed ones, every canonical satisfaction is
unique for its key set, and dissatisfaction is unique when all children are signed. -/
private theorem mall_thresh {E : Env} (hE : EnvM E) {k : Nat} {xs : List Ms} {ts : List Ty}
    {c : Correctness} {d : Dissat} {s : Bool}
    (hts : typeOfList xs = some ts) (hk : 1 ≤ k) (hkn : k ≤ xs.length) (hkb : k < 256 ^ 3)
    (hnd : (keysOfList xs).Nodup)
    (hcc : Correctness.threshold k (ts.map Ty.corr) = some c)
    (hm : Malleability.threshold k (ts.map Ty.mall) = .nonMalleable d s)
    (hih : ∀ x ∈ xs, ∀ t, typeOf x = some t → ∀ d s, t.mall = .nonMalleable d s →
      MallSound E x t.corr.base d s) :
    MallSound E (.thresh k xs) c.base d s := by
  obtain ⟨ss, hms, hlo, hdn, hdu, hsg⟩ := mall_threshold_spec hm
  have hlen : xs.length = ts.length := (correctness_sound_list hE.toEnvC xs ts hts).1
  simp only [List.length_map] at hlo hdu hsg
  have hkids := kids_of xs ts ss hts hms hih
  cases xs with
  | nil => simp at hkn; omega
  | cons x xs' =>
    simp only [typeOfList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hts
    obtain ⟨tx, htx, ts', hts', rfl⟩ := hts
    have hlen' : xs'.length = ts'.length := by simpa using hlen
    obtain ⟨hcb, hbx, hux, hall0⟩ := corr_threshold_spec (k := k) (by simpa using hcc)
    rw [hcb]
    have hall : ∀ t ∈ ts', t.corr.base = .W ∧ t.corr.unit = true :=
      fun t ht => hall0 t.corr (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hbs : (tx :: ts').map (fun t => t.corr.base) = .B :: List.replicate xs'.length .W := by
      rw [List.map_cons, hbx, replicate_of_all hall, hlen']
    rw [hbs] at hkids
    have hn : (tx :: ts').length = xs'.length + 1 := by simp [hlen']
    rw [hn] at hlo hdu hsg
    have hkn' : k ≤ xs'.length + 1 := by simpa using hkn
    have hcnt : ∀ {v : Elem} {fl : List Bool},
        truthy v = true → v = (if k = fl.count true then [1] else []) → k = fl.count true := by
      intro v fl hv hvv
      by_cases h : k = fl.count true
      · exact h
      · rw [if_neg h] at hvv; subst hvv; simp [truthy] at hv
    refine { signed := ?_, forced := fun h => absurd h hdn, unique := ?_, nonMall := ?_ }
    · rintro hs ⟨W, v, hfr, hv⟩
      obtain ⟨fl, htp, hvv⟩ := thresh_split hE.zero htx hts' hbx hux hall hfr
      have h1 := kids_zero_count htp hkids
      have h2 := hsg hs
      have h3 := hcnt hv hvv
      simp at h1; omega
    · intro hd
      have hall1 := hdu hd
      obtain ⟨W0, fl0, htp0, hc0⟩ := kids_build_dis _ _ _ hkids
      refine ⟨W0, ?_, fun W' hW' => ?_⟩
      · have hf := thresh_frame_of_parts (k := k) hE.zero htx hts' hbx hux hall htp0
          (by rw [hc0]; decide)
        rw [hc0, if_neg (by omega)] at hf
        exact hf
      · obtain ⟨fl, htp, _⟩ := thresh_split hE.zero htx hts' hbx hux hall hW'
        have h1 := kids_zero_count htp hkids
        simp at h1
        exact kids_unique_zero htp htp0 hkids (by omega) hc0
    · rintro A ⟨W, v, hfr, hv⟩
      obtain ⟨fs, htp, hvv⟩ := thresh_split (hE.restrict A) htx hts' hbx hux hall hfr
      have hkfs := hcnt hv hvv
      have hz := kids_zcnt _ _ _ hkids
      have hle := tp_count_le htp
      simp at hz
      obtain ⟨cs, hcs, hccount⟩ := choose_flags (E := E) A (x :: xs')
        (.B :: List.replicate xs'.length .W) (by simp) (k - zcnt E (x :: xs') (.B :: List.replicate xs'.length .W)) (by omega)
      obtain ⟨B, W0, hB, htp0, huniq⟩ := thresh_build hE A _ _ ss cs hkids hnd hcs
      have hcsk : cs.count true = k := by omega
      have hfr0 := thresh_frame_of_parts (k := k) (hE.restrict B) htx hts' hbx hux hall htp0
        (by omega)
      rw [if_pos hcsk.symm] at hfr0
      refine ⟨B, W0, fun k' hk' => hB k' hk', ⟨[1], hfr0, rfl⟩, fun W' hW' => ?_⟩
      obtain ⟨v', hfr', hv'⟩ := hW'
      obtain ⟨fl, htp', hvv'⟩ := thresh_split (hE.restrict B) htx hts' hbx hux hall hfr'
      have := hcnt hv' hvv'
      exact (huniq W' fl htp').2 (by omega)

/-! ### Top-level type soundness -/


private theorem lift1_m {fc : Correctness → Option Correctness} {fm : Malleability → Malleability}
    {tx t : Ty} (h : Ty.lift1 fc fm tx = some t) : t.mall = fm tx.mall := by
  unfold Ty.lift1 at h
  cases hc : fc tx.corr with
  | none => simp [hc] at h
  | some c' => simp [hc] at h; subst h; rfl

private theorem lift2_m {fc : Correctness → Correctness → Option Correctness}
    {fm : Malleability → Malleability → Malleability} {tx ty t : Ty}
    (h : Ty.lift2 fc fm tx ty = some t) : t.mall = fm tx.mall ty.mall := by
  unfold Ty.lift2 at h
  cases hc : fc tx.corr ty.corr with
  | none => simp [hc] at h
  | some c' => simp [hc] at h; subst h; rfl

private theorem castAlt_b {x c : Correctness} (h : Correctness.castAlt x = some c) :
    x.base = .B ∧ c.base = .W := by
  unfold Correctness.castAlt at h; split at h <;> simp_all; subst h; rfl

private theorem castSwap_b {x c : Correctness} (h : Correctness.castSwap x = some c) :
    x.base = .B ∧ (x.input = .one ∨ x.input = .oneNonZero) ∧ c.base = .W := by
  unfold Correctness.castSwap at h; split at h <;> (try split at h) <;> simp_all <;> (subst h; rfl)

private theorem castCheck_b {x c : Correctness} (h : Correctness.castCheck x = some c) :
    x.base = .K ∧ c.base = .B := by
  unfold Correctness.castCheck at h; split at h <;> simp_all; subst h; rfl

private theorem castDupIf_b {x c : Correctness} (h : Correctness.castDupIf x = some c) :
    x.base = .V ∧ x.input = .zero ∧ c.base = .B := by
  unfold Correctness.castDupIf at h; split at h <;> (try split at h) <;> simp_all <;> (subst h; rfl)

private theorem castVerify_b {x c : Correctness} (h : Correctness.castVerify x = some c) :
    x.base = .B ∧ c.base = .V := by
  unfold Correctness.castVerify at h; split at h <;> simp_all; subst h; rfl

private theorem castNonZero_b {x c : Correctness} (h : Correctness.castNonZero x = some c) :
    x.base = .B ∧ (x.input = .oneNonZero ∨ x.input = .anyNonZero) ∧ c.base = .B := by
  unfold Correctness.castNonZero at h
  split at h
  · cases h
  · rename_i hin
    split at h
    · simp at h; subst h
      refine ⟨‹_›, ?_, rfl⟩
      cases hi : x.input <;> simp_all
    · cases h

private theorem castZeroNotEqual_b {x c : Correctness} (h : Correctness.castZeroNotEqual x = some c) :
    x.base = .B ∧ c.base = .B := by
  unfold Correctness.castZeroNotEqual at h; split at h <;> simp_all; subst h; rfl

private theorem andV_b {l r c : Correctness} (h : Correctness.andV l r = some c) :
    l.base = .V ∧ (r.base = .B ∨ r.base = .K ∨ r.base = .V) ∧ c.base = r.base := by
  unfold Correctness.andV at h
  cases hl : l.base <;> cases hr : r.base <;> simp [hl, hr] at h <;> subst h <;> simp

private theorem andB_b {l r c : Correctness} (h : Correctness.andB l r = some c) :
    l.base = .B ∧ r.base = .W ∧ c.base = .B := by
  unfold Correctness.andB at h
  cases hl : l.base <;> cases hr : r.base <;> simp [hl, hr] at h <;> subst h <;> simp

private theorem orB_b {l r c : Correctness} (h : Correctness.orB l r = some c) :
    l.base = .B ∧ r.base = .W ∧ c.base = .B := by
  unfold Correctness.orB at h
  cases hl : l.base <;> cases hr : r.base <;> simp [hl, hr] at h <;> (obtain ⟨_, _, h⟩ := h; subst h; simp)

private theorem orD_b {l r c : Correctness} (h : Correctness.orD l r = some c) :
    l.base = .B ∧ r.base = .B ∧ l.unit = true ∧ c.base = .B := by
  unfold Correctness.orD at h
  cases hl : l.base <;> cases hr : r.base <;> simp [hl, hr] at h <;> (obtain ⟨_, hu, h⟩ := h; subst h; simp [hu])

private theorem orC_b {l r c : Correctness} (h : Correctness.orC l r = some c) :
    l.base = .B ∧ r.base = .V ∧ l.unit = true ∧ c.base = .V := by
  unfold Correctness.orC at h
  cases hl : l.base <;> cases hr : r.base <;> simp [hl, hr] at h <;> (obtain ⟨_, hu, h⟩ := h; subst h; simp [hu])

private theorem orI_b {l r c : Correctness} (h : Correctness.orI l r = some c) :
    l.base = r.base ∧ (l.base = .B ∨ l.base = .K ∨ l.base = .V) ∧ c.base = l.base := by
  unfold Correctness.orI at h
  cases hl : l.base <;> cases hr : r.base <;> simp [hl, hr] at h <;> subst h <;> simp

private theorem andOr_b {a b c r : Correctness} (h : Correctness.andOr a b c = some r) :
    a.base = .B ∧ a.unit = true ∧ b.base = c.base ∧
      (b.base = .B ∨ b.base = .K ∨ b.base = .V) ∧ r.base = b.base := by
  unfold Correctness.andOr at h
  cases ha : a.base <;> cases hb : b.base <;> cases hc : c.base <;> simp [ha, hb, hc] at h <;>
    (obtain ⟨_, hu, h⟩ := h; subst h; simp [hu])

private theorem nodup_left {l1 l2 : List Elem} (h : (l1 ++ l2).Nodup) : l1.Nodup :=
  (List.nodup_append.mp h).1

private theorem nodup_right {l1 l2 : List Elem} (h : (l1 ++ l2).Nodup) : l2.Nodup :=
  (List.nodup_append.mp h).2.1

mutual
/-- Every well-typed fragment whose type is non-malleable (`m`) meets the operational
non-malleability specification of its `s` (signed), `f` (forced) and `e` (unique dissatisfaction)
properties, assuming distinct keys and the `EnvM` script-flag / cryptographic assumptions. -/
theorem malleability_sound {E : Env} (hE : EnvM E) : ∀ (φ : Ms) (t : Ty),
    typeOf φ = some t → WfMall φ →
    ∀ d s, t.mall = .nonMalleable d s → MallSound E φ t.corr.base d s
  | .tru, t, h, _, d, s, hm => by
    simp only [typeOf, Option.some.injEq] at h; subst h
    simp only [Ty.TRUE, Malleability.TRUE, Malleability.nonMalleable.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm; exact mall_tru
  | .fls, t, h, _, d, s, hm => by
    simp only [typeOf, Option.some.injEq] at h; subst h
    simp only [Ty.FALSE, Malleability.FALSE, Malleability.nonMalleable.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm; exact mall_fls
  | .pkK k, t, h, _, d, s, hm => by
    simp only [typeOf, Option.some.injEq] at h; subst h
    simp only [Ty.pkK, Malleability.pkK, Malleability.nonMalleable.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm; exact mall_pkK hE k
  | .pkH k, t, h, _, d, s, hm => by
    simp only [typeOf, Option.some.injEq] at h; subst h
    simp only [Ty.pkH, Malleability.pkH, Malleability.nonMalleable.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm; exact mall_pkH hE k
  | .after n, t, h, _, d, s, hm => by
    simp only [typeOf] at h; split at h
    · rename_i hn; simp only [Option.some.injEq] at h; subst h
      simp only [Ty.time, Malleability.time, Malleability.nonMalleable.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm; exact mall_after hn.1
    · cases h
  | .older n, t, h, _, d, s, hm => by
    simp only [typeOf] at h; split at h
    · rename_i hn; simp only [Option.some.injEq] at h; subst h
      simp only [Ty.time, Malleability.time, Malleability.nonMalleable.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm; exact mall_older hn.1
    · cases h
  | .hash kind hv, t, h, _, d, s, hm => by
    simp only [typeOf, Option.some.injEq] at h; subst h
    simp only [Ty.hash, Malleability.hash, Malleability.nonMalleable.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm; exact mall_hash hE kind hv
  | .multi k keys, t, h, hwf, d, s, hm => by
    simp only [typeOf] at h; split at h
    · rename_i hk; simp only [Option.some.injEq] at h; subst h
      simp only [Ty.multi, Malleability.multi, Malleability.nonMalleable.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨hnd, _⟩ := hwf
      exact mall_multi hE hk.1 hnd
    · cases h
  | .multiA k keys, t, h, hwf, d, s, hm => by
    simp only [typeOf] at h; split at h
    · rename_i hk; simp only [Option.some.injEq] at h; subst h
      simp only [Ty.multiA, Malleability.multiA, Malleability.nonMalleable.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨hnd, _⟩ := hwf
      exact mall_multiA hE hk.1 hk.2.1 hk.2.2 hnd
    · cases h
  | .alt x, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    have ⟨hbx, htb⟩ := castAlt_b (lift1_c hc)
    rw [lift1_m hc] at hm
    have mx := malleability_sound hE x tx htx hwf d s hm
    rw [hbx] at mx; rw [htb]
    exact mall_alt hE htx hbx mx
  | .swap x, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    have ⟨hbx, hin, htb⟩ := castSwap_b (lift1_c hc)
    rw [lift1_m hc] at hm
    have mx := malleability_sound hE x tx htx hwf d s hm
    rw [hbx] at mx; rw [htb]
    exact mall_swap hE htx hbx hin mx
  | .check x, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    have ⟨hbx, htb⟩ := castCheck_b (lift1_c hc)
    rw [lift1_m hc] at hm
    have mx := malleability_sound hE x tx htx hwf d s hm
    rw [hbx] at mx; rw [htb]
    exact mall_check hE htx hbx mx
  | .dupIf x, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    have ⟨hbx, hin, htb⟩ := castDupIf_b (lift1_c hc)
    rw [lift1_m hc] at hm
    rw [htb]
    cases hx : tx.mall with
    | malleable =>
      rw [hx] at hm; simp [Malleability.castDupIf, Malleability.castDissatIfForced] at hm
    | nonMalleable dx sx =>
      rw [hx] at hm
      simp only [Malleability.castDupIf, Malleability.castDissatIfForced,
        Malleability.nonMalleable.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have mx := malleability_sound hE x tx htx hwf dx sx hx
      rw [hbx] at mx
      exact mall_dupIf hE htx hbx hin mx
  | .verify x, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    have ⟨hbx, htb⟩ := castVerify_b (lift1_c hc)
    rw [lift1_m hc] at hm
    rw [htb]
    cases hx : tx.mall with
    | malleable =>
      rw [hx] at hm; simp [Malleability.castVerify, Malleability.withDissat] at hm
    | nonMalleable dx sx =>
      rw [hx] at hm
      simp only [Malleability.castVerify, Malleability.withDissat,
        Malleability.nonMalleable.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have mx := malleability_sound hE x tx htx hwf dx sx hx
      rw [hbx] at mx
      exact mall_verify hE htx hbx mx
  | .nonZero x, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    have ⟨hbx, hin, htb⟩ := castNonZero_b (lift1_c hc)
    rw [lift1_m hc] at hm
    rw [htb]
    cases hx : tx.mall with
    | malleable =>
      rw [hx] at hm; simp [Malleability.castNonZero, Malleability.castDissatIfForced] at hm
    | nonMalleable dx sx =>
      rw [hx] at hm
      simp only [Malleability.castNonZero, Malleability.castDissatIfForced,
        Malleability.nonMalleable.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have mx := malleability_sound hE x tx htx hwf dx sx hx
      rw [hbx] at mx
      exact mall_nonZero hE htx hbx hin mx
  | .zeroNotEqual x, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, hc⟩ := h
    have ⟨hbx, htb⟩ := castZeroNotEqual_b (lift1_c hc)
    rw [lift1_m hc] at hm
    have mx := malleability_sound hE x tx htx hwf d s hm
    rw [hbx] at mx; rw [htb]
    exact mall_zeroNotEqual hE htx hbx mx
  | .andV x y, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, ty, hty, hc⟩ := h
    have ⟨hbx, hby, htb⟩ := andV_b (lift2_c hc)
    rw [lift2_m hc] at hm
    obtain ⟨hnd0, hst⟩ := hwf
    have hnd : (keysOf x ++ keysOf y).Nodup := hnd0
    obtain ⟨sx', sy'⟩ : SmallThresh x ∧ SmallThresh y := hst
    rw [htb]
    cases hx : tx.mall with
    | malleable => rw [hx] at hm; simp [Malleability.andV] at hm
    | nonMalleable dx sx =>
      cases hy : ty.mall with
      | malleable => rw [hx, hy] at hm; simp [Malleability.andV] at hm
      | nonMalleable dy sy =>
        rw [hx, hy] at hm
        simp only [Malleability.andV, Malleability.nonMalleable.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have mx := malleability_sound hE x tx htx ⟨nodup_left hnd, sx'⟩ dx sx hx
        have my := malleability_sound hE y ty hty ⟨nodup_right hnd, sy'⟩ dy sy hy
        rw [hbx] at mx
        cases sx <;> cases dy <;> exact mall_andV hE htx hty hbx hby hnd mx my
  | .andB x y, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, ty, hty, hc⟩ := h
    have ⟨hbx, hby, htb⟩ := andB_b (lift2_c hc)
    rw [lift2_m hc] at hm
    obtain ⟨hnd0, hst⟩ := hwf
    have hnd : (keysOf x ++ keysOf y).Nodup := hnd0
    obtain ⟨sx', sy'⟩ : SmallThresh x ∧ SmallThresh y := hst
    rw [htb]
    cases hx : tx.mall with
    | malleable => rw [hx] at hm; simp [Malleability.andB] at hm
    | nonMalleable dx sx =>
      cases hy : ty.mall with
      | malleable => rw [hx, hy] at hm; simp [Malleability.andB] at hm
      | nonMalleable dy sy =>
        rw [hx, hy] at hm
        simp only [Malleability.andB, Malleability.nonMalleable.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have mx := malleability_sound hE x tx htx ⟨nodup_left hnd, sx'⟩ dx sx hx
        have my := malleability_sound hE y ty hty ⟨nodup_right hnd, sy'⟩ dy sy hy
        rw [hbx] at mx; rw [hby] at my
        exact mall_andB hE htx hty hbx hby hnd mx my
  | .orB x z, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    have ⟨hbx, hbz, htb⟩ := orB_b (lift2_c hc)
    rw [lift2_m hc] at hm
    obtain ⟨hnd0, hst⟩ := hwf
    have hnd : (keysOf x ++ keysOf z).Nodup := hnd0
    obtain ⟨sx', sz'⟩ : SmallThresh x ∧ SmallThresh z := hst
    rw [htb]
    cases hx : tx.mall with
    | malleable => rw [hx] at hm; simp [Malleability.orB] at hm
    | nonMalleable dx sx =>
      cases hz : tz.mall with
      | malleable => rw [hx, hz] at hm; simp [Malleability.orB] at hm
      | nonMalleable dz sz =>
        rw [hx, hz] at hm
        simp only [Malleability.orB] at hm
        split at hm
        · cases hm
        · rename_i hcond
          simp only [Malleability.nonMalleable.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          have hdx : dx = .unique := Classical.byContradiction fun h' => hcond (Or.inl h')
          have hdz : dz = .unique :=
            Classical.byContradiction fun h' => hcond (Or.inr (Or.inl h'))
          have hor : (sx || sz) = true := by
            cases hs : (sx || sz) with
            | true => rfl
            | false => exact absurd (Or.inr (Or.inr (by rw [hs]; rfl))) hcond
          subst hdx hdz
          have mx := malleability_sound hE x tx htx ⟨nodup_left hnd, sx'⟩ _ sx hx
          have mz := malleability_sound hE z tz htz ⟨nodup_right hnd, sz'⟩ _ sz hz
          rw [hbx] at mx; rw [hbz] at mz
          exact mall_orB hE htx htz hbx hbz hnd hor mx mz
  | .orD x z, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    have ⟨hbx, hbz, hux, htb⟩ := orD_b (lift2_c hc)
    rw [lift2_m hc] at hm
    obtain ⟨hnd0, hst⟩ := hwf
    have hnd : (keysOf x ++ keysOf z).Nodup := hnd0
    obtain ⟨sx', sz'⟩ : SmallThresh x ∧ SmallThresh z := hst
    rw [htb]
    cases hx : tx.mall with
    | malleable => rw [hx] at hm; simp [Malleability.orD] at hm
    | nonMalleable dx sx =>
      cases hz : tz.mall with
      | malleable => rw [hx, hz] at hm; simp [Malleability.orD] at hm
      | nonMalleable dz sz =>
        rw [hx, hz] at hm
        simp only [Malleability.orD] at hm
        split at hm
        · cases hm
        · rename_i hcond
          simp only [Malleability.nonMalleable.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          have hdx : dx = .unique := Classical.byContradiction fun h' => hcond (Or.inl h')
          have hor : (sx || sz) = true := by
            cases hs : (sx || sz) with
            | true => rfl
            | false => exact absurd (Or.inr (by rw [hs]; rfl)) hcond
          subst hdx
          have mx := malleability_sound hE x tx htx ⟨nodup_left hnd, sx'⟩ _ sx hx
          have mz := malleability_sound hE z tz htz ⟨nodup_right hnd, sz'⟩ _ sz hz
          rw [hbx] at mx; rw [hbz] at mz
          exact mall_orD hE htx htz hbx hbz hux hnd hor mx mz
  | .orC x z, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    have ⟨hbx, hbz, hux, htb⟩ := orC_b (lift2_c hc)
    rw [lift2_m hc] at hm
    obtain ⟨hnd0, hst⟩ := hwf
    have hnd : (keysOf x ++ keysOf z).Nodup := hnd0
    obtain ⟨sx', sz'⟩ : SmallThresh x ∧ SmallThresh z := hst
    rw [htb]
    cases hx : tx.mall with
    | malleable => rw [hx] at hm; simp [Malleability.orC] at hm
    | nonMalleable dx sx =>
      cases hz : tz.mall with
      | malleable => rw [hx, hz] at hm; simp [Malleability.orC] at hm
      | nonMalleable dz sz =>
        rw [hx, hz] at hm
        simp only [Malleability.orC] at hm
        split at hm
        · cases hm
        · rename_i hcond
          simp only [Malleability.nonMalleable.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          have hdx : dx = .unique := Classical.byContradiction fun h' => hcond (Or.inl h')
          have hor : (sx || sz) = true := by
            cases hs : (sx || sz) with
            | true => rfl
            | false => exact absurd (Or.inr (by rw [hs]; rfl)) hcond
          subst hdx
          have mx := malleability_sound hE x tx htx ⟨nodup_left hnd, sx'⟩ _ sx hx
          have mz := malleability_sound hE z tz htz ⟨nodup_right hnd, sz'⟩ _ sz hz
          rw [hbx] at mx; rw [hbz] at mz
          exact mall_orC hE htx htz hbx hbz hux hnd hor mx mz
  | .orI x z, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, tz, htz, hc⟩ := h
    have ⟨hb, hbv, htb⟩ := orI_b (lift2_c hc)
    rw [lift2_m hc] at hm
    obtain ⟨hnd0, hst⟩ := hwf
    have hnd : (keysOf x ++ keysOf z).Nodup := hnd0
    obtain ⟨sx', sz'⟩ : SmallThresh x ∧ SmallThresh z := hst
    rw [htb]
    cases hx : tx.mall with
    | malleable => rw [hx] at hm; simp [Malleability.orI] at hm
    | nonMalleable dx sx =>
      cases hz : tz.mall with
      | malleable => rw [hx, hz] at hm; simp [Malleability.orI] at hm
      | nonMalleable dz sz =>
        rw [hx, hz] at hm
        simp only [Malleability.orI] at hm
        split at hm
        · cases hm
        · rename_i hcond
          simp only [Malleability.nonMalleable.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          have hor : (sx || sz) = true := by
            cases hs : (sx || sz) with
            | true => rfl
            | false => exact absurd (by rw [hs]; rfl) hcond
          have mx := malleability_sound hE x tx htx ⟨nodup_left hnd, sx'⟩ _ sx hx
          have mz := malleability_sound hE z tz htz ⟨nodup_right hnd, sz'⟩ _ sz hz
          rw [← hb] at mz
          cases dx <;> cases dz <;> exact mall_orI hE htx htz hb hbv hnd hor mx mz
  | .andOr x y z, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tx, htx, ty, hty, tz, htz, hc⟩ := h
    have hcc : Correctness.andOr tx.corr ty.corr tz.corr = some t.corr := by
      unfold Ty.andOr at hc
      cases h0 : Correctness.andOr tx.corr ty.corr tz.corr with
      | none => simp [h0] at hc
      | some c' => simp [h0] at hc; subst hc; rfl
    have hmt : t.mall = Malleability.andOr tx.mall ty.mall tz.mall := by
      unfold Ty.andOr at hc
      cases h0 : Correctness.andOr tx.corr ty.corr tz.corr with
      | none => simp [h0] at hc
      | some c' => simp [h0] at hc; subst hc; rfl
    have ⟨hbx, hux, hbyz, hbv, htb⟩ := andOr_b hcc
    rw [hmt] at hm
    obtain ⟨hnd0, hst⟩ := hwf
    have hnd : (keysOf x ++ keysOf y ++ keysOf z).Nodup := hnd0
    obtain ⟨sx', sy', sz'⟩ : SmallThresh x ∧ SmallThresh y ∧ SmallThresh z := hst
    have hnd_xy := nodup_left hnd
    rw [htb]
    cases hx : tx.mall with
    | malleable => rw [hx] at hm; simp [Malleability.andOr] at hm
    | nonMalleable dx sx =>
      cases hy : ty.mall with
      | malleable => rw [hx, hy] at hm; simp [Malleability.andOr] at hm
      | nonMalleable dy sy =>
        cases hz : tz.mall with
        | malleable => rw [hx, hy, hz] at hm; simp [Malleability.andOr] at hm
        | nonMalleable dz sz =>
          rw [hx, hy, hz] at hm
          simp only [Malleability.andOr] at hm
          split at hm
          · cases hm
          · rename_i hcond
            simp only [Malleability.nonMalleable.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            have hdx : dx = .unique := Classical.byContradiction fun h' => hcond (Or.inl h')
            have hor : (sx || sy || sz) = true := by
              cases hs : (sx || sy || sz) with
              | true => rfl
              | false => exact absurd (Or.inr (by rw [hs]; rfl)) hcond
            subst hdx
            have mx := malleability_sound hE x tx htx ⟨nodup_left hnd_xy, sx'⟩ _ sx hx
            have my := malleability_sound hE y ty hty ⟨nodup_right hnd_xy, sy'⟩ _ sy hy
            have mz := malleability_sound hE z tz htz ⟨nodup_right hnd, sz'⟩ _ sz hz
            rw [hbx] at mx; rw [← hbyz] at mz
            cases sx <;> cases dy <;> cases dz <;>
              exact mall_andOr hE htx hty htz hbx hux hbyz hbv hnd hor mx my mz
  | .thresh k xs, t, h, hwf, d, s, hm => by
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ts, hts, hth⟩ := h
    split at hth
    · rename_i hk
      have hcc : Correctness.threshold k (ts.map Ty.corr) = some t.corr := by
        unfold Ty.threshold at hth
        cases h0 : Correctness.threshold k (ts.map Ty.corr) with
        | none => simp [h0] at hth
        | some c' => simp [h0] at hth; subst hth; rfl
      have hmt : t.mall = Malleability.threshold k (ts.map Ty.mall) := by
        unfold Ty.threshold at hth
        cases h0 : Correctness.threshold k (ts.map Ty.corr) with
        | none => simp [h0] at hth
        | some c' => simp [h0] at hth; subst hth; rfl
      rw [hmt] at hm
      obtain ⟨hnd0, hst⟩ := hwf
      have hnd : (keysOfList xs).Nodup := hnd0
      obtain ⟨hkb, hsl⟩ : k < 256 ^ 3 ∧ SmallThreshList xs := hst
      exact mall_thresh hE hts hk.1 hk.2 hkb hnd hcc hm
        (malleability_sound_list hE xs ts hts hsl hnd)
    · cases hth

/-- List form of `malleability_sound` for `thresh` children. -/
theorem malleability_sound_list {E : Env} (hE : EnvM E) : ∀ (xs : List Ms) (ts : List Ty),
    typeOfList xs = some ts → SmallThreshList xs → (keysOfList xs).Nodup →
    ∀ x ∈ xs, ∀ t, typeOf x = some t → ∀ d s, t.mall = .nonMalleable d s →
      MallSound E x t.corr.base d s
  | [], _, _, _, _, x, hx, _, _, _, _, _ => absurd hx List.not_mem_nil
  | y :: ys, ts, hts, hst, hnd, x, hx, t, htx, d, s, hm => by
    simp only [typeOfList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hts
    obtain ⟨ty, hty, ts', hts', rfl⟩ := hts
    obtain ⟨sy, sys⟩ : SmallThresh y ∧ SmallThreshList ys := hst
    have hnd' : (keysOf y ++ keysOfList ys).Nodup := hnd
    have hy := fun d s hm => malleability_sound hE y ty hty ⟨nodup_left hnd', sy⟩ d s hm
    have hys := malleability_sound_list hE ys ts' hts' sys (nodup_right hnd')
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hty, Option.some.injEq] at htx; subst htx
      exact hy d s hm
    · exact hys x hx t htx d s hm
end

/-- **Miniscript type soundness.** For every Miniscript fragment accepted by rust-miniscript's
type checker (`typeOf φ = some t`, mirroring `Type::type_check`):

1. (*correctness*, B/V/K/W, z/o/n, d, u) every successful execution consumes a witness in the
   shape prescribed by `t.corr` and its satisfactions imply the lifted spending policy
   (`Sound`), and canonical dissatisfactions exist whenever `d` is claimed;
2. (*`Type::sanity_checks`*) the debug assertions of upstream's `sanity_checks` hold;
3. (*non-malleability*, s/f/e/m) if additionally keys are distinct and `thresh` counts fit a
   4-byte script number (`WfMall φ`), and the script flags / cryptographic assumptions `EnvM`
   hold, then a non-malleable type `.nonMalleable d s` is operationally sound: signed fragments
   cannot be satisfied without signatures, forced fragments cannot be dissatisfied, unique
   dissatisfactions are unique, and every satisfaction can be canonicalised to one that a
   third party cannot malleate. -/
theorem miniscript_type_soundness {E : Env} (hE : EnvM E) {φ : Ms} {t : Ty}
    (ht : typeOf φ = some t) (hwf : WfMall φ) :
    Sound E φ t.corr ∧ TypeSanity t ∧
      (∀ d s, t.mall = .nonMalleable d s → MallSound E φ t.corr.base d s) :=
  ⟨correctness_sound hE.toEnvC φ t ht, type_sanity ht, malleability_sound hE φ t ht hwf⟩

end TypeSystem
