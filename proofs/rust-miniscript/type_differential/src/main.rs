//! Differential check of rust-miniscript's B/V/K/W + z/o/n/d/u + s/f/e/m type rules
//! (`src/miniscript/types/{correctness,malleability,mod}.rs`) at
//! adf262b349c2837d6e3368c3e057568710c442c8 against an independent transcription of the
//! BIP-379 / Bitcoin Core `ComputeType` rules (bit-flag style, written from the spec table,
//! not from the Rust code).
//!
//! Method: type-directed exhaustive closure. Starting from every leaf fragment, repeatedly
//! apply every wrapper / combinator (`a s c d v j n`, `and_v and_b or_b or_c or_d or_i`,
//! `andor`, `thresh(k, 1..=3 children)`) to *every* tuple of representatives of the
//! reachable types, until no new type appears. Because each type rule is a function of the
//! children's types only, this covers every rule application on every reachable child-type
//! tuple. For every application we compare:
//!   * validity (Rust `Err` <=> reference "Requires" violated),
//!   * base, z, o, n, d, u (Tapscript `d:X` compared against the P2WSH rule, see below),
//!   * m, and (when m) s, f, e,
//!   * no `debug_assert!` in `Type::sanity_checks` fires (built with debug-assertions),
//!   * for B-typed results: `decode_consensus(encode(ms)) == ms` (script round-trip).
//!
//! Run: `cargo run --release` (exits non-zero on any unexplained mismatch).

use std::collections::HashMap;
use std::panic;
use std::sync::Arc;

use miniscript::bitcoin::hashes::{hash160, ripemd160, sha256, Hash};
use miniscript::bitcoin::secp256k1::{Secp256k1, SecretKey};
use miniscript::bitcoin::{PublicKey, XOnlyPublicKey};
use miniscript::miniscript::types::{Base, Dissat, Input, Malleability, Type};
use miniscript::{
    hash256, AbsLockTime, Miniscript, RelLockTime, ScriptContext, Segwitv0, Tap, Terminal,
    Threshold, ToPublicKey,
};

// ------------------------------------------------------------------ reference (BIP-379)

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct R {
    base: char,
    z: bool,
    o: bool,
    n: bool,
    d: bool,
    u: bool,
    e: bool,
    f: bool,
    s: bool,
    m: bool,
}

const fn leaf(base: char, z: bool, o: bool, n: bool, d: bool, u: bool, e: bool, f: bool, s: bool) -> R {
    R { base, z, o, n, d, u, e, f, s, m: true }
}

fn r_alt(x: R) -> Option<R> {
    (x.base == 'B').then_some(R { base: 'W', z: false, o: false, n: false, ..x })
}
fn r_swap(x: R) -> Option<R> {
    (x.base == 'B' && x.o).then_some(R { base: 'W', z: false, o: false, n: false, ..x })
}
fn r_check(x: R) -> Option<R> {
    (x.base == 'K').then_some(R { base: 'B', u: true, s: true, ..x })
}
fn r_dupif(x: R, tap: bool) -> Option<R> {
    (x.base == 'V' && x.z).then_some(R {
        base: 'B', z: false, o: true, n: true, d: true, u: tap, e: x.f, f: false, s: x.s, m: x.m,
    })
}
fn r_verify(x: R) -> Option<R> {
    (x.base == 'B').then_some(R { base: 'V', d: false, u: false, e: false, f: true, ..x })
}
fn r_nonzero(x: R) -> Option<R> {
    (x.base == 'B' && x.n).then_some(R { base: 'B', z: false, n: true, d: true, e: x.f, f: false, ..x })
}
fn r_zne(x: R) -> Option<R> {
    (x.base == 'B').then_some(R { u: true, ..x })
}
fn r_and_v(x: R, y: R) -> Option<R> {
    if x.base != 'V' || y.base == 'W' {
        return None;
    }
    Some(R {
        base: y.base,
        z: x.z && y.z,
        o: (x.o && y.z) || (x.z && y.o),
        n: x.n || (x.z && y.n),
        d: x.d && y.d,
        u: y.u,
        e: false,
        f: y.f || x.s,
        s: x.s || y.s,
        m: x.m && y.m,
    })
}
fn r_and_b(x: R, y: R) -> Option<R> {
    if x.base != 'B' || y.base != 'W' {
        return None;
    }
    Some(R {
        base: 'B',
        z: x.z && y.z,
        o: (x.o && y.z) || (x.z && y.o),
        n: x.n || (x.z && y.n),
        d: x.d && y.d,
        u: true,
        e: x.e && y.e && x.s && y.s,
        f: (x.f && y.f) || (x.s && x.f) || (y.s && y.f),
        s: x.s || y.s,
        m: x.m && y.m,
    })
}
fn r_or_b(x: R, z: R) -> Option<R> {
    if !(x.base == 'B' && x.d && z.base == 'W' && z.d) {
        return None;
    }
    Some(R {
        base: 'B',
        z: x.z && z.z,
        o: (x.z && z.o) || (z.z && x.o),
        n: false,
        d: true,
        u: true,
        e: x.e && z.e,
        f: false,
        s: x.s && z.s,
        m: x.m && z.m && x.e && z.e && (x.s || z.s),
    })
}
fn r_or_c(x: R, z: R) -> Option<R> {
    if !(x.base == 'B' && x.d && x.u && z.base == 'V') {
        return None;
    }
    Some(R {
        base: 'V',
        z: x.z && z.z,
        o: x.o && z.z,
        n: false,
        d: false,
        u: false,
        e: false,
        f: true,
        s: x.s && z.s,
        m: x.m && z.m && x.e && (x.s || z.s),
    })
}
fn r_or_d(x: R, z: R) -> Option<R> {
    if !(x.base == 'B' && x.d && x.u && z.base == 'B') {
        return None;
    }
    Some(R {
        base: 'B',
        z: x.z && z.z,
        o: x.o && z.z,
        n: false,
        d: z.d,
        u: z.u,
        e: z.e,
        f: z.f,
        s: x.s && z.s,
        m: x.m && z.m && x.e && (x.s || z.s),
    })
}
fn r_or_i(x: R, z: R) -> Option<R> {
    if x.base != z.base || x.base == 'W' {
        return None;
    }
    Some(R {
        base: x.base,
        z: false,
        o: x.z && z.z,
        n: false,
        d: x.d || z.d,
        u: x.u && z.u,
        e: (x.e && z.f) || (x.f && z.e),
        f: x.f && z.f,
        s: x.s && z.s,
        m: x.m && z.m && (x.s || z.s),
    })
}
fn r_andor(x: R, y: R, z: R) -> Option<R> {
    if !(x.base == 'B' && x.d && x.u && y.base == z.base && y.base != 'W') {
        return None;
    }
    Some(R {
        base: y.base,
        z: x.z && y.z && z.z,
        o: (x.z && y.o && z.o) || (x.o && y.z && z.z),
        n: false,
        d: z.d,
        u: y.u && z.u,
        e: z.e && (x.s || y.f),
        f: z.f && (x.s || y.f),
        s: z.s && (x.s || y.s),
        m: x.m && y.m && z.m && x.e && (x.s || y.s || z.s),
    })
}
fn r_thresh(k: usize, xs: &[R]) -> Option<R> {
    let n = xs.len();
    let mut args = 0;
    let (mut all_e, mut all_m, mut ns) = (true, true, 0usize);
    for (i, x) in xs.iter().enumerate() {
        let want = if i == 0 { 'B' } else { 'W' };
        if !(x.base == want && x.d && x.u) {
            return None;
        }
        all_e &= x.e;
        all_m &= x.m;
        ns += x.s as usize;
        args += if x.z { 0 } else if x.o { 1 } else { 2 };
    }
    Some(R {
        base: 'B',
        z: args == 0,
        o: args == 1,
        n: false,
        d: true,
        u: true,
        e: all_e && ns == n,
        f: false,
        s: ns >= n - k + 1,
        m: all_e && all_m && ns >= n - k,
    })
}

// ------------------------------------------------------------------ rust Type -> flags

fn of_rust(t: &Type) -> R {
    let base = match t.corr.base {
        Base::B => 'B',
        Base::K => 'K',
        Base::V => 'V',
        Base::W => 'W',
    };
    let (z, o, n) = match t.corr.input {
        Input::Zero => (true, false, false),
        Input::One => (false, true, false),
        Input::OneNonZero => (false, true, true),
        Input::Any => (false, false, false),
        Input::AnyNonZero => (false, false, true),
    };
    let (e, f, s, m) = match t.mall {
        Malleability::Malleable => (false, false, false, false),
        Malleability::NonMalleable { dissat, signed } => {
            (dissat == Dissat::Unique, dissat == Dissat::None, signed, true)
        }
    };
    R { base, z, o, n, d: t.corr.dissatisfiable, u: t.corr.unit, e, f, s, m }
}

/// BIP-379: "Implementors ... should always return false for malleable expressions."
fn normalize(r: R) -> R {
    if r.m {
        r
    } else {
        R { e: false, f: false, s: false, ..r }
    }
}

// ------------------------------------------------------------------ closure driver

#[derive(Default, Debug)]
struct Stats {
    applications: u64,
    agree_valid: u64,
    agree_invalid: u64,
    mismatches: u64,
    conservative_dupif_u: u64,
    panics: u64,
    roundtrips: u64,
    roundtrip_fail: u64,
}

type Ms<Ctx> = Miniscript<<Ctx as ScriptContext>::Key, Ctx>;

fn try_ast<Ctx: ScriptContext>(t: Terminal<Ctx::Key, Ctx>, st: &mut Stats) -> Option<Result<Ms<Ctx>, ()>> {
    let r = panic::catch_unwind(panic::AssertUnwindSafe(|| Miniscript::from_ast(t)));
    match r {
        Err(_) => {
            st.panics += 1;
            None
        }
        Ok(Ok(ms)) => Some(Ok(ms)),
        Ok(Err(_)) => Some(Err(())),
    }
}

struct Closure<Ctx: ScriptContext> {
    reps: Vec<(Arc<Ms<Ctx>>, R)>,
    seen: HashMap<(Type, R), usize>,
    tap: bool,
    st: Stats,
    examples: Vec<String>,
}

impl<Ctx: ScriptContext> Closure<Ctx>
where
    Ctx::Key: ToPublicKey,
{
    fn check(&mut self, t: Terminal<Ctx::Key, Ctx>, reference: Option<R>, new: &mut Vec<(Arc<Ms<Ctx>>, R)>) {
        self.st.applications += 1;
        let shown = format!("{}", t);
        let Some(res) = try_ast::<Ctx>(t, &mut self.st) else {
            self.examples.push(format!("PANIC {}", shown));
            return;
        };
        match (res, reference) {
            (Err(()), None) => self.st.agree_invalid += 1,
            (Ok(ms), Some(r)) => {
                let got = normalize(of_rust(&ms.ty));
                let want = normalize(r);
                if got == want {
                    self.st.agree_valid += 1;
                } else {
                    self.st.mismatches += 1;
                    if self.examples.len() < 20 {
                        self.examples.push(format!("MISMATCH {} rust={:?} bip={:?}", shown, got, want));
                    }
                }
                if ms.ty.corr.base == Base::B {
                    self.st.roundtrips += 1;
                    let enc = ms.encode();
                    match Miniscript::<Ctx::Key, Ctx>::decode_consensus(&enc) {
                        Ok(dec) if dec.encode() == enc => {}
                        other => {
                            self.st.roundtrip_fail += 1;
                            if self.examples.len() < 20 {
                                self.examples.push(format!("ROUNDTRIP {} -> {:?}", shown, other.map(|m| m.to_string())));
                            }
                        }
                    }
                }
                // keep the *rust* type as key (exact Type, including s/f/e); reference flags carried along
                if !self.seen.contains_key(&(ms.ty, r)) {
                    self.seen.insert((ms.ty, r), usize::MAX);
                    new.push((Arc::new(ms), r));
                }
            }
            (Ok(ms), None) => {
                self.st.mismatches += 1;
                self.examples.push(format!("RUST-ACCEPTS {} as {}", shown, ms.ty));
            }
            (Err(()), Some(r)) => {
                self.st.mismatches += 1;
                self.examples.push(format!("RUST-REJECTS {} bip={:?}", shown, r));
            }
        }
    }

    fn round(&mut self, from: usize) -> usize {
        let mut new = Vec::new();
        let reps = self.reps.clone();
        let n = reps.len();
        let tap = self.tap;
        for i in 0..n {
            let (x, rx) = reps[i].clone();
            let fresh_x = i >= from;
            if fresh_x {
                self.check(Terminal::Alt(x.clone()), r_alt(rx), &mut new);
                self.check(Terminal::Swap(x.clone()), r_swap(rx), &mut new);
                self.check(Terminal::Check(x.clone()), r_check(rx), &mut new);
                // BIP-379 makes `d:X` `u` in Tapscript only; rust-miniscript never does (conservative,
                // sound: u is only ever *required*, never assumed false). Compare against the
                // P2WSH rule in both contexts and count the Tapscript divergences separately.
                if tap && r_dupif(rx, true).is_some() {
                    self.st.conservative_dupif_u += 1;
                }
                self.check(Terminal::DupIf(x.clone()), r_dupif(rx, false), &mut new);
                self.check(Terminal::Verify(x.clone()), r_verify(rx), &mut new);
                self.check(Terminal::NonZero(x.clone()), r_nonzero(rx), &mut new);
                self.check(Terminal::ZeroNotEqual(x.clone()), r_zne(rx), &mut new);
                self.check(Terminal::Thresh(Threshold::new(1, vec![x.clone()]).unwrap()), r_thresh(1, &[rx]), &mut new);
            }
            for j in 0..n {
                let (y, ry) = reps[j].clone();
                let fresh_xy = fresh_x || j >= from;
                if fresh_xy {
                    self.check(Terminal::AndV(x.clone(), y.clone()), r_and_v(rx, ry), &mut new);
                    self.check(Terminal::AndB(x.clone(), y.clone()), r_and_b(rx, ry), &mut new);
                    self.check(Terminal::OrB(x.clone(), y.clone()), r_or_b(rx, ry), &mut new);
                    self.check(Terminal::OrC(x.clone(), y.clone()), r_or_c(rx, ry), &mut new);
                    self.check(Terminal::OrD(x.clone(), y.clone()), r_or_d(rx, ry), &mut new);
                    self.check(Terminal::OrI(x.clone(), y.clone()), r_or_i(rx, ry), &mut new);
                    for k in 1..=2 {
                        self.check(
                            Terminal::Thresh(Threshold::new(k, vec![x.clone(), y.clone()]).unwrap()),
                            r_thresh(k, &[rx, ry]),
                            &mut new,
                        );
                    }
                }
                for l in 0..n {
                    if !(fresh_xy || l >= from) {
                        continue;
                    }
                    let (z, rz) = reps[l].clone();
                    self.check(Terminal::AndOr(x.clone(), y.clone(), z.clone()), r_andor(rx, ry, rz), &mut new);
                    // 3-child thresh: only base-plausible tuples (others are covered for n<=2)
                    if rx.base == 'B' && ry.base == 'W' && rz.base == 'W' {
                        for k in 1..=3 {
                            self.check(
                                Terminal::Thresh(Threshold::new(k, vec![x.clone(), y.clone(), z.clone()]).unwrap()),
                                r_thresh(k, &[rx, ry, rz]),
                                &mut new,
                            );
                        }
                    }
                }
            }
        }
        let added = new.len();
        self.reps.extend(new);
        added
    }
}

fn run<Ctx: ScriptContext>(name: &str, leaves: Vec<(Terminal<Ctx::Key, Ctx>, R)>, tap: bool) -> Stats
where
    Ctx::Key: ToPublicKey,
{
    let mut c = Closure::<Ctx> { reps: Vec::new(), seen: HashMap::new(), tap, st: Stats::default(), examples: vec![] };
    let mut new = Vec::new();
    for (t, r) in leaves {
        c.check(t, Some(r), &mut new);
    }
    c.reps.extend(new);
    let mut from = 0;
    let mut round = 0;
    loop {
        let before = c.reps.len();
        let added = c.round(from);
        round += 1;
        eprintln!("[{name}] round {round}: {} types (+{added}), {} applications", c.reps.len(), c.st.applications);
        if added == 0 {
            break;
        }
        from = before;
    }
    for e in &c.examples {
        println!("[{name}] {e}");
    }
    println!("[{name}] reachable types: {}", c.reps.len());
    println!("[{name}] {:?}", c.st);
    c.st
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let secp = Secp256k1::new();
    let sk = |i: u8| SecretKey::from_slice(&[i; 32]).unwrap();
    let pk = |i: u8| PublicKey::new(sk(i).public_key(&secp));
    let xk = |i: u8| XOnlyPublicKey::from(sk(i).public_key(&secp));
    let after = || AbsLockTime::from_consensus(1).unwrap();
    let older = || RelLockTime::from_consensus(1).unwrap();
    let h32 = sha256::Hash::hash(b"x");
    let hh = hash256::Hash::from_byte_array([7; 32]);
    let r160 = ripemd160::Hash::hash(b"x");
    let h160 = hash160::Hash::hash(b"x");

    let zero = leaf('B', true, false, false, true, true, true, false, true);
    let one = leaf('B', true, false, false, false, true, false, true, false);
    let pkk = leaf('K', false, true, true, true, true, true, false, true);
    let pkh = leaf('K', false, false, true, true, true, true, false, true);
    let time = leaf('B', true, false, false, false, false, false, true, false);
    let hash = leaf('B', false, true, true, true, true, false, false, false);
    let multi = leaf('B', false, false, true, true, true, true, false, true);
    let multi_a = leaf('B', false, false, false, true, true, true, false, true);

    let seg: Vec<(Terminal<PublicKey, Segwitv0>, R)> = vec![
        (Terminal::False, zero),
        (Terminal::True, one),
        (Terminal::PkK(pk(1)), pkk),
        (Terminal::PkH(pk(2)), pkh),
        (Terminal::RawPkH(h160), pkh),
        (Terminal::After(after()), time),
        (Terminal::Older(older()), time),
        (Terminal::Sha256(h32), hash),
        (Terminal::Hash256(hh), hash),
        (Terminal::Ripemd160(r160), hash),
        (Terminal::Hash160(h160), hash),
        (Terminal::Multi(Threshold::new(1, vec![pk(3), pk(4)]).unwrap()), multi),
        (Terminal::Multi(Threshold::new(2, vec![pk(3), pk(4)]).unwrap()), multi),
        (Terminal::SortedMulti(Threshold::new(1, vec![pk(5), pk(6)]).unwrap()), multi),
    ];
    let tapl: Vec<(Terminal<XOnlyPublicKey, Tap>, R)> = vec![
        (Terminal::False, zero),
        (Terminal::True, one),
        (Terminal::PkK(xk(1)), pkk),
        (Terminal::PkH(xk(2)), pkh),
        (Terminal::After(after()), time),
        (Terminal::Older(older()), time),
        (Terminal::Sha256(h32), hash),
        (Terminal::Hash256(hh), hash),
        (Terminal::Ripemd160(r160), hash),
        (Terminal::Hash160(h160), hash),
        (Terminal::MultiA(Threshold::new(1, vec![xk(3), xk(4)]).unwrap()), multi_a),
        (Terminal::MultiA(Threshold::new(2, vec![xk(3), xk(4)]).unwrap()), multi_a),
        (Terminal::SortedMultiA(Threshold::new(1, vec![xk(5), xk(6)]).unwrap()), multi_a),
    ];
    let a = run::<Segwitv0>("segwitv0", seg, false);
    let b = run::<Tap>("tap", tapl, true);
    let bad = a.mismatches + b.mismatches + a.panics + b.panics + a.roundtrip_fail + b.roundtrip_fail;
    println!("TOTAL applications={} mismatches={} panics={} roundtrip_fail={} conservative_dupif_u(tap)={}",
        a.applications + b.applications, a.mismatches + b.mismatches, a.panics + b.panics,
        a.roundtrip_fail + b.roundtrip_fail, b.conservative_dupif_u);
    if bad != 0 {
        std::process::exit(1);
    }
}
