//! Differential falsification harness for rust-miniscript's timelock-mixing detector
//! (`TimelockInfo::combine_threshold`, `Policy::check_timelocks`,
//! `Miniscript::has_mixed_timelocks`) at rev adf262b349c2837d6e3368c3e057568710c442c8.
//!
//! Oracle (independent of `TimelockInfo`): enumerate every satisfaction of a policy /
//! miniscript (and -> product, or -> any child, thresh k -> every k-subset, unsat -> none)
//! and report Conflict iff some satisfaction contains both a height- and a time-based lock
//! of the same kind (CLTV or CSV). Two oracle implementations are cross-checked:
//!  * `leafsets`: literal sets of leaf indices (small trees only);
//!  * `Sats`: the same enumeration quotiented by lock class (a 16-bit set of 4-bit class
//!    masks). Conflict depends only on the union of classes, so the quotient is exact.
//!
//! Lock classification is done from the raw consensus u32 per BIP65/BIP68/BIP112:
//! CLTV: n < 500_000_000 => height, else time. CSV: bit 22 set => time, else height.

use std::collections::BTreeMap;
use std::num::NonZeroU32;
use std::str::FromStr;
use std::sync::Arc;

use miniscript::bitcoin::secp256k1::{Secp256k1, SecretKey};
use miniscript::bitcoin::PublicKey;
use miniscript::policy::compiler::CompilerError;
use miniscript::policy::concrete::{Policy, PolicyError};
use miniscript::{
    AbsLockTime, Miniscript, MiniscriptKey, RelLockTime,
    ScriptContext, Segwitv0, Tap, Terminal, Threshold, ValidationError, ValidationParams,
};

// ---------------------------------------------------------------- oracle

const CH: u8 = 1; // CLTV height
const CT: u8 = 2; // CLTV time
const SH: u8 = 4; // CSV height
const ST: u8 = 8; // CSV time
type Sats = u16; // bit m set <=> some satisfaction has lock-class union m

fn after_class(n: u32) -> u8 { if n < 500_000_000 { CH } else { CT } }
fn older_class(n: u32) -> u8 { if n & (1 << 22) != 0 { ST } else { SH } }
fn mask_conflict(m: u8) -> bool { m & (CH | CT) == (CH | CT) || m & (SH | ST) == (SH | ST) }
fn sats_conflict(s: Sats) -> bool { (0..16u8).any(|m| s >> m & 1 == 1 && mask_conflict(m)) }
fn one(m: u8) -> Sats { 1 << m }
fn product(a: Sats, b: Sats) -> Sats {
    let mut r = 0;
    for i in 0..16 {
        if a >> i & 1 == 1 {
            for j in 0..16 {
                if b >> j & 1 == 1 {
                    r |= 1 << (i | j);
                }
            }
        }
    }
    r
}
/// Every k-subset of children, explicitly enumerated.
fn thresh_sats(k: usize, subs: &[Sats]) -> Sats {
    let n = subs.len();
    assert!(n < 32);
    let mut r = 0;
    for sel in 0u32..(1 << n) {
        if sel.count_ones() as usize != k {
            continue;
        }
        let mut acc = one(0);
        for (i, s) in subs.iter().enumerate() {
            if sel >> i & 1 == 1 {
                acc = product(acc, *s);
            }
        }
        r |= acc;
    }
    r
}

// ---------------------------------------------------------------- abstract policy tree

#[derive(Clone, Debug)]
enum P {
    Pk,
    After(u32),
    Older(u32),
    Unsat,
    Triv,
    And(Vec<P>),
    Or(Vec<P>),
    Thresh(usize, Vec<P>),
}

impl P {
    fn sats(&self) -> Sats {
        match self {
            P::Pk | P::Triv => one(0),
            P::Unsat => 0,
            P::After(n) => one(after_class(*n)),
            P::Older(n) => one(older_class(*n)),
            P::And(s) => s.iter().fold(one(0), |a, c| product(a, c.sats())),
            P::Or(s) => s.iter().fold(0, |a, c| a | c.sats()),
            P::Thresh(k, s) => thresh_sats(*k, &s.iter().map(P::sats).collect::<Vec<_>>()),
        }
    }
    fn n_leaves(&self) -> usize {
        match self {
            P::And(s) | P::Or(s) | P::Thresh(_, s) => s.iter().map(P::n_leaves).sum(),
            _ => 1,
        }
    }
    /// Literal leaf-index-set enumeration. Returns (sets as bitmask of leaf idx, leaf classes).
    fn leafsets(&self, classes: &mut Vec<u8>) -> Vec<u64> {
        fn prod(a: &[u64], b: &[u64]) -> Vec<u64> {
            let mut r: Vec<u64> = a.iter().flat_map(|x| b.iter().map(move |y| x | y)).collect();
            r.sort_unstable();
            r.dedup();
            r
        }
        let leaf = |classes: &mut Vec<u8>, c: u8| {
            classes.push(c);
            vec![1u64 << (classes.len() - 1)]
        };
        match self {
            P::Pk | P::Triv => leaf(classes, 0),
            P::After(n) => leaf(classes, after_class(*n)),
            P::Older(n) => leaf(classes, older_class(*n)),
            P::Unsat => {
                classes.push(0);
                vec![]
            }
            P::And(s) => s.iter().fold(vec![0], |a, c| prod(&a, &c.leafsets(classes))),
            P::Or(s) => {
                let mut r: Vec<u64> = s.iter().flat_map(|c| c.leafsets(classes)).collect();
                r.sort_unstable();
                r.dedup();
                r
            }
            P::Thresh(k, s) => {
                let subs: Vec<Vec<u64>> = s.iter().map(|c| c.leafsets(classes)).collect();
                let mut r = vec![];
                for sel in 0u32..(1 << subs.len()) {
                    if sel.count_ones() as usize != *k {
                        continue;
                    }
                    let mut acc = vec![0u64];
                    for (i, c) in subs.iter().enumerate() {
                        if sel >> i & 1 == 1 {
                            acc = prod(&acc, c);
                        }
                    }
                    r.extend(acc);
                }
                r.sort_unstable();
                r.dedup();
                r
            }
        }
    }
    fn leafset_conflict(&self) -> bool {
        let mut classes = vec![];
        let sets = self.leafsets(&mut classes);
        sets.iter().any(|s| {
            let m = (0..classes.len()).filter(|i| s >> i & 1 == 1).fold(0, |a, i| a | classes[i]);
            mask_conflict(m)
        })
    }
    fn has_unsat_subtree(&self) -> bool {
        if self.sats() == 0 {
            return true;
        }
        match self {
            P::And(s) | P::Or(s) | P::Thresh(_, s) => s.iter().any(P::has_unsat_subtree),
            _ => false,
        }
    }
    fn is_binary(&self) -> bool {
        match self {
            P::And(s) | P::Or(s) => s.len() == 2 && s.iter().all(P::is_binary),
            P::Thresh(_, s) => s.len() >= 2 && s.iter().all(P::is_binary),
            _ => true,
        }
    }
    fn to_policy(&self, keys: &[String], ki: &mut usize) -> Option<Policy<String>> {
        let rec = |v: &Vec<P>, ki: &mut usize| -> Option<Vec<Arc<Policy<String>>>> {
            v.iter().map(|c| c.to_policy(keys, ki).map(Arc::new)).collect()
        };
        Some(match self {
            P::Pk => {
                *ki += 1;
                Policy::Key(keys[(*ki - 1) % keys.len()].clone())
            }
            P::After(n) => Policy::After(AbsLockTime::from_consensus(*n).ok()?),
            P::Older(n) => Policy::Older(RelLockTime::from_consensus(*n).ok()?),
            P::Unsat => Policy::Unsatisfiable,
            P::Triv => Policy::Trivial,
            P::And(s) => Policy::And(rec(s, ki)?),
            P::Or(s) => Policy::Or(
                rec(s, ki)?.into_iter().map(|c| (NonZeroU32::new(1).unwrap(), c)).collect(),
            ),
            P::Thresh(k, s) => Policy::Thresh(Threshold::new(*k, rec(s, ki)?).ok()?),
        })
    }
}

// ---------------------------------------------------------------- miniscript oracle

fn ms_sats<Pk: MiniscriptKey, Ctx: ScriptContext>(ms: &Miniscript<Pk, Ctx>) -> Sats {
    use Terminal::*;
    match ms.as_inner() {
        True => one(0),
        False => 0,
        PkK(_) | PkH(_) | RawPkH(_) | Sha256(_) | Hash256(_) | Ripemd160(_) | Hash160(_)
        | Multi(_) | SortedMulti(_) | MultiA(_) | SortedMultiA(_) => one(0),
        After(t) => one(after_class(t.to_consensus_u32())),
        Older(t) => one(older_class(t.to_consensus_u32())),
        Alt(x) | Swap(x) | Check(x) | DupIf(x) | Verify(x) | NonZero(x) | ZeroNotEqual(x) => {
            ms_sats(x)
        }
        AndV(a, b) | AndB(a, b) => product(ms_sats(a), ms_sats(b)),
        AndOr(a, b, c) => product(ms_sats(a), ms_sats(b)) | ms_sats(c),
        OrB(a, b) | OrD(a, b) | OrC(a, b) | OrI(a, b) => ms_sats(a) | ms_sats(b),
        Thresh(t) => thresh_sats(t.k(), &t.iter().map(|c| ms_sats(c)).collect::<Vec<_>>()),
    }
}

fn ms_has_unsat_subtree<Pk: MiniscriptKey, Ctx: ScriptContext>(ms: &Miniscript<Pk, Ctx>) -> bool {
    ms.iter().any(|n| ms_sats(n) == 0)
}

// ---------------------------------------------------------------- stats

#[derive(Default)]
struct Stats {
    c: BTreeMap<&'static str, u64>,
    examples: BTreeMap<&'static str, Vec<String>>,
}
impl Stats {
    fn inc(&mut self, k: &'static str) { *self.c.entry(k).or_default() += 1; }
    fn ex(&mut self, k: &'static str, s: String) {
        self.inc(k);
        let v = self.examples.entry(k).or_default();
        if v.len() < 3 || s.len() < v.iter().map(String::len).max().unwrap() {
            v.push(s);
            v.sort_by_key(String::len);
            v.truncate(3);
        }
    }
}

// ---------------------------------------------------------------- policy check

struct Ctx {
    seg_keys: Vec<String>,
    tap_keys: Vec<String>,
}

fn check_policy(p: &P, cx: &Ctx, st: &mut Stats, compile: bool) {
    let mut ki = 0;
    let pol = match p.to_policy(&cx.seg_keys, &mut ki) {
        Some(x) => x,
        None => return st.inc("policy.skipped_invalid_leaf_or_thresh"),
    };
    st.inc("policy.compared");
    let sats = p.sats();
    let oracle = sats_conflict(sats);
    if p.n_leaves() <= 16 {
        st.inc("policy.leafset_oracle_crosschecked");
        if p.leafset_conflict() != oracle {
            st.ex("BUG.oracle_disagreement", format!("{:?}", p));
        }
    }
    let det = pol.check_timelocks().is_err();
    st.inc(if oracle { "policy.oracle_conflict" } else { "policy.oracle_no_conflict" });
    match (oracle, det) {
        (true, false) => st.ex("FN.policy_check_timelocks", pol.to_string()),
        (false, true) => {
            if p.has_unsat_subtree() {
                st.ex("FP.policy_check_timelocks.unsat_subtree", pol.to_string())
            } else {
                st.ex("FP.policy_check_timelocks.UNEXPLAINED", pol.to_string())
            }
        }
        _ => st.inc("policy.agree"),
    }
    // is_valid must agree (keys are distinct so DuplicatePubKeys never fires)
    if pol.is_valid().is_err() != det {
        st.ex("MISMATCH.is_valid_vs_check_timelocks", pol.to_string());
    }
    // String round-trip through Policy::from_str (only binary and/or are expressible).
    if p.is_binary() {
        let s = pol.to_string();
        match Policy::<String>::from_str(&s) {
            Ok(_) if det => st.ex("MISMATCH.from_str_accepts_detected", s),
            Ok(_) => st.inc("policy.from_str.ok"),
            Err(miniscript::Error::ConcretePolicy(PolicyError::HeightTimelockCombination)) => {
                if !det {
                    st.ex("MISMATCH.from_str_rejects_undetected", s)
                } else {
                    st.inc("policy.from_str.rejected_mixing")
                }
            }
            Err(e) => st.ex("policy.from_str.other_err", format!("{} => {}", s, e)),
        }
    }
    if compile && p.is_binary() {
        compile_one::<Segwitv0>(&pol, oracle, det, "seg", st);
        let mut ki = 0;
        if let Some(tpol) = p.to_policy(&cx.tap_keys, &mut ki) {
            compile_one::<Tap>(&tpol, oracle, det, "tap", st);
        }
    }
}

fn compile_one<C: ScriptContext>(
    pol: &Policy<String>,
    oracle: bool,
    det: bool,
    tag: &'static str,
    st: &mut Stats,
) {
    let k = |s: &'static str| -> &'static str {
        // static labels per context
        match (tag, s) {
            ("seg", "attempt") => "compile.seg.attempted",
            ("seg", "ok") => "compile.seg.ok",
            ("seg", "mix") => "compile.seg.rejected_HeightTimelockCombination",
            ("seg", "other") => "compile.seg.rejected_other",
            ("seg", "FN") => "FN.compile_seg_accepts_conflicting_policy",
            ("seg", "FP") => "FP.compile_seg_mixing_err_without_detector",
            ("seg", "msFN") => "FN.compiled_ms_seg_has_mixed_false_but_ms_conflict",
            ("seg", "msFP") => "FP.compiled_ms_seg_mixed_but_no_ms_conflict",
            ("seg", "insane") => "FN.compiled_ms_seg_fails_nomix_validate",
            ("tap", "attempt") => "compile.tap.attempted",
            ("tap", "ok") => "compile.tap.ok",
            ("tap", "mix") => "compile.tap.rejected_HeightTimelockCombination",
            ("tap", "other") => "compile.tap.rejected_other",
            ("tap", "FN") => "FN.compile_tap_accepts_conflicting_policy",
            ("tap", "FP") => "FP.compile_tap_mixing_err_without_detector",
            ("tap", "msFN") => "FN.compiled_ms_tap_has_mixed_false_but_ms_conflict",
            ("tap", "msFP") => "FP.compiled_ms_tap_mixed_but_no_ms_conflict",
            ("tap", "insane") => "FN.compiled_ms_tap_fails_nomix_validate",
            _ => unreachable!(),
        }
    };
    st.inc(k("attempt"));
    match pol.compile::<C>() {
        Ok(ms) => {
            st.inc(k("ok"));
            if oracle {
                st.ex(k("FN"), format!("{} => {}", pol, ms));
            }
            let mso = sats_conflict(ms_sats(&ms));
            let msd = ms.has_mixed_timelocks();
            if mso && !msd {
                st.ex(k("msFN"), format!("{} => {}", pol, ms));
            }
            if !mso && msd {
                st.ex(k("msFP"), format!("{} => {}", pol, ms));
            }
            let mut nomix: ValidationParams = C::CONSENSUS;
    nomix.allow_mixed_time_locks = false;
            if matches!(ms.validate(&nomix), Err(ValidationError::MixedTimeLocks)) {
                st.ex(k("insane"), format!("{} => {}", pol, ms));
            }
        }
        Err(CompilerError::PolicyError(PolicyError::HeightTimelockCombination)) => {
            st.inc(k("mix"));
            if !det {
                st.ex(k("FP"), pol.to_string());
            }
        }
        Err(_) => {
            st.inc(k("other"));
            if det {
                st.ex("MISMATCH.compile_other_err_before_timelock_check", pol.to_string());
            }
        }
    }
}

// ---------------------------------------------------------------- miniscript check

fn check_ms<C: ScriptContext>(
    s: &str,
    st: &mut Stats,
    labels: &MsLabels,
) {
    st.inc(labels.attempt);
    let ms = match Miniscript::<String, C>::from_str_insane(s) {
        Ok(m) => m,
        Err(_) => return st.inc(labels.parse_fail),
    };
    st.inc(labels.compared);
    let oracle = sats_conflict(ms_sats(&ms));
    let det = ms.has_mixed_timelocks();
    st.inc(if oracle { labels.oracle_conflict } else { labels.oracle_no_conflict });
    match (oracle, det) {
        (true, false) => st.ex(labels.fn_, s.to_owned()),
        (false, true) => {
            if ms_has_unsat_subtree(&ms) {
                st.ex(labels.fp_unsat, s.to_owned())
            } else {
                st.ex(labels.fp_unexpl, s.to_owned())
            }
        }
        _ => {}
    }
    // validate() with only mixing disallowed must agree with the detector
    let mut nomix: ValidationParams = C::CONSENSUS;
    nomix.allow_mixed_time_locks = false;
    if matches!(ms.validate(&nomix), Err(ValidationError::MixedTimeLocks)) != det {
        st.ex("MISMATCH.validate_nomix_vs_has_mixed", s.to_owned());
    }
    // SANE string parser must reject every conflicting miniscript
    if oracle && Miniscript::<String, C>::from_str(s).is_ok() {
        st.ex(labels.sane_accepts, s.to_owned());
    }
}

struct MsLabels {
    attempt: &'static str,
    parse_fail: &'static str,
    compared: &'static str,
    oracle_conflict: &'static str,
    oracle_no_conflict: &'static str,
    fn_: &'static str,
    fp_unsat: &'static str,
    fp_unexpl: &'static str,
    sane_accepts: &'static str,
}
const SEG: MsLabels = MsLabels {
    attempt: "ms.seg.attempted",
    parse_fail: "ms.seg.parse_or_type_fail",
    compared: "ms.seg.compared",
    oracle_conflict: "ms.seg.oracle_conflict",
    oracle_no_conflict: "ms.seg.oracle_no_conflict",
    fn_: "FN.ms_seg_has_mixed_timelocks",
    fp_unsat: "FP.ms_seg.unsat_subtree",
    fp_unexpl: "FP.ms_seg.UNEXPLAINED",
    sane_accepts: "FN.ms_seg_from_str_SANE_accepts_conflict",
};
const TAP: MsLabels = MsLabels {
    attempt: "ms.tap.attempted",
    parse_fail: "ms.tap.parse_or_type_fail",
    compared: "ms.tap.compared",
    oracle_conflict: "ms.tap.oracle_conflict",
    oracle_no_conflict: "ms.tap.oracle_no_conflict",
    fn_: "FN.ms_tap_has_mixed_timelocks",
    fp_unsat: "FP.ms_tap.unsat_subtree",
    fp_unexpl: "FP.ms_tap.UNEXPLAINED",
    sane_accepts: "FN.ms_tap_from_str_SANE_accepts_conflict",
};

/// Script round-trip: encode a Segwitv0 miniscript and decode it back (consensus + SANE).
fn check_script_roundtrip(s: &str, st: &mut Stats) {
    let ms = match Miniscript::<PublicKey, Segwitv0>::from_str_insane(s) {
        Ok(m) => m,
        Err(_) => return,
    };
    let oracle = sats_conflict(ms_sats(&ms));
    let script = ms.encode();
    st.inc("script.seg.roundtrip_attempted");
    match Miniscript::<PublicKey, Segwitv0>::decode_consensus(&script) {
        Ok(d) => {
            let dor = sats_conflict(ms_sats(&d));
            if dor != oracle {
                st.ex("OBS.script_decode_changes_oracle", format!("{} -> {}", ms, d));
            }
            if dor && !d.has_mixed_timelocks() {
                st.ex("FN.script_decoded_ms_has_mixed_false", format!("{} -> {}", ms, d));
            }
        }
        Err(_) => st.inc("script.seg.decode_consensus_err"),
    }
    if oracle && Miniscript::<PublicKey, Segwitv0>::decode(&script).is_ok() {
        st.ex("FN.script_decode_SANE_accepts_conflict", s.to_owned());
    }
}

// ---------------------------------------------------------------- generators

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn pick<T: Copy>(&mut self, v: &[T]) -> T { v[self.below(v.len())] }
}

const AFTER_B: &[u32] = &[1, 100, 499_999_999, 500_000_000, 1_700_000_000, 0x7fff_ffff];
const OLDER_B: &[u32] = &[
    1, 10, 0xffff, 0x40_0001, 0x40_ffff, 4_194_305, 0x40_0000, 0x1_0000, 0x41_0000, 0x7fff_ffff,
    0x3f_ffff, 0x80_0001,
];

fn rand_after(r: &mut Rng) -> u32 {
    match r.below(3) {
        0 => r.pick(AFTER_B),
        1 => 1 + r.below(499_999_999) as u32,
        _ => 500_000_000 + r.below(0x7fff_ffff - 500_000_000 + 1) as u32,
    }
}
fn rand_older(r: &mut Rng) -> u32 {
    match r.below(3) {
        0 => r.pick(OLDER_B),
        1 => (r.next() as u32 & 0x7fff_ffff).max(1), // arbitrary extra bits, never disabled
        _ => (r.next() as u32 & 0x0040_ffff).max(1),
    }
}

fn rand_policy(r: &mut Rng, depth: usize) -> P {
    if depth == 0 || r.below(10) < 3 {
        return match r.below(20) {
            0..=5 => P::Pk,
            6..=11 => P::After(rand_after(r)),
            12..=17 => P::Older(rand_older(r)),
            18 => P::Unsat,
            _ => P::Triv,
        };
    }
    let lim = if r.below(2) == 0 { 2 } else { 5 };
    let extra = if r.below(4) == 0 { 0 } else { 1 };
    let n = 1 + r.below(lim) + extra;
    let n = n.min(5);
    let subs: Vec<P> = (0..n).map(|_| rand_policy(r, depth - 1)).collect();
    match r.below(3) {
        0 => P::And(subs),
        1 => P::Or(subs),
        _ => P::Thresh(1 + r.below(n), subs),
    }
}

struct MsGen<'a> {
    keys: &'a [String],
    ki: usize,
    tap: bool,
}
impl MsGen<'_> {
    fn key(&mut self) -> String {
        self.ki += 1;
        self.keys[self.ki % self.keys.len()].clone()
    }
    fn lock(&mut self, r: &mut Rng) -> String {
        if r.below(2) == 0 {
            format!("after({})", rand_after(r))
        } else {
            format!("older({})", rand_older(r))
        }
    }
    fn leaf(&mut self, r: &mut Rng) -> String {
        match r.below(14) {
            0..=2 => format!("pk({})", self.key()),
            3 => format!("pkh({})", self.key()),
            4..=10 => self.lock(r),
            11 => "1".into(),
            12 => "0".into(),
            _ => {
                let (a, b) = (self.key(), self.key());
                if self.tap { format!("multi_a(1,{},{})", a, b) } else { format!("multi(1,{},{})", a, b) }
            }
        }
    }
    fn b(&mut self, r: &mut Rng, d: usize) -> String {
        if d == 0 || r.below(10) < 2 {
            return self.leaf(r);
        }
        let d = d - 1;
        match r.below(19) {
            16..=18 => format!("and_v(v:{},{})", self.lock(r), self.b(r, d)),
            0 | 1 => format!("and_v({},{})", self.v(r, d), self.b(r, d)),
            2 => format!("and_b({},{})", self.b(r, d), self.w(r, d)),
            3 => format!("or_b({},{})", self.b(r, d), self.w(r, d)),
            4 => format!("or_d({},{})", self.b(r, d), self.b(r, d)),
            5 | 6 => format!("or_i({},{})", self.b(r, d), self.b(r, d)),
            7 | 8 => format!("andor({},{},{})", self.b(r, d), self.b(r, d), self.b(r, d)),
            9 | 10 => {
                let n = 2 + r.below(3);
                let k = 1 + r.below(n);
                let mut s = format!("thresh({},{}", k, self.b(r, d));
                for _ in 1..n {
                    s.push(',');
                    s.push_str(&self.w(r, d));
                }
                s.push(')');
                s
            }
            11 => format!("n:{}", self.b(r, d)),
            12 => format!("j:{}", self.b(r, d)),
            13 => format!("d:{}", self.v(r, d)),
            14 => format!("l:{}", self.b(r, d)),
            _ => format!("t:{}", self.v(r, d)),
        }
    }
    fn v(&mut self, r: &mut Rng, d: usize) -> String {
        if d == 0 || r.below(10) < 4 {
            return format!("v:{}", self.leaf(r));
        }
        let d = d - 1;
        match r.below(5) {
            0 => format!("v:{}", self.b(r, d)),
            1 => format!("and_v({},{})", self.v(r, d), self.v(r, d)),
            2 => format!("or_c({},{})", self.b(r, d), self.v(r, d)),
            3 => format!("or_i({},{})", self.v(r, d), self.v(r, d)),
            _ => format!("andor({},{},{})", self.b(r, d), self.v(r, d), self.v(r, d)),
        }
    }
    fn w(&mut self, r: &mut Rng, d: usize) -> String {
        if r.below(2) == 0 { format!("s:{}", self.b(r, d)) } else { format!("a:{}", self.b(r, d)) }
    }
}

// ---------------------------------------------------------------- exhaustive enumeration

fn combine(children: &[Vec<P>], arity_max: usize, unordered_top: bool) -> Vec<P> {
    // children[i] = pool of subtrees; produce And/Or/Thresh(k) over ordered tuples.
    let pool: Vec<P> = children.concat();
    let mut out = vec![];
    for a in 1..=arity_max {
        let mut idx = vec![0usize; a];
        loop {
            let ok = !unordered_top || idx.windows(2).all(|w| w[0] <= w[1]);
            if ok {
                let subs: Vec<P> = idx.iter().map(|&i| pool[i].clone()).collect();
                out.push(P::And(subs.clone()));
                out.push(P::Or(subs.clone()));
                for k in 1..=a {
                    out.push(P::Thresh(k, subs.clone()));
                }
            }
            // increment
            let mut j = a;
            loop {
                if j == 0 {
                    break;
                }
                j -= 1;
                idx[j] += 1;
                if idx[j] < pool.len() {
                    break;
                }
                idx[j] = 0;
                if j == 0 {
                    j = usize::MAX;
                    break;
                }
            }
            if j == usize::MAX {
                break;
            }
        }
    }
    out
}

fn leaves_full() -> Vec<P> {
    let mut v = vec![P::Pk, P::Unsat, P::Triv];
    v.extend(AFTER_B.iter().map(|&n| P::After(n)));
    v.extend(OLDER_B.iter().map(|&n| P::Older(n)));
    // also invalid ones: expected to be skipped (rejected at construction)
    v.extend([P::After(0), P::After(0x8000_0000), P::Older(0), P::Older(0x8000_0001)]);
    v
}

// ---------------------------------------------------------------- string-parser edge cases

fn edge_syntax(st: &mut Stats, out: &mut Vec<String>) {
    let k = "02".to_string() + &"11".repeat(32);
    let cases = [
        "after(0)", "after(1)", "after(499999999)", "after(500000000)", "after(2147483647)",
        "after(2147483648)", "after(4294967295)", "after(0500000000)", "after(+500000000)",
        "after( 500000000)", "after(5e8)", "after(0x1dcd6500)", "after(-1)",
        "older(0)", "older(1)", "older(65535)", "older(65536)", "older(4194304)",
        "older(4194305)", "older(4259839)", "older(2147483647)", "older(2147483648)",
        "older(0x400001)", "older(04194305)", "older(+4194305)",
    ];
    for c in cases {
        let p = Policy::<String>::from_str(c);
        let m = Miniscript::<String, Segwitv0>::from_str_insane(c);
        let pv = match &p {
            Ok(Policy::After(t)) => format!("after consensus={} class={}", t.to_consensus_u32(),
                if after_class(t.to_consensus_u32()) == CH { "height" } else { "time" }),
            Ok(Policy::Older(t)) => format!("older consensus={:#x} class={}", t.to_consensus_u32(),
                if older_class(t.to_consensus_u32()) == SH { "height" } else { "time" }),
            Ok(x) => format!("{}", x),
            Err(e) => format!("ERR {}", e),
        };
        st.inc("edge_syntax.cases");
        out.push(format!("  {:<22} policy: {:<45} ms_insane: {}", c, pv,
            if m.is_ok() { "ok" } else { "ERR" }));
    }
    // mixing via the string parser, plus single-child / degenerate structures
    let mix = [
        format!("and(after(100),after(500000000))"),
        format!("and(older(10),older(4194305))"),
        format!("thresh(2,after(100),after(500000000),pk({k}))"),
        format!("thresh(1,after(100),after(500000000))"),
        format!("or(after(100),after(500000000))"),
        format!("and(after(100),older(4194305))"),
        format!("and(after(499999999),after(500000000))"),
        format!("and(older(65535),older(4194304))"),
        format!("and(older(65536),older(4194305))"),
    ];
    for c in mix {
        let r = Policy::<String>::from_str(&c);
        out.push(format!("  {:<60} => {}", c.replace(&k, "K"),
            match r { Ok(_) => "ACCEPTED".to_string(), Err(e) => format!("rejected: {}", e) }));
    }
}

fn degenerate(out: &mut Vec<String>) {
    let a = |n| Arc::new(Policy::<String>::After(AbsLockTime::from_consensus(n).unwrap()));
    let w = NonZeroU32::new(1).unwrap();
    let mixed = Arc::new(Policy::And(vec![a(100), a(500_000_000)]));
    let cases: Vec<(&str, Policy<String>)> = vec![
        ("And([and(h,t)]) 1-child", Policy::And(vec![mixed.clone()])),
        ("Or([and(h,t)]) 1-child", Policy::Or(vec![(w, mixed.clone())])),
        ("And([h]) 1-child", Policy::And(vec![a(100)])),
        ("And([h,t,h]) 3-child", Policy::And(vec![a(100), a(500_000_000), a(100)])),
        ("Or([h,t,h]) 3-child", Policy::Or(vec![(w, a(100)), (w, a(500_000_000)), (w, a(1))])),
        ("And([]) 0-child", Policy::And(vec![])),
        ("Or([]) 0-child", Policy::Or(vec![])),
        ("Thresh(1,[h,t])", Policy::Thresh(Threshold::new(1, vec![a(100), a(500_000_000)]).unwrap())),
        ("Thresh(2,[h,t])", Policy::Thresh(Threshold::new(2, vec![a(100), a(500_000_000)]).unwrap())),
        ("Thresh(2,[h,h,t])", Policy::Thresh(Threshold::new(2, vec![a(1), a(100), a(500_000_000)]).unwrap())),
        ("Thresh(3,[h,h,t])", Policy::Thresh(Threshold::new(3, vec![a(1), a(100), a(500_000_000)]).unwrap())),
        ("Thresh(1,[and(h,t)]) n=1", Policy::Thresh(Threshold::new(1, vec![mixed.clone()]).unwrap())),
    ];
    for (name, p) in cases {
        out.push(format!("  {:<28} check_timelocks={}", name,
            match p.check_timelocks() { Ok(()) => "Ok".into(), Err(e) => format!("Err({})", e) }));
    }
    out.push(format!("  Threshold::<_,0>::new(0,[h]) => {:?}", Threshold::<u8, 0>::new(0, vec![1]).is_ok()));
    out.push(format!("  Threshold::<_,0>::new(2,[h]) => {:?}", Threshold::<u8, 0>::new(2, vec![1]).is_ok()));
}

// ---------------------------------------------------------------- main

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let fuzz_n: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(1_000_000);
    let ms_n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1_000_000);
    let seed: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0x5eed_1234);

    let secp = Secp256k1::new();
    let mut seg_keys = vec![];
    let mut tap_keys = vec![];
    for i in 1..=96u8 {
        let mut b = [0u8; 32];
        b[31] = i;
        b[0] = 1;
        let sk = SecretKey::from_slice(&b).unwrap();
        let pk = PublicKey::new(sk.public_key(&secp));
        seg_keys.push(pk.to_string());
        tap_keys.push(sk.x_only_public_key(&secp).0.to_string());
    }
    let cx = Ctx { seg_keys, tap_keys };
    let mut st = Stats::default();
    let t0 = std::time::Instant::now();

    // E1: depth<=2, arity<=3, full boundary alphabet (incl. 1-child and/or/thresh).
    let l = leaves_full();
    let e1: Vec<P> = l.iter().cloned().chain(combine(&[l.clone()], 3, false)).collect();
    for p in &e1 {
        st.inc("E1.trees");
        check_policy(p, &cx, &mut st, true);
    }
    eprintln!("E1 done {:?} ({} trees)", t0.elapsed(), e1.len());

    // E2: depth<=3, arity<=2, ordered, alphabet {pk,after(100),after(5e8),older(10),older(0x400001),UNSAT}.
    let l2 = vec![P::Pk, P::After(100), P::After(500_000_000), P::Older(10), P::Older(0x40_0001), P::Unsat];
    let t2: Vec<P> = l2.iter().cloned().chain(combine(&[l2.clone()], 2, false)).collect();
    let e2 = combine(&[t2.clone()], 2, false);
    for (i, p) in t2.iter().chain(e2.iter()).enumerate() {
        st.inc("E2.trees");
        check_policy(p, &cx, &mut st, i % 7 == 0);
    }
    eprintln!("E2 done {:?} ({} trees)", t0.elapsed(), t2.len() + e2.len());

    // E3: depth<=3, arity<=3, alphabet {after(100), after(5e8), older(10), older(0x400001)},
    // top level children as multisets (fold is symmetric; E1/E2 cover order).
    let l3 = vec![P::After(100), P::After(500_000_000), P::Older(10), P::Older(0x40_0001)];
    let t3: Vec<P> = l3.iter().cloned().chain(combine(&[l3.clone()], 2, false)).collect();
    let e3 = combine(&[t3.clone()], 3, true);
    for p in &e3 {
        st.inc("E3.trees");
        check_policy(p, &cx, &mut st, false);
    }
    eprintln!("E3 done {:?} ({} trees)", t0.elapsed(), e3.len());

    // F: seeded random policy fuzz (depth<=5, arity<=5, random lock values incl. extra bits).
    let mut r = Rng(seed);
    for i in 0..fuzz_n {
        let p = rand_policy(&mut r, 5);
        st.inc("F.trees");
        check_policy(&p, &cx, &mut st, i % 20 == 0);
    }
    eprintln!("F done {:?}", t0.elapsed());

    // M: random miniscript strings, Segwitv0 and Tap, parsed with from_str_insane.
    for i in 0..ms_n {
        let tap = i % 2 == 1;
        let keys = if tap { &cx.tap_keys } else { &cx.seg_keys };
        let mut g = MsGen { keys, ki: 0, tap };
        let s = g.b(&mut r, 4);
        if tap {
            check_ms::<Tap>(&s, &mut st, &TAP);
        } else {
            check_ms::<Segwitv0>(&s, &mut st, &SEG);
            check_script_roundtrip(&s, &mut st);
        }
    }
    eprintln!("M done {:?}", t0.elapsed());

    let mut edge = vec![];
    edge_syntax(&mut st, &mut edge);
    let mut deg = vec![];
    degenerate(&mut deg);

    println!("=== rust-miniscript timelock-mixing differential (rev adf262b3) ===");
    println!("args: fuzz_n={} ms_n={} seed={:#x}  elapsed={:?}", fuzz_n, ms_n, seed, t0.elapsed());
    println!("--- counters ---");
    for (k, v) in &st.c {
        println!("{:<64} {}", k, v);
    }
    let fns: u64 = st.c.iter().filter(|(k, _)| k.starts_with("FN.")).map(|(_, v)| v).sum();
    let fps_unexpl: u64 =
        st.c.iter().filter(|(k, _)| k.contains("UNEXPLAINED")).map(|(_, v)| v).sum();
    let fps: u64 = st.c.iter().filter(|(k, _)| k.starts_with("FP.")).map(|(_, v)| v).sum();
    let mism: u64 =
        st.c.iter().filter(|(k, _)| k.starts_with("MISMATCH.") || k.starts_with("BUG.")).map(|(_, v)| v).sum();
    println!("--- summary ---");
    println!("FALSE NEGATIVES (would disprove claim): {}", fns);
    println!("FALSE POSITIVES total: {}  (unexplained by unsat subtree: {})", fps, fps_unexpl);
    println!("API/oracle mismatches: {}", mism);
    println!("--- examples (shortest up to 3 per bucket) ---");
    let short = |s: &str| {
        let mut s = s.to_string();
        for (i, k) in cx.seg_keys.iter().chain(cx.tap_keys.iter()).enumerate() {
            s = s.replace(k.as_str(), &format!("K{}", i % 96));
        }
        s
    };
    for (k, v) in &st.examples {
        println!("[{}]", k);
        for e in v {
            println!("    {}", short(e));
        }
    }
    println!("--- string parser edge syntax ---");
    for e in edge {
        println!("{}", e);
    }
    println!("--- degenerate concrete structures (API-constructed) ---");
    for e in deg {
        println!("{}", e);
    }
    if fns > 0 || fps_unexpl > 0 || mism > 0 {
        std::process::exit(1);
    }
}
