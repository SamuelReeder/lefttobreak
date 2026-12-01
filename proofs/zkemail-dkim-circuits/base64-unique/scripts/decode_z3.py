"""Z3 on the raw R1CS of Base64Decode(32) (EmailVerifier instantiation, 44 chars -> 32 bytes).

D1  determinism: two witnesses w, w' with equal in[44] satisfying the R1CS agree on
    EVERY wire except the projected IsZero.inv wires (those are handled concretely in
    replay.py: they are free exactly when the IsZero argument is 0).
D2  functional spec: R1CS(w) => out[k] == Spec(in) for all k (linear form, see
    spec_ok), where Spec is the standard base64 repack of v_j = table(in_j), table('=') = 0, and in_j ranges over
    the 65 accepted chars. Spec ignores v_43 and the low 2 bits of v_42.
D3  non-injectivity witnesses (sat): two accepted inputs differing at a position yet
    giving the same out (models are replayed concretely in replay.py).

usage: python decode_z3.py <b64decode32.r1cs> <b64decode32.sym>
"""
import os
import sys
import time
import z3
import r1cs
from encode import Enc
from lookup_z3 import TABLE

P = r1cs.P


def table(c):
    e = z3.IntVal(-1)
    for ch, v in TABLE.items():
        e = z3.If(c == ch, v, e)
    return e


def spec_ok(q, v, OUT):
    """Linear (div/mod-free) form of 'out bytes of quantum q == base64 repack of v'.
    q<10 : n == 2^16 o0 + 2^8 o1 + o2, o_i in [0,255]   (unique base-256 digits of n)
    q=10 : 0 <= n - 2^16 o30 - 2^8 o31 <= 255, o_i in [0,255]  (dropped 3rd byte)"""
    n = v[4 * q] * 2**18 + v[4 * q + 1] * 2**12 + v[4 * q + 2] * 2**6 + v[4 * q + 3]
    os = OUT[3 * q:min(3 * q + 3, 32)]
    rng = [z3.And(o >= 0, o <= 255) for o in os]
    if q < 10:
        return z3.And(rng + [n == os[0] * 2**16 + os[1] * 2**8 + os[2]])
    r = n - os[0] * 2**16 - os[1] * 2**8
    return z3.And(rng + [r >= 0, r <= 255])


def main(rpath, spath):
    t0 = time.time()
    hdr, cons = r1cs.load_r1cs(rpath)
    names = r1cs.load_sym(spath)
    WN = {n: w for w, ns in names.items() for n in ns}
    print("hdr", hdr)
    enc = Enc(hdr, cons)
    enc.saturate(depth=int(os.environ.get("CONE_DEPTH", "2")))
    X = enc.vars("x")
    F, kinds, dropped = enc.formula(X)
    print("encoding:", kinds, "dropped:", len(dropped), "projected inv wires:", len(enc.local))
    assert not dropped
    res = {}

    def run(name, fs, want):
        s = z3.Solver()
        s.add(fs)
        t = time.time()
        r = s.check()
        res[name] = r == want
        print(f"[{'OK' if r == want else 'FAIL'}] {name}: {r} (expected {want}) [{time.time() - t:.1f}s]")
        return s

    # Structural decomposition of the raw R1CS: connected components of the
    # constraint/wire incidence graph, ignoring the constant wire 0. Constraints in
    # different components share no variable, so the solution set is the product of
    # the components' solution sets; D1/D2/D4 for the whole circuit are the conjunction
    # of the per-component statements.
    parent = list(range(hdr["nwires"]))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for a, b, c in cons:
        ws = sorted((set(a) | set(b) | set(c)) - {0})
        for w in ws[1:]:
            parent[find(w)] = find(ws[0])
    comps = {}
    for k, (a, b, c) in enumerate(cons):
        ws = (set(a) | set(b) | set(c)) - {0}
        if ws:
            comps.setdefault(find(min(ws)), []).append(k)
        else:
            assert not ((a and b and (a.get(0, 0) * b.get(0, 0) - c.get(0, 0)) % P) or (not (a and b) and c.get(0, 0) % P))
    order = []
    for root, ks in comps.items():
        ins = sorted(w for w in enc.ins if find(w) == root)
        outs = sorted(w for w in enc.outs if find(w) == root)
        order.append((ins, outs, ks))
    order.sort()
    assert all(find(w) in comps for w in enc.ins + enc.outs), "every io wire is constrained"
    print("components:", len(order), "sizes:", [len(k) for _, _, k in order])
    assert len(order) == 11
    for q, (ins, outs, ks) in enumerate(order):
        assert ins == enc.ins[4 * q:4 * q + 4], q
        assert outs == enc.outs[3 * q:min(3 * q + 3, 32)], q
    print("STRUCT OK: 11 disjoint components; component q has inputs in[4q..4q+3] and outputs out[3q..3q+2] (q=10: out[30],out[31])")

    INS = [X[i] for i in enc.ins]
    OUT = [X[i] for i in enc.outs]
    v = [table(c) for c in INS]
    Y = [X[i] if (i == 0 or i in enc.ins) else z3.Int(f"y_{i}") for i in range(hdr["nwires"])]
    only = os.environ.get("ONLY_Q")
    for q, (ins, outs, ks) in enumerate(order):
        if only is not None and q != int(only):
            continue
        Fq, _, dq = enc.formula(X, ks)
        assert not dq
        Gq, _, _ = enc.formula(Y, ks)
        wires = set()
        for k in ks:
            a, b, c = cons[k]
            wires |= (set(a) | set(b) | set(c)) - {0}
        det = sorted(w for w in wires if w not in enc.local and w not in enc.ins)
        J = range(4 * q, 4 * q + 4)
        run(f"D1[q={q}] determinism on {len(det)} non-inv wires", Fq + Gq + [z3.Or([X[w] != Y[w] for w in det])], z3.unsat)
        # D2a: each char is one of the 65 accepted values and its 6-bit word
        #      (bitsIn[q][r].in == Base64Lookup.out; translate.out is aliased to it) == table(char)
        T = [X[WN[f"main.bitsIn[{q}][{r}].in"]] for r in range(4)]
        for r, j in enumerate(J):
            run(f"D2a[q={q},j={j}] in_j accepted and word == table(in_j)", Fq + [z3.Or(v[j] < 0, T[r] != v[j])], z3.unsat)
        # D2b: the out bytes are the base64 repack of the four 6-bit words
        Tfull = [None] * 44
        for r, j in enumerate(J):
            Tfull[j] = T[r]
        run(f"D2b[q={q}] out == repack(words), words in [0,63]",
            Fq + [z3.Or([z3.Or(t < 0, t > 63) for t in T] + [z3.Not(spec_ok(q, Tfull, OUT))])], z3.unsat)

    # D4 (pure arithmetic, no R1CS): the repack spec is injective except in v43 and the
    #     low 2 bits of v42. With D2 this gives: equal out => equal table values at
    #     j<42 and equal v42>>2; and conversely the 65 x 4 freedom is realised (replay.py).
    O = [z3.Int(f"o_{i}") for i in range(32)]
    A = [z3.Int(f"a_{j}") for j in range(44)]
    B = [z3.Int(f"b_{j}") for j in range(44)]
    rngs = [z3.And(x >= 0, x <= 63) for x in A + B]
    for q in range(11):
        J = range(4 * q, 4 * q + 4)
        hyp = rngs + [spec_ok(q, A, O), spec_ok(q, B, O)]
        if q < 10:
            run(f"D4[q={q}] spec(a)=spec(b) => a=b", hyp + [z3.Or([A[j] != B[j] for j in J])], z3.unsat)
        else:
            run("D4[q=10] spec(a)=spec(b) => a40=b40, a41=b41, a42>>2=b42>>2",
                hyp + [z3.Or(A[40] != B[40], A[41] != B[41], A[42] - A[42] % 4 != B[42] - B[42] % 4)], z3.unsat)
            run("D4'[q=10] a43 unconstrained by spec", hyp + [A[40] == B[40], A[41] == B[41], A[42] == B[42], A[43] != B[43]], z3.sat)
            run("D4''[q=10] a42 low bits unconstrained by spec", hyp + [A[40] == B[40], A[41] == B[41], A[42] != B[42]], z3.sat)
    print(f"SUMMARY decode: {'ALL OK' if all(res.values()) else 'FAILURES'} ({sum(res.values())}/{len(res)}) total {time.time() - t0:.1f}s")
    return all(res.values())


if __name__ == "__main__":
    sys.exit(0 if main(sys.argv[1], sys.argv[2]) else 1)
