"""Z3 characterization of Base64Lookup on its raw R1CS (any field element `in`).

usage: python lookup_z3.py <b64lookup.r1cs> <b64lookup.sym>
"""
import sys
import z3
import r1cs
from encode import Enc

P = r1cs.P
ALPHA = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
TABLE = {ord(ch): v for v, ch in enumerate(ALPHA)}
TABLE[ord("=")] = 0  # upstream-documented: '=' decodes like 'A'


def main(rpath, spath):
    hdr, cons = r1cs.load_r1cs(rpath)
    names = r1cs.load_sym(spath)
    W = {n.replace("main.", ""): w for w, ns in names.items() for n in ns}
    print("hdr", hdr)
    enc = Enc(hdr, cons)
    enc.saturate()
    X = enc.vars("x")
    F, kinds, dropped = enc.formula(X)
    print("encoding:", kinds, "dropped:", dropped, "projected (inv) wires:",
          sorted(names[w][0] for w in enc.local))
    assert not dropped
    IN, OUT = X[W["in"]], X[W["out"]]
    res = {}

    def q(name, extra, want):
        s = z3.Solver()
        s.add(F)
        s.add(extra)
        r = s.check()
        ok = (r == want)
        res[name] = ok
        print(f"[{'OK' if ok else 'FAIL'}] {name}: {r} (expected {want})")
        return s

    # Q1: accepted set is exactly the 65 chars, and out == TABLE[in]
    q("Q1 accept => in in 65-char set and out == table(in)", z3.Not(z3.Or([z3.And(IN == c, OUT == v) for c, v in TABLE.items()])), z3.unsat)
    # Q2: every one of the 65 chars is accepted (completeness), one query each
    allsat = all(q_s(F, IN == c) for c in TABLE)
    res["Q2 each of 65 chars satisfiable"] = allsat
    print(f"[{'OK' if allsat else 'FAIL'}] Q2 each of 65 chars satisfiable")
    # Q3: explicit out-of-range probes (values >=256, 128..255, huge/negative field elems)
    for v in [0, 44, 46, 60, 62, 64, 91, 96, 123, 255, 256, 256 + 65, 256 + 97, 303, 304, 2**64, P - 1, P - 133, P - 65, P - 256 + 65, (P + 1) // 2]:
        q(f"Q3 in={v if v < 2**70 else 'p-' + str(P - v)} rejected", IN == v, z3.unsat)

    # Q4: the comparator layer alone (drop the one-hot constraint) accepts exactly
    #     in in [p-133, p-1] U [0, 303]  and there computes *signed-integer* comparisons.
    onehot = [k for k, (a, b, c) in enumerate(cons) if not a and W["range_AZ"] in c]
    assert len(onehot) == 1
    F2, _, _ = enc.formula(X, [k for k in range(len(cons)) if k != onehot[0]])
    s_in = z3.If(IN > P // 2, IN - P, IN)  # signed representative
    win = z3.And(s_in >= -133, s_in <= 303)

    def q2(name, extra, want):
        s = z3.Solver()
        s.add(F2)
        s.add(extra)
        r = s.check()
        res[name] = (r == want)
        print(f"[{'OK' if r == want else 'FAIL'}] {name}: {r} (expected {want})")

    q2("Q4a comparators satisfiable => in in [-133,303] (signed)", z3.Not(win), z3.unsat)
    for v, want in [(-133, z3.sat), (-134, z3.unsat), (303, z3.sat), (304, z3.unsat)]:
        q2(f"Q4b comparator layer at in={v}", IN == v % P, want)
    cmp = {"le_Z": s_in < 91, "ge_A": s_in > 64, "le_z": s_in < 123, "ge_a": s_in > 96, "le_9": s_in < 58, "ge_0": s_in > 47}
    for nm, pred in cmp.items():
        q2(f"Q4c {nm}.out == signed comparison", X[W[nm + '.out']] != z3.If(pred, 1, 0), z3.unsat)
    print("SUMMARY lookup:", "ALL OK" if all(res.values()) else "FAILURES", f"({sum(res.values())}/{len(res)})")
    return all(res.values())


def q_s(F, extra):
    s = z3.Solver()
    s.add(F)
    s.add(extra)
    return s.check() == z3.sat


if __name__ == "__main__":
    sys.exit(0 if main(*sys.argv[1:3]) else 1)
