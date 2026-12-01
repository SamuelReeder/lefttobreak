"""Concrete replay against the RAW R1CS of Base64Decode(32).

For each input string: generate the witness with circom's wasm witness generator, then
independently check A.w * B.w == C.w (mod p) for every one of the 4301 constraints with
r1cs.check(), and read out[0..31] from the witness.

usage: python replay.py <build_dir>   (build_dir holds b64decode32.r1cs/.sym/_js/)
"""
import base64
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import r1cs

P = r1cs.P


def witness(build, s):
    assert len(s) == 44
    with tempfile.TemporaryDirectory() as d:
        inp, out = os.path.join(d, "in.json"), os.path.join(d, "w.wtns")
        json.dump({"in": [str(ord(ch)) for ch in s]}, open(inp, "w"))
        js = os.path.join(build, "b64decode32_js")
        subprocess.run(["node", os.path.join(js, "generate_witness.js"), os.path.join(js, "b64decode32.wasm"), inp, out],
                       check=True, capture_output=True)
        return r1cs.load_wtns(out)


def main(build):
    hdr, cons = r1cs.load_r1cs(os.path.join(build, "b64decode32.r1cs"))
    names = r1cs.load_sym(os.path.join(build, "b64decode32.sym"))
    W = {n: w for w, ns in names.items() for n in ns}
    ok = True

    def replay(s, w=None):
        w = w if w is not None else witness(build, s)
        bad = r1cs.check(cons, w)
        assert w[1 + 32:1 + 32 + 44] == [ord(ch) for ch in s], "input wires mismatch"
        return bytes(w[1:33]), bad

    def report(label, s, expect, w=None):
        nonlocal ok
        out, bad = replay(s, w)
        good = not bad and out == expect
        ok &= good
        print(f"[{'OK' if good else 'FAIL'}] {label}: {s!r} -> out={out.hex()} violated={len(bad)}/{len(cons)}")
        return out

    H = hashlib.sha256(b"").digest()
    canon = base64.b64encode(H).decode()
    print("sha256('') =", H.hex(), " canonical bh =", canon)
    assert canon == "47DEQpj8HBSa+/TImW+5JCeuQeRkm5NMpJWZG3hSuFU="

    print("\n== C1: free 4th char of last quantum (65 accepted values, all same out) ==")
    accepted = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/="
    n43 = 0
    for ch in accepted:
        s = canon[:43] + ch
        out, bad = replay(s)
        n43 += (not bad and out == H)
    print(f"[{'OK' if n43 == 65 else 'FAIL'}] char43 in all 65 accepted chars -> out == sha256(''): {n43}/65 replayed")
    ok &= n43 == 65

    print("\n== C2: 2 unused low bits of 3rd char of last quantum ('U'=20=0b010100 -> U,V,W,X) ==")
    for ch in "UVWX":
        report("char42 variant", canon[:42] + ch + "=", H)

    print("\n== C3: '=' accepted anywhere as value 0 (documented upstream quirk) ==")
    Z = bytes(32)
    report("all 'A' + '='   (canonical)", "A" * 43 + "=", Z)
    report("44 x '='", "=" * 44, Z)
    report("44 x 'A'", "A" * 44, Z)
    report("'=' mid-string", "AAAA=AAA" + "A" * 35 + "=", Z)
    report("char42 'D' (value 3)", "A" * 42 + "D/", Z)

    print("\n== C4: standard decoders disagree on the non-canonical forms ==")
    for s in [canon[:43] + "A", canon[:42] + "X="]:
        try:
            std = base64.b64decode(s, validate=True)
            print(f"   python b64decode(validate=True)({s!r}) -> {len(std)} bytes {std.hex()}  (==H: {std == H})")
        except Exception as e:  # noqa: BLE001
            print(f"   python b64decode(validate=True)({s!r}) -> error {e}")
    try:
        base64.b64decode("=" * 44, validate=True)
        print("   python accepts 44x'='")
    except Exception as e:  # noqa: BLE001
        print(f"   python b64decode(validate=True)(44x'=') -> error {e}")

    print("\n== C5: non-unique witness for a FIXED input (IsZero.inv free when its argument is 0) ==")
    w = witness(build, canon)
    for j, which in [(43, "equal_eqsign"), (12, "equal_plus"), (13, "equal_slash")]:
        q, r = divmod(j, 4)
        wire = W[f"main.translate[{q}][{r}].{which}.inv"]
        assert canon[j] == {"equal_eqsign": "=", "equal_plus": "+", "equal_slash": "/"}[which]
        for val in (0, 1, 12345, P - 1):
            w2 = list(w)
            w2[wire] = val
            out, bad = replay(canon, w2)
            good = not bad and out == H
            ok &= good
            print(f"[{'OK' if good else 'FAIL'}] in[{j}]={canon[j]!r}: set {which}.inv(wire {wire}) {w[wire]} -> {val}: violated={len(bad)}")
    # control: for a char that is NOT the compared constant, changing inv breaks the R1CS
    wire = W["main.translate[0][0].equal_plus.inv"]
    w2 = list(w)
    w2[wire] = (w[wire] + 1) % P
    _, bad = replay(canon, w2)
    print(f"[{'OK' if bad else 'FAIL'}] control in[0]='4': perturb equal_plus.inv -> violated={len(bad)} (must be >0)")
    ok &= bool(bad)

    print("\nSUMMARY replay:", "ALL OK" if ok else "FAILURES")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main(sys.argv[1]) else 1)
