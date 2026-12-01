"""Sound Z3 (Int, mod p) encoding of a raw R1CS over GF(p), p prime.

Every raw constraint  <A,w> * <B,w> = <C,w>  (mod p)  is encoded by one of:
  (lin)   A or B empty                     ->  C == 0 (mod p)
  (zero)  C empty                          ->  A == 0 (mod p)  OR  B == 0 (mod p)      [GF(p) is a field]
  (bool)  one factor is c*x, x in {0,1}    ->  x=0 -> C==0 ; x=1 -> c*A == C (mod p)   [exact]
  (inv)   one factor is c*y, y a wire used in no other constraint and not an
          input/output, y not in the other factor or C
                                            ->  exists y. c*y*A == C  <=>  A != 0 OR C == 0 (mod p)
          (exact projection: y is eliminated; y is then determined iff A != 0)
Constraints not matching any rule are reported as `dropped`. Dropping constraints only
weakens the hypothesis, so every UNSAT (=theorem) obtained is still valid for the real
R1CS; every SAT model is replayed concretely against the raw R1CS (r1cs.check) before
being claimed.

Boolean facts for rule (bool) come either from the syntactic Num2Bits pattern
(x-1)*x = 0, or are *proved by Z3* from the already-encoded constraints (an UNSAT
query  enc /\\ x*(x-1) != 0 ), iterated to a fixpoint. A proved lemma x in {0,1} is
then added as an explicit domain constraint (sound: it is implied).
"""
import itertools
import z3
from r1cs import P

HALF = P // 2


def sg(c):
    return c if c <= HALF else c - P


class Enc:
    def __init__(self, hdr, cons, pinned=()):
        self.hdr, self.cons = hdr, cons
        nin = hdr["npubin"] + hdr["nprivin"]
        self.outs = list(range(1, 1 + hdr["nout"]))
        self.ins = list(range(1 + hdr["nout"], 1 + hdr["nout"] + nin))
        self.io = set(self.outs) | set(self.ins) | set(pinned)
        occ = {}
        for k, (a, b, c) in enumerate(cons):
            for w in set(a) | set(b) | set(c):
                if w:
                    occ.setdefault(w, set()).add(k)
        self.occ = occ
        self.bools = set()
        self.local = {}  # wire -> constraint index for projected (inv) wires
        for k, (a, b, c) in enumerate(cons):
            for f, g in ((a, b), (b, a)):
                if len(f) == 1 and 0 not in f:
                    (y,) = f
                    if y not in self.io and occ[y] == {k} and y not in g and y not in c:
                        self.local.setdefault(y, k)
            if not c and len(a) <= 2 and len(b) <= 2:
                wa = set(a) - {0}
                wb = set(b) - {0}
                if wa == wb and len(wa) == 1:
                    (x,) = wa
                    roots = {(-a.get(0, 0) * pow(a[x], -1, P)) % P, (-b.get(0, 0) * pow(b[x], -1, P)) % P}
                    if roots == {0, 1}:
                        self.bools.add(x)
        self.proj_cons = set(self.local.values())

    # ---- per-copy formula -------------------------------------------------
    def vars(self, tag):
        X = [z3.IntVal(1)] + [z3.Int(f"{tag}_{i}") for i in range(1, self.hdr["nwires"])]
        return X

    @staticmethod
    def aff(lc, scale=1):
        return {i: sg(c) * scale for i, c in lc.items() if sg(c) * scale}

    @staticmethod
    def sub(d1, d2):
        d = dict(d1)
        for i, c in d2.items():
            d[i] = d.get(i, 0) - c
        return {i: c for i, c in d.items() if c}

    def krange(self, d):
        # integer range of the affine form under the wire domains: bools [0,1], others [0,p-1]
        lo = hi = d.get(0, 0)
        for i, c in d.items():
            if i == 0:
                continue
            ub = 1 if i in self.bools else P - 1
            lo += min(0, c * ub)
            hi += max(0, c * ub)
        return -((-lo) // P), hi // P

    def expr(self, d, X):
        return z3.Sum([c * X[i] for i, c in d.items()]) if d else z3.IntVal(0)

    def z(self, d, X):
        """d == 0 (mod p), as an exact finite disjunction over the possible quotients."""
        e = self.expr(d, X)
        k0, k1 = self.krange(d)
        assert k1 - k0 < 64, (k0, k1)
        return z3.Or([e == P * k for k in range(k0, k1 + 1)]) if k1 >= k0 else z3.BoolVal(False)

    def encode_con(self, k, X):
        a, b, c = self.cons[k]
        A, B, C = self.aff(a), self.aff(b), self.aff(c)
        if not a or not b:
            return "lin", self.z(C, X)
        if not c:
            return "zero", z3.Or(self.z(A, X), self.z(B, X))
        for f, g in ((a, b), (b, a)):
            if len(f) == 1 and 0 not in f:
                (x,) = f
                if x in self.bools:
                    G = self.aff(g, sg(f[x]))
                    return "bool", z3.If(X[x] == 0, self.z(C, X), self.z(self.sub(G, C), X))
        if k in self.proj_cons:
            for f, g in ((a, b), (b, a)):
                if len(f) == 1 and 0 not in f:
                    (y,) = f
                    if self.local.get(y) == k:
                        return "inv", z3.Or(z3.Not(self.z(self.aff(g), X)), self.z(C, X))
        return None, None

    def formula(self, X, subset=None):
        fs, kinds, dropped = [], {}, []
        rng = range(len(self.cons)) if subset is None else subset
        for k in rng:
            kind, f = self.encode_con(k, X)
            if f is None:
                dropped.append(k)
                continue
            kinds[kind] = kinds.get(kind, 0) + 1
            fs.append(f)
        wires = set()
        for k in rng:
            a, b, c = self.cons[k]
            wires |= (set(a) | set(b) | set(c)) - {0}
        for w in wires:
            if w in self.local:
                continue
            fs.append(z3.And(X[w] >= 0, X[w] < P))
            if w in self.bools:
                fs.append(z3.Or(X[w] == 0, X[w] == 1))
        return fs, kinds, dropped

    # ---- boolean lemma fixpoint -------------------------------------------
    def cone(self, w, depth=2):
        ks, front = set(), {w}
        for _ in range(depth):
            nk = set().union(*(self.occ.get(x, set()) for x in front)) - ks
            ks |= nk
            front = set()
            for k in nk:
                a, b, c = self.cons[k]
                front |= (set(a) | set(b) | set(c)) - {0}
        return sorted(ks)

    def candidates(self):
        cand = set()
        for k in range(len(self.cons)):
            if self.encode_con(k, self.vars("_c"))[1] is not None:
                continue
            a, b, _ = self.cons[k]
            for f in (a, b):
                if len(f) == 1 and 0 not in f:
                    (x,) = f
                    if x not in self.bools:
                        cand.add(x)
        return cand

    def saturate(self, log=print, depth=3):
        X = self.vars("s")
        rounds = 0
        while True:
            cand = self.candidates()
            new = set()
            for x in sorted(cand):
                fs, _, _ = self.formula(X, self.cone(x, depth))
                s = z3.Solver()
                s.add(fs)
                s.add(X[x] != 0, X[x] != 1)
                r = s.check()
                if r == z3.unsat:
                    new.add(x)
            rounds += 1
            log(f"  boolean-lemma round {rounds}: {len(cand)} candidates, {len(new)} proved")
            if not new:
                return
            self.bools |= new
