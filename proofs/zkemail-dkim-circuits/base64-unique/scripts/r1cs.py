"""Minimal raw .r1cs (iden3 binary format v1) + .sym parser. No external deps."""
import struct

P = 21888242871839275222246405745257275088548364400416034343698204186575808495617  # BN254 r (read from .r1cs header; asserted below)


def load_r1cs(path):
    data = open(path, "rb").read()
    assert data[:4] == b"r1cs", "bad magic"
    ver, nsec = struct.unpack_from("<II", data, 4)
    assert ver == 1
    off = 12
    secs = {}
    for _ in range(nsec):
        typ, size = struct.unpack_from("<IQ", data, off)
        off += 12
        secs[typ] = (off, size)
        off += size
    o, _ = secs[1]
    fs, = struct.unpack_from("<I", data, o)
    prime = int.from_bytes(data[o + 4:o + 4 + fs], "little")
    assert prime == P, "not BN254"
    nwires, npub_out, npub_in, npriv_in, nlabels, ncons = struct.unpack_from("<IIIIQI", data, o + 4 + fs)
    o, _ = secs[2]

    def lc(o):
        n, = struct.unpack_from("<I", data, o)
        o += 4
        d = {}
        for _ in range(n):
            w, = struct.unpack_from("<I", data, o)
            v = int.from_bytes(data[o + 4:o + 4 + fs], "little")
            d[w] = v
            o += 4 + fs
        return d, o

    cons = []
    for _ in range(ncons):
        a, o = lc(o)
        b, o = lc(o)
        c, o = lc(o)
        cons.append((a, b, c))
    hdr = dict(nwires=nwires, nout=npub_out, npubin=npub_in, nprivin=npriv_in, ncons=ncons)
    return hdr, cons


def load_sym(path):
    """wire index -> list of signal names (wire -1 means optimized away)."""
    names = {}
    for line in open(path):
        lab, wire, comp, name = line.strip().split(",", 3)
        wire = int(wire)
        if wire >= 0:
            names.setdefault(wire, []).append(name)
    return names


def ev(lc, w):
    return sum(c * w[i] for i, c in lc.items()) % P


def check(cons, w):
    """Return list of indices of violated constraints (A.w * B.w != C.w mod p)."""
    assert w[0] == 1
    return [k for k, (a, b, c) in enumerate(cons) if (ev(a, w) * ev(b, w) - ev(c, w)) % P]


def load_wtns(path):
    data = open(path, "rb").read()
    assert data[:4] == b"wtns"
    ver, nsec = struct.unpack_from("<II", data, 4)
    off = 12
    secs = {}
    for _ in range(nsec):
        typ, size = struct.unpack_from("<IQ", data, off)
        off += 12
        secs[typ] = (off, size)
        off += size
    o, _ = secs[1]
    fs, = struct.unpack_from("<I", data, o)
    n, = struct.unpack_from("<I", data, o + 4 + fs)
    o, _ = secs[2]
    return [int.from_bytes(data[o + i * fs:o + (i + 1) * fs], "little") for i in range(n)]
