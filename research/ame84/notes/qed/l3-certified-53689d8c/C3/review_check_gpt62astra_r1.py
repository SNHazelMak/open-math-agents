"""Reviewer's independent re-check of C3/proof_gpt62astra_r1.md, sections 1-2.

(1) Unnormalized vectorized GF(2) exhaustion of all 2^30 pi-invariant graphs
    (numpy, own indexing and own elimination; no code shared with the proof).
(2) Explicit state-vector check of one surviving graph: Schmidt ranks by SVD.
(3) Orbit facts used in section 2.
"""
import itertools
import numpy as np

A, B = (0, 4, 2, 6), (1, 3, 7, 5)
POS = {s: (0, r) for r, s in enumerate(A)} | {s: (1, r) for r, s in enumerate(B)}
J = ["0246", "0127", "0235", "0134", "0367", "0123", "0124", "0126", "0135",
     "0147", "0236"]
EXTRA = ["0136", "0145"]


def pi_site(s):
    h, r = POS[s]
    return (A, B)[h][(r + 1) % 4]


def orbit(cut):
    out, cur = set(), frozenset(map(int, cut))
    for _ in range(4):
        out.add(cur)
        out.add(frozenset(range(8)) - cur)
        cur = frozenset(pi_site(s) for s in cur)
    return out


def orbit_facts():
    allc = {frozenset(c) for c in itertools.combinations(range(8), 4)}
    tested = set().union(*(orbit(c) for c in J))
    untested = allc - tested
    assert untested == set().union(*(orbit(c) for c in EXTRA)), "orbit split"
    assert len(untested) == 8
    for pair in ({0, 2}, {1, 7}):
        assert not any(pair <= c for c in untested)
    for c in allc:
        if len(c & set(A)) in (1, 3):
            assert c in tested
    # 6(2^r-1) <= 2^{2r}-1 fails for r=1,2
    assert all(6 * (2**r - 1) > 2**(2 * r) - 1 for r in (1, 2))
    print("orbit facts: 8 untested 4-sets = orbits of 0136,0145; none contains {0,2} or {1,7};"
          " all 3:1 sets tested; counting bound fails for r=1,2")


def entry_bit(q1, q2):
    """Return ('zero',) or ('bit', k) or ('xor', ks) giving Gamma[q1,q2] as a lane bit.
    Layout: bits 0-6 half A (N[i][j]: 2i+j, O[i][j]: 4+i+j), 7-13 half B,
    14+4d+2i+j cross X_d[i][j] = Gamma[(A,r,i),(B,r+d,j)]."""
    (s1, c1), (s2, c2) = q1, q2
    (h1, r1), (h2, r2) = POS[s1], POS[s2]
    if h1 == h2:
        d = (r2 - r1) % 4
        if d == 0:
            return None
        base = 7 * h1
        if d == 1:
            return base + 2 * c1 + c2
        if d == 3:
            return base + 2 * c2 + c1
        return base + 4 + c1 + c2
    if h1 == 1:
        (s1, c1), (s2, c2), (h1, r1), (h2, r2) = (s2, c2), (s1, c1), (h2, r2), (h1, r1)
    d = (r2 - r1) % 4
    return 14 + 4 * d + 2 * c1 + c2


def cut_rows(cut, bits):
    """bits: list of 30 uint8 0/1 arrays (lane bits). Returns 8 uint8 row arrays."""
    side = sorted(int(c) for c in cut)
    rest = [s for s in range(8) if s not in side]
    rq = [(s, c) for s in side for c in (0, 1)]
    cq = [(s, c) for s in rest for c in (0, 1)]
    rows = []
    for q1 in rq:
        row = np.zeros_like(bits[0])
        for j, q2 in enumerate(cq):
            k = entry_bit(q1, q2)
            if k is not None:
                row |= bits[k] << j
        rows.append(row)
    return rows


def nonsingular(rows):
    """Vectorized GF(2) insertion basis; True where the 8x8 matrix is invertible."""
    basis = [np.zeros_like(rows[0]) for _ in range(8)]
    for row in rows:
        v = row.copy()
        for b in range(7, -1, -1):
            bit = ((v >> b) & 1).astype(bool)
            empty = basis[b] == 0
            ins = bit & empty
            basis[b] = np.where(ins, v, basis[b])
            v = np.where(ins, 0, np.where(bit, v ^ basis[b], v)).astype(np.uint8)
    ok = np.ones(rows[0].shape, dtype=bool)
    for b in range(8):
        ok &= basis[b] != 0
    return ok


def lane_bits(lanes):
    return [((lanes >> k) & 1).astype(np.uint8) for k in range(30)]


def exhaust():
    # cycle cut depends only on the 16 cross bits: screen all 2^16 cross words first
    words = np.arange(1 << 16, dtype=np.int64)
    flat = words[nonsingular(cut_rows("0246", lane_bits(words << 14)))]
    print("cycle-flat cross words", flat.size, "of 65536")
    counts = {t: 0 for t in J}
    counts["0246"] = flat.size << 14
    surv = []
    intra = np.arange(1 << 14, dtype=np.int64)
    for i in range(0, flat.size, 256):
        lanes = ((flat[i:i + 256, None] << 14) | intra[None, :]).ravel()
        bits = lane_bits(lanes)
        for t in J[1:]:
            keep = nonsingular(cut_rows(t, bits))
            lanes = lanes[keep]
            bits = [b[keep] for b in bits]
            counts[t] += lanes.size
            if lanes.size == 0:
                break
        surv.extend(lanes.tolist())
    for t in J:
        print("after", t, counts[t])
    surv = np.array(surv, dtype=np.int64)
    diag = (surv >> 4 | surv >> 6 | surv >> 11 | surv >> 13) & 1
    print("survivors", surv.size, "with nonzero opposite-block diagonal", int(diag.sum()))
    sb = lane_bits(surv)
    e = [nonsingular(cut_rows(t, sb)) for t in EXTRA]
    print("extras (0136 flat, 0145 flat) counts:",
          {(a, b): int(((e[0] == a) & (e[1] == b)).sum()) for a in (0, 1) for b in (0, 1)})
    return surv


def state_check(n):
    """Build the graph state for lane n and compute Schmidt ranks by SVD."""
    qs = [(s, c) for s in range(8) for c in (0, 1)]
    G = np.zeros((16, 16), dtype=np.int64)
    for a, q1 in enumerate(qs):
        for b, q2 in enumerate(qs):
            if q1[0] != q2[0]:
                k = entry_bit(q1, q2)
                if k is not None:
                    G[a, b] = (n >> k) & 1
    assert (G == G.T).all()
    x = ((np.arange(1 << 16)[:, None] >> np.arange(16)) & 1).astype(np.int64)
    q = (np.einsum('ni,ij,nj->n', x, np.triu(G, 1), x)) & 1
    psi = ((-1.0) ** q).reshape([2] * 16).transpose(range(15, -1, -1)) / 256.0
    ranks = {}
    for t in J + EXTRA:
        side = sorted(int(c) for c in t)
        ax = [2 * s + c for s in side for c in (0, 1)]
        rest = [i for i in range(16) if i not in ax]
        M = np.transpose(psi, ax + rest).reshape(256, 256)
        sv = np.linalg.svd(M, compute_uv=False)
        ranks[t] = int((sv > 1e-9).sum())
    print("state-vector Schmidt ranks for survivor", n, ranks)
    assert all(ranks[t] == 256 for t in J)
    assert min(ranks[t] for t in EXTRA) < 256


if __name__ == "__main__":
    orbit_facts()
    s = exhaust()
    assert s.size == 3456
    state_check(int(s[0]))
    state_check(int(s[-1]))
    print("PASS")
