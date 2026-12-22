"""Numerical sanity check of lemma S1 (sewing and rotation rules).

This is NOT part of the proof (the proof in proof_claudeopus55_r1.md is formal).
It implements the S1 rewrite rules literally on random closed ket/bra diagrams and
compares evaluations by np.einsum:

  * Rotation: psi is a random unit vector in V = ker(T + iI) (projection of a random
    vector), T = D_0 D_1 P_pi exactly as in l3-certified-53689d8c/C3/c3_common_*.py.
  * Sewing: psi is a product of four ququart Bell pairs on (0,1),(2,3),(4,5),(6,7),
    dressed by random local unitaries; its reduction on S is I/4^|S| iff S contains no
    whole pair, so sewing is tested only on A with A^c pair-free (|A| >= 4).
    A negative control applies the rule where the hypothesis fails.

Run: python check_s1_claudeopus55_r1.py > check_s1_claudeopus55_r1.out
"""
import itertools
import numpy as np

SHAPE = (4,) * 8
PI = [4, 3, 6, 7, 2, 1, 0, 5]          # pi(s): 0->4->2->6->0, 1->3->7->5->1
PI_INV = [PI.index(t) for t in range(8)]
DS = np.array([1.0, 1.0, -1.0, -1.0])
MU = -1j
LETTERS = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"


def T_physical(psi):
    """(T psi)(y) = d(y0) d(y1) psi(y o pi), as in c3_common_claudeopus55_r1.py."""
    d = np.indices(SHAPE).reshape(8, -1)
    y = np.empty_like(d)
    for j in range(8):
        y[PI[j]] = d[j]
    tgt = np.ravel_multi_index(y, SHAPE)
    sign = DS[y[0]] * DS[y[1]]
    out = np.zeros_like(psi)
    out[tgt] = sign * psi
    return out


def random_V_state(rng):
    v = rng.normal(size=4 ** 8) + 1j * rng.normal(size=4 ** 8)
    acc = np.zeros_like(v)
    w = v.copy()
    for r in range(8):                 # projector (1/8) sum_r mu^{-r} T^r
        acc += MU ** (-r) * w
        w = T_physical(w)
    acc /= 8
    acc /= np.linalg.norm(acc)
    assert np.allclose(T_physical(acc), MU * acc)
    return acc.reshape(SHAPE)


def haar(n, rng):
    z = (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / abs(np.diag(r)))


def bell_state(rng):
    t = np.zeros(SHAPE, dtype=complex)
    for a, b, c, d in itertools.product(range(4), repeat=4):
        t[a, a, b, b, c, c, d, d] = 1 / 16.0  # (1/2 per pair)^4
    for s in range(8):
        t = np.moveaxis(np.tensordot(haar(4, rng), t, axes=([1], [s])), 0, s)
    return t


# ---------------------------------------------------------------------------
# Diagrams.  kets, bras: lists of vertex names.  wires: list of
# [ket, ket_port, bra, bra_port, label] (label in {0,1}: I or D).
# loops: list of labels of detached loops.  Evaluation = sum over one index per
# wire (D is diagonal, so both ends of a wire carry the same index) of the
# product of vertex coefficients and d(a)^label.
# ---------------------------------------------------------------------------

def evaluate(diag, psi):
    kets, bras, wires, loops = diag
    for lab in loops:
        if lab == 1:
            return 0.0
    scal = 4.0 ** len(loops)
    if not wires:
        return scal
    ops, subs = [], []
    portmap = {}
    for w, (k, kp, b, bp, lab) in enumerate(wires):
        portmap[(k, kp)] = LETTERS[w]
        portmap[(b, bp)] = LETTERS[w]
        if lab:
            ops.append(DS)
            subs.append(LETTERS[w])
    for k in kets:
        ops.append(psi)
        subs.append("".join(portmap[(k, p)] for p in range(8)))
    for b in bras:
        ops.append(psi.conj())
        subs.append("".join(portmap[(b, p)] for p in range(8)))
    expr = ",".join(subs) + "->"
    return scal * np.einsum(expr, *ops, optimize="greedy")


def e_r(r, s):
    return sum(1 for j in range(r) if s in (pow_pi(j, 0), pow_pi(j, 1))) % 2


def pow_pi(j, s):
    for _ in range(j):
        s = PI[s]
    return s


def pow_pi_inv(j, s):
    for _ in range(j):
        s = PI_INV[s]
    return s


def rotate(diag, v, r):
    """S1.2: wire at old port s of v moves to port pi^{-r}(s), label += e_r(s)."""
    kets, bras, wires, loops = diag
    new = []
    for (k, kp, b, bp, lab) in wires:
        if k == v:
            lab, kp = (lab + e_r(r, kp)) % 2, pow_pi_inv(r, kp)
        if b == v:
            lab, bp = (lab + e_r(r, bp)) % 2, pow_pi_inv(r, bp)
        new.append([k, kp, b, bp, lab])
    return (kets, bras, new, list(loops))


def sew(diag, K, B, A):
    """S1.1 literally: requires identity wires K:s -> B:s for s in A, |A|>=4.
    Returns (factor, new diagram)."""
    kets, bras, wires, loops = diag
    A = set(A)
    for s in A:
        assert any(w[0] == K and w[1] == s and w[2] == B and w[3] == s and w[4] == 0
                   for w in wires)
    Ac = [s for s in range(8) if s not in A]
    sewn = [w for w in wires if w[0] == K and w[2] == B and w[1] == w[3] and w[1] in A
            and w[4] == 0]
    rest = [w for w in wires if w not in sewn]
    # Splice: for t in Ac, the wire at K:t (its bra end goes on) is joined to the wire
    # at B:t (its ket end goes on).  Follow chains starting from wires whose ket end is
    # not at K (a free ket end); remaining wires all touch K and B only -> loops.
    at_K = {w[1]: i for i, w in enumerate(rest) if w[0] == K}
    at_B = {w[3]: i for i, w in enumerate(rest) if w[2] == B}
    used = set()
    out = []
    new_loops = list(loops)
    for i, w in enumerate(rest):
        if i in used or w[0] == K:
            continue
        lab, cur = 0, i
        start = (w[0], w[1])
        while True:
            used.add(cur)
            k, kp, b, bp, l = rest[cur]
            lab ^= l
            if b == B:                    # bra end at B:bp -> continue via K:bp
                cur = at_K[bp]
                continue
            out.append([start[0], start[1], b, bp, lab])
            break
    for i in range(len(rest)):
        if i in used:
            continue
        lab, cur = 0, i
        while cur not in used:           # closed cycle through K and B only
            used.add(cur)
            k, kp, b, bp, l = rest[cur]
            assert k == K and b == B
            lab ^= l
            cur = at_K[bp]
        new_loops.append(lab)
    nk = [k for k in kets if k != K]
    nb = [b for b in bras if b != B]
    return 4.0 ** (len(A) - 8), (nk, nb, out, new_loops)


def random_matching(rng, kets, bras, fixed=()):
    """Random perfect matching ket ports -> bra ports avoiding ports used in fixed,
    rejecting matchings with a large contraction intermediate."""
    used_k = {(w[0], w[1]) for w in fixed}
    used_b = {(w[2], w[3]) for w in fixed}
    kp = [(k, p) for k in kets for p in range(8) if (k, p) not in used_k]
    bp = [(b, p) for b in bras for p in range(8) if (b, p) not in used_b]
    while True:
        perm = rng.permutation(len(bp))
        wires = [list(fixed_w) for fixed_w in fixed]
        for i, (k, p) in enumerate(kp):
            b, q = bp[perm[i]]
            wires.append([k, p, b, q, int(rng.integers(2))])
        # cheap size heuristic: each ket shares >= 4 wires with some bra
        ok = all(max(sum(1 for w in wires if w[0] == k and w[2] == b) for b in bras) >= 4
                 for k in kets)
        if ok:
            return wires


def structured_matching(rng, kets, bras, nshare=5):
    """ket_i shares nshare random ports with bra_i (random targets), rest random."""
    fixed = []
    for k, b in zip(kets, bras):
        ps = rng.choice(8, nshare, replace=False)
        qs = rng.choice(8, nshare, replace=False)
        for p, q in zip(ps, qs):
            fixed.append([k, int(p), b, int(q), int(rng.integers(2))])
    return random_matching(rng, kets, bras, fixed)


def main():
    rng = np.random.default_rng(20261221)
    psi = random_V_state(rng)
    print("random V state: ||T psi - mu psi|| =",
          np.linalg.norm(T_physical(psi.ravel()) - MU * psi.ravel()))
    print("T^4 == D^{x8} on psi:", end=" ")
    w = psi.ravel()
    for _ in range(4):
        w = T_physical(w)
    D8 = DS
    for _ in range(7):
        D8 = np.kron(D8, DS)
    print(np.allclose(w, D8 * psi.ravel()))
    print("e_r table (rows r=0..7, cols s=0..7):")
    for r in range(8):
        print("  r=%d" % r, [e_r(r, s) for s in range(8)])

    # ---- rotation ----
    worst = 0.0
    ntest = 0
    mags = []
    for trial in range(12):
        nv = 1 if trial < 4 else 2
        kets = ["k%d" % i for i in range(nv)]
        bras = ["b%d" % i for i in range(nv)]
        diag = (kets, bras, structured_matching(rng, kets, bras, 5 if nv == 2 else 8)
                if nv == 2 else random_matching(rng, kets, bras), [])
        base = evaluate(diag, psi)
        mags.append(abs(base))
        for v in kets + bras:
            for r in range(8):
                val = evaluate(rotate(diag, v, r), psi)
                ph = MU ** r if v.startswith("k") else np.conj(MU) ** r
                worst = max(worst, abs(val - ph * base))
                ntest += 1
    print("rotation: %d tests, max |eval(rot) - phase*eval| = %.3e; |eval| of the 12 base diagrams in [%.3e, %.3e]" % (ntest, worst, min(mags), max(mags)))

    # ---- sewing ----
    bell = bell_state(rng)
    pairs = [(0, 1), (2, 3), (4, 5), (6, 7)]
    good_A = [A for k in range(4, 9) for A in itertools.combinations(range(8), k)
              if not any(a not in A and b not in A for a, b in pairs)]
    print("sewing sets A with flat complement for the Bell control:", len(good_A))
    worst = 0.0
    ntest = 0
    nloops = 0
    nonzero = 0
    for A in good_A:
        for rep in range(2):
            Ac = [s for s in range(8) if s not in A]
            fixed = [["K", s, "B", s, 0] for s in A]
            # wires among K/B complement ports with probability, rest to k1/b1
            kets, bras = ["K", "k1"], ["B", "b1"]
            fk = list(Ac)
            fb = list(Ac)
            rng.shuffle(fb)
            internal = int(rng.integers(len(Ac) + 1))
            for i in range(internal):
                fixed.append(["K", fk[i], "B", fb[i], int(rng.integers(2))])
            wires = random_matching(rng, kets, bras, fixed) if True else None
            diag = (kets, bras, wires, [])
            lhs = evaluate(diag, bell)
            nonzero += abs(lhs) > 1e-8
            fac, sd = sew(diag, "K", "B", A)
            nloops += len(sd[3])
            rhs = fac * evaluate(sd, bell)
            worst = max(worst, abs(lhs - rhs))
            ntest += 1
    print("sewing: %d tests (%d loops created, %d with |lhs| > 1e-8), max |lhs - rhs| = %.3e"
          % (ntest, nloops, nonzero, worst))

    # ---- negative control: A^c contains a whole Bell pair ----
    bad = (2, 3, 4, 5, 6, 7)    # A^c = {0,1}
    fixed = [["K", s, "B", s, 0] for s in bad]
    diag = (["K", "k1"], ["B", "b1"], random_matching(rng, ["K", "k1"], ["B", "b1"], fixed), [])
    fac, sd = sew(diag, "K", "B", bad)
    print("negative control (A^c={0,1} not flat): |lhs - rhs| = %.3e"
          % abs(evaluate(diag, bell) - fac * evaluate(sd, bell)))


if __name__ == "__main__":
    main()
