"""Checks for lemma L1 (twisted (4,4) sector).

Part 1 (computer-assisted exact): integer signed-permutation arithmetic only.
Part 2 (numerical sanity check, float64): random vectors and the archived
psi* of notes/aletheia/36426e0b-0034-4477-afa5-8711502fdc9b.

Conventions (as in the target statement and 36426e0b/frame.py): basis word
x = (x_0..x_7), flat index sum x_j 4^(7-j); P_pi moves the digit at site j to
site pi(j); then D = diag(1,1,-1,-1) acts on sites 0 and 1.
"""
from itertools import combinations
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]          # research/ame84/notes
PI = (4, 3, 6, 7, 2, 1, 0, 5)   # pi(j) = PI[j], pi = (0 4 2 6)(1 3 7 5)
A, B = (0, 4, 2, 6), (1, 3, 7, 5)
d = (1, 1, -1, -1)


def digits(x, n):
    return [(x >> (2 * (n - 1 - j))) & 3 for j in range(n)]


def word(ds):
    x = 0
    for a in ds:
        x = 4 * x + a
    return x


# ---------- signed permutations: op|x> = sign[x] |perm[x]> ----------
def T_op():
    perm = np.zeros(4**8, dtype=np.int64)
    sign = np.zeros(4**8, dtype=np.int64)
    for x in range(4**8):
        xs = digits(x, 8)
        y = [0] * 8
        for j in range(8):
            y[PI[j]] = xs[j]
        perm[x] = word(y)
        sign[x] = d[y[0]] * d[y[1]]
    return perm, sign


def R_op():
    """R|a0 a1 a2 a3> = d(a3) |a3 a0 a1 a2>  (D at position 0 after the shift)."""
    perm = np.zeros(256, dtype=np.int64)
    sign = np.zeros(256, dtype=np.int64)
    for x in range(256):
        a = digits(x, 4)
        perm[x] = word([a[3], a[0], a[1], a[2]])
        sign[x] = d[a[3]]
    return perm, sign


def compose(f, g):
    """(f o g)|x> = sign_g[x] sign_f[perm_g[x]] |perm_f[perm_g[x]]>."""
    return f[0][g[0]], g[1] * f[1][g[0]]


def power(f, k):
    n = len(f[0])
    out = (np.arange(n), np.ones(n, dtype=np.int64))
    for _ in range(k):
        out = compose(f, out)
    return out


def trace(f):
    return int(f[1][f[0] == np.arange(len(f[0]))].sum())


def local_op(perm1, sign1, sites):
    """Single-site signed permutation applied on every site in `sites`."""
    perm = np.zeros(4**8, dtype=np.int64)
    sign = np.ones(4**8, dtype=np.int64)
    for x in range(4**8):
        xs = digits(x, 8)
        s = 1
        for j in sites:
            s *= sign1[xs[j]]
            xs[j] = perm1[xs[j]]
        perm[x], sign[x] = word(xs), s
    return perm, sign


def exact_part():
    T = T_op()
    R = R_op()
    # Q: cycle reordering |x> -> |x_0 x_4 x_2 x_6> (x) |x_1 x_3 x_7 x_5>
    Q = np.array([word([digits(x, 8)[j] for j in A + B]) for x in range(4**8)])
    # (R (x) R)|a b> = d(a3) d(b3) |Ra Rb>
    RR_perm = (R[0][:, None] * 256 + R[0][None, :]).ravel()
    RR_sign = (R[1][:, None] * R[1][None, :]).ravel()
    # check Q T = (R(x)R) Q on all 65536 basis words
    assert np.array_equal(Q[T[0]], RR_perm[Q]) and np.array_equal(T[1], RR_sign[Q])
    print("exact: Q T Q^-1 = R (x) R on all 65536 basis words")

    Dn4 = np.array([np.prod([d[a] for a in digits(x, 4)]) for x in range(256)])
    R4 = power(R, 4)
    assert np.array_equal(R4[0], np.arange(256)) and np.array_equal(R4[1], Dn4)
    R8 = power(R, 8)
    assert np.array_equal(R8[0], np.arange(256)) and (R8[1] == 1).all()
    print("exact: R^4 = D^(x)4, R^8 = I")
    trR = [trace(power(R, k)) for k in range(8)]
    print("exact: tr R^k, k=0..7:", trR)
    assert trR == [256] + [0] * 7
    T4 = power(T, 4)
    Dn8 = np.array([np.prod([d[a] for a in digits(x, 8)]) for x in range(4**8)])
    assert np.array_equal(T4[0], np.arange(4**8)) and np.array_equal(T4[1], Dn8)
    trT = [trace(power(T, k)) for k in range(8)]
    print("exact: T^4 = D^(x)8; tr T^k, k=0..7:", trT)
    assert trT == [65536] + [0] * 7
    # dim H_j = (1/8) sum_k zeta^{-jk} tr R^k = 256/8 ; dim V_mu = 65536/8
    print("exact: dim H_j = 32 for all j, dim V_mu = 8192 for all eighth roots mu")

    # digit swap S: 0<->2, 1<->3 on every site of B; S D S = -D
    S = ((2, 3, 0, 1), (1, 1, 1, 1))
    W = local_op(*S, B)
    WT = compose(W, T)
    MTW = compose(T, W)
    assert np.array_equal(WT[0], MTW[0]) and np.array_equal(WT[1], -MTW[1])
    print("exact: W T = -T W for W = S on sites", B)
    # same check for S on A instead (either cycle works)
    WA = local_op(*S, A)
    x1, x2 = compose(WA, T), compose(T, WA)
    assert np.array_equal(x1[0], x2[0]) and np.array_equal(x1[1], -x2[1])
    print("exact: W' T = -T W' for W' = S on sites", A)
    return T, R, Q, W


def apply(f, v):
    out = np.zeros_like(v)
    out[f[0]] = f[1] * v
    return out


def cut_errors(psi):
    psi = psi / np.linalg.norm(psi)
    s = psi.reshape((4,) * 8)
    out = []
    for c in combinations(range(8), 4):
        if 0 not in c:
            continue
        rest = tuple(i for i in range(8) if i not in c)
        m = s.transpose(c + rest).reshape(256, 256)
        out.append(16 * np.linalg.norm(m @ m.conj().T - np.eye(256) / 256))
    return np.array(out)


def numerical_part(T, R, Q, W):
    zeta = np.exp(2j * np.pi / 8)
    Rm = np.zeros((256, 256))
    Rm[R[0], np.arange(256)] = R[1]
    evals, evecs = np.linalg.eig(Rm)
    rng = np.random.default_rng(20261212)
    for m in range(8):
        mu = zeta**m
        v = rng.normal(size=4**8) + 1j * rng.normal(size=4**8)
        p = np.zeros_like(v)
        Tk = v.copy()
        for k in range(8):  # projector (1/8) sum mu^{-k} T^k
            p += mu ** (-k) * Tk
            Tk = apply(T, Tk)
        p /= np.linalg.norm(p)
        assert np.linalg.norm(apply(T, p) - mu * p) < 1e-12
        # cycle-cut flattening X (rows A, columns B, cycle order), X = 16 F_A
        q = np.zeros_like(p)
        q[Q] = p
        X = 16 * q.reshape(256, 256)
        blk = 0.0
        for j in range(8):
            Hj = evecs[:, np.abs(evals - zeta**j) < 1e-8]
            assert Hj.shape[1] == 32
            Y = X @ Hj
            blk = max(blk, np.linalg.norm(Rm @ Y - zeta ** (j + m) * Y))
        e = cut_errors(p)
        eW = cut_errors(apply(W, p))
        eK = cut_errors(p.conj())
        assert np.linalg.norm(apply(T, apply(W, p)) + mu * apply(W, p)) < 1e-12
        assert np.linalg.norm(apply(T, p.conj()) - np.conj(mu) * p.conj()) < 1e-12
        print(f"numerical m={m}: |T p - mu p|<1e-12, max_j |R X h - zeta^(j+m) X h| = {blk:.1e},"
              f" max|e_C(Wp)-e_C(p)| = {abs(eW-e).max():.1e}, max|e_C(conj p)-e_C(p)| = {abs(eK-e).max():.1e}")
        assert blk < 1e-9 and abs(eW - e).max() < 1e-12 and abs(eK - e).max() < 1e-12

    star = ROOT / "aletheia" / "36426e0b-0034-4477-afa5-8711502fdc9b" / "canonical_state.npy"
    if star.exists():
        s = np.load(star).ravel().astype(complex)
        s /= np.linalg.norm(s)
        print("numerical: psi* |T psi* + i psi*| =", np.linalg.norm(apply(T, s) + 1j * s))
        e, eW, eK = cut_errors(s), cut_errors(apply(W, s)), cut_errors(s.conj())
        print("numerical: psi* cut errors range", e.min(), e.max(),
              "| W psi* in V_{+i}:", np.linalg.norm(apply(T, apply(W, s)) - 1j * apply(W, s)) < 1e-12,
              "| max change under W, conj:", abs(eW - e).max(), abs(eK - e).max())


if __name__ == "__main__":
    ops = exact_part()
    numerical_part(*ops)
