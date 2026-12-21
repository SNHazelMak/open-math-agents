"""Exact replay for lemma C2 (finite-symmetry restriction of the C1 lift).

Conventions are those of ../../../aletheia/d92ee5fb-*/cayley.py (Hadamard
basis on every high bit).  A half-word w has four base-4 digits; digit j
(bits 2j, 2j+1, bit 2j+1 = high bit) is half position j.  Rows of a matrix X
are A-words, columns B-words, psi[a, b] = X[a, b].  Physical sites:
A = (0, 4, 2, 6), B = (1, 3, 7, 5) by position.

Checks (all integer / Gaussian-integer arithmetic; the float64/complex128
matrix products only combine integers far below 2**53 and are asserted
integral, hence exact):
  1. R^8 = I, R^4 = X_high on all four sites, J^2 = I, J R J = R^{-1},
     R U0 R^{-1} = -i U0 (monomial arithmetic).
  2. The maps S(X) = R X, F(X) = J conj(X) J satisfy S^8 = F^2 = (F S)^2 = id
     (on random Gaussian matrices), the 16 words preserve unitarity and the
     character -i on U0, and U0^dag g(U0 V) = L_g V^(e) J^e with L_g a
     Gaussian monomial; L_g V^(e) J^e commutes with R when V does.
     (Plus a NUMERICAL float sanity check of the H-form of b_g; not a proof.)
  3. Cut covariance: for X in {U0, random monomials, random dense Gaussian},
     purity numerators ||M_C M_C^dag||_F^2 satisfy
     P_{S X}(SHIFT C) = P_X(C), P_{F X}(REFLECT C) = P_X(C) for all 70 cuts.
  4. Orbit action: induced permutations of the 13 cut orbits, the B-shift,
     dihedral relations on sites, and the stabilisers of I0, I1 and of the
     full mixed set among the 16 words S^k F^e.
"""
import sys
from itertools import combinations, product
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
CAYLEY = HERE.parents[2] / "aletheia" / "d92ee5fb-323e-4e01-afa9-c546b27d9322"
sys.path.insert(0, str(CAYLEY))
from cayley import frame  # noqa: E402

N = 256
W = np.arange(N)


# ---------- monomial matrices M|w> = i^ph[w] |p[w]> ----------
class Mono:
    def __init__(self, p, ph):
        self.p = np.asarray(p, dtype=np.int64)
        self.ph = np.asarray(ph, dtype=np.int64) % 4
        assert sorted(self.p.tolist()) == list(range(N))

    def __matmul__(self, o):  # (self o)|w> = self(i^o.ph[w] |o.p[w]>)
        return Mono(self.p[o.p], o.ph + self.ph[o.p])

    def inv(self):
        p = np.empty(N, np.int64)
        p[self.p] = W
        ph = np.empty(N, np.int64)
        ph[self.p] = -self.ph
        return Mono(p, ph)

    def conj(self):
        return Mono(self.p, -self.ph)

    def T(self):
        return self.inv().conj()

    def scale(self, c):  # multiply by i^c
        return Mono(self.p, self.ph + c)

    def __eq__(self, o):
        return np.array_equal(self.p, o.p) and np.array_equal(self.ph, o.ph)

    def dense(self):
        m = np.zeros((N, N), np.complex128)
        m[self.p, W] = (1j) ** self.ph
        return m


def r(w):
    return (((w << 2) & 255) | (w >> 6)) ^ 2


def jrev(w):
    return sum(((w >> (2 * j)) & 3) << (2 * (3 - j)) for j in range(4))


I_ = Mono(W, np.zeros(N))
R = Mono([r(w) for w in range(N)], np.zeros(N))
J = Mono([jrev(w) for w in range(N)], np.zeros(N))
orbs, dest, phase = frame(4, 2)
U0 = Mono(dest, phase)


def power(m, k):
    out = I_
    for _ in range(k):
        out = m @ out
    return out


Rinv = R.inv()
assert power(R, 8) == I_ and not (power(R, 4) == I_)
assert power(R, 4) == Mono(W ^ 0xAA, np.zeros(N)), "R^4 = X_high on all four positions"
assert J @ J == I_ and J.T() == J
assert J @ R @ J == Rinv, "J R J^{-1} = R^{-1}"
assert R @ U0 @ Rinv == U0.scale(3), "R U0 R^{-1} = -i U0"
assert U0 @ U0.T().conj() == I_
print("1. R^8=I, R^4=X_high^(x4), J^2=I, JRJ=R^-1, R U0 R^-1 = -i U0: exact")


# ---------- the maps S, F on monomials and on dense Gaussian matrices ----------
def S_m(X):
    return R @ X


def F_m(X):
    return J @ X.conj() @ J


def word_m(k, e, X):  # g = S^k F^e
    if e:
        X = F_m(X)
    for _ in range(k):
        X = S_m(X)
    return X


Rd, Jd, U0d = R.dense(), J.dense(), U0.dense()


def S_d(X):
    return Rd @ X


def F_d(X):
    return Jd @ X.conj() @ Jd


def exact(m):
    a = np.round(m.real), np.round(m.imag)
    assert np.array_equal(a[0], m.real) and np.array_equal(a[1], m.imag)
    return m


rng = np.random.default_rng(20261220)
dense = [exact(rng.integers(-1, 2, (N, N)) + 1j * rng.integers(-1, 2, (N, N)))
         for _ in range(2)]
for X in dense:
    Y = X
    for _ in range(8):
        Y = S_d(Y)
    assert np.array_equal(Y, X)
    assert np.array_equal(F_d(F_d(X)), X)
    assert np.array_equal(F_d(S_d(F_d(S_d(X)))), X), "(F S)^2 = id"
images = set()
for k, e in product(range(8), range(2)):
    G = word_m(k, e, U0)
    assert G @ G.T().conj() == I_
    assert R @ G @ Rinv == G.scale(3), (k, e)
    images.add((tuple(G.p), tuple(G.ph)))
print("2. S^8=F^2=(FS)^2=id on random Gaussian matrices; all 16 words keep U0 "
      "unitary with character -i; distinct images of U0:", len(images))

# U0^dag g(U0 V) = L_g V^(e) J^e.
Vs = []
for X in dense:
    acc = np.zeros((N, N), np.complex128)
    Y = X
    for _ in range(8):
        acc += Y
        Y = Rd @ Y @ Rd.T
    Vs.append(exact(acc))
    assert np.array_equal(Rd @ acc, acc @ Rd)
for k, e in product(range(8), range(2)):
    Rk = power(R, k)
    L = U0.inv() @ Rk @ (J @ U0.conj() if e else U0)
    if e:
        assert R @ L @ R == L
    else:
        assert R @ L @ Rinv == L
    Ld = L.dense()
    for V in Vs:
        g = U0d @ V
        if e:
            g = F_d(g)
        for _ in range(k):
            g = S_d(g)
        lhs = exact(U0d.conj().T @ g)
        rhs = exact(Ld @ (V.conj() @ Jd if e else V))
        assert np.array_equal(lhs, rhs), (k, e)
        assert np.array_equal(Rd @ rhs, rhs @ Rd)
print("   U0^dag g(U0 V) = L_g V^(e) J^e with L_g Gaussian monomial, commuting "
      "with R for V in the centraliser: exact, 16 words x 2 test V")

# Numerical sanity check (not part of the proof) of the H-form of b_g:
# |det(I+V)|^2 = 2^512/det(I+H^2) and
# |det(I + L V^(e) J^e)|^2 = |det(J^e (I+iH^(e)) ... )|^2/det(I+H^2), see proof.
Hc = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
Hc = Hc + Hc.conj().T
acc = np.zeros((N, N), np.complex128)
for t in range(8):
    acc += np.linalg.matrix_power(Rd, t) @ Hc @ np.linalg.matrix_power(Rd.T, t)
Hn = acc / 40.0
Id = np.eye(N)
Vn = (Id + 1j * Hn) @ np.linalg.inv(Id - 1j * Hn)
ld_IH2 = np.linalg.slogdet(Id + Hn @ Hn)[1]
worst = abs(2 * np.linalg.slogdet(Id + Vn)[1] - (512 * np.log(2) - ld_IH2))
for k, e in product(range(8), range(2)):
    L = (U0.inv() @ power(R, k) @ (J @ U0.conj() if e else U0)).dense()
    g = U0d @ Vn
    if e:
        g = F_d(g)
    for _ in range(k):
        g = S_d(g)
    lhs = 2 * np.linalg.slogdet(Id + U0d.conj().T @ g)[1]
    if e:
        Hb = Hn.conj()
        num = Jd @ (Id + 1j * Hb) + L @ (Id - 1j * Hb)
    else:
        num = (Id - 1j * Hn) + L @ (Id + 1j * Hn)
    worst = max(worst, abs(lhs - (2 * np.linalg.slogdet(num)[1] - ld_IH2)))
print(f"   numerical: H-form of both determinant moduli agrees for 16 words, "
      f"max |log difference| = {worst:.1e}")
assert worst < 1e-6

# ---------- cut covariance via purity numerators ----------
A, B = (0, 4, 2, 6), (1, 3, 7, 5)
AXIS = {A[j]: 3 - j for j in range(4)} | {B[j]: 7 - j for j in range(4)}
CUTS = [frozenset(c) for c in combinations(range(8), 4)]


def purity(X, cut):
    t = X.reshape((4,) * 8)
    first = [AXIS[s] for s in sorted(cut)]
    rest = [AXIS[s] for s in sorted(set(range(8)) - cut)]
    M = t.transpose(first + rest).reshape(N, N)
    G = exact(M @ M.conj().T)
    val = float(np.sum(G.real ** 2 + G.imag ** 2))
    assert val == int(val) and val < 2 ** 53
    return int(val)


def rot(cycle):
    return dict(zip(cycle, cycle[1:] + cycle[:1]))


ID = {j: j for j in range(8)}
SHIFT = rot(A) | {j: j for j in B}
SHIFT_INV = {v: k for k, v in SHIFT.items()}
BSHIFT = {j: j for j in A} | rot(B)
REFLECT = dict(zip(A + B, A[::-1] + B[::-1]))
PI = rot(A) | rot(B)


def move(c, perm):
    return frozenset(perm[j] for j in c)


tests = [("U0", U0d)] + [(f"mono{i}", Mono(rng.permutation(N), rng.integers(0, 4, N)).dense())
                          for i in range(3)] + [(f"dense{i}", X) for i, X in enumerate(dense)]
wrong_dir = 0
for name, X in tests:
    base = {c: purity(X, c) for c in CUTS}
    SX, FX = S_d(X), F_d(X)
    ps = {c: purity(SX, c) for c in CUTS}
    pf = {c: purity(FX, c) for c in CUTS}
    assert all(ps[move(c, SHIFT)] == base[c] for c in CUTS), name
    assert all(pf[move(c, REFLECT)] == base[c] for c in CUTS), name
    wrong_dir += any(ps[move(c, SHIFT_INV)] != base[c] for c in CUTS)
    norm2 = int(round(float(np.sum(np.abs(X) ** 2))))
    prod_cuts = sorted("".join(map(str, sorted(c))) for c in CUTS
                       if base[c] == norm2 ** 2 and 0 in c)
    print(f"3. {name}: P_SX(SHIFT C)=P_X(C), P_FX(REFLECT C)=P_X(C) on 70 cuts; "
          f"distinct purities {len(set(base.values()))}; product cuts (containing 0) {prod_cuts}")
print("   SHIFT^-1 in place of SHIFT is refuted by", wrong_dir, "of", len(tests), "test matrices")
# B shift on the sector: U0 R^T = -i R^{-1} U0.
assert U0 @ R.T() == (Rinv @ U0).scale(3)
print("   on the sector the B-shift X -> X R^T equals -i S^{-1}: exact on U0 "
      "(and in general since X R^-1 = R^-1 (R X R^-1))")

# ---------- orbit action ----------
REPS = ("0123", "0124", "0126", "0127", "0134", "0135", "0136",
        "0145", "0147", "0235", "0236", "0246", "0367")
label = {}
for rep in REPS:
    c = frozenset(map(int, rep))
    for _ in range(4):
        for d in (c, frozenset(range(8)) - c):
            assert label.setdefault(d, rep) == rep
        c = move(c, PI)
assert set(label) == set(CUTS)


def induced(perm):
    act = {}
    for c, rep in label.items():
        assert act.setdefault(rep, label[move(c, perm)]) == label[move(c, perm)]
    return act


def compose(p, q):  # p after q, as site maps
    return {j: p[q[j]] for j in range(8)}


assert compose(SHIFT, PI) == compose(PI, SHIFT)
assert compose(compose(REFLECT, PI), REFLECT) == {v: k for k, v in PI.items()}
assert compose(REFLECT, REFLECT) == ID
assert compose(compose(REFLECT, SHIFT), compose(REFLECT, SHIFT)) == ID
s, f, b = induced(SHIFT), induced(REFLECT), induced(BSHIFT)
assert all(s[b[x]] == x for x in REPS), "B-shift induces s^-1 on orbits"
E = set(REPS) - {"0246", "0134", "0367", "0136", "0145"}
I0, I1 = E | {"0134", "0367"}, E | {"0136", "0145"}
MIXED = set(REPS) - {"0246"}


def site_word(k, e):
    p = REFLECT if e else ID
    for _ in range(k):
        p = compose(SHIFT, p)
    return p


perms = set()
stab = {"I0": [], "I1": [], "MIXED": [], "0127 fixed": []}
for k, e in product(range(8), range(2)):
    act = induced(site_word(k, e))
    perms.add(tuple(act[x] for x in REPS))
    for nm, Iset in (("I0", I0), ("I1", I1), ("MIXED", MIXED)):
        if {act[x] for x in Iset} == Iset:
            stab[nm].append(f"S^{k}F^{e}")
    if act["0127"] == "0127":
        stab["0127 fixed"].append(f"S^{k}F^{e}")
    if k % 2:
        assert {act[x] for x in I0} == I1 and {act[x] for x in I1} == I0
assert len(stab["MIXED"]) == 16
assert stab["I0"] == stab["I1"] == [f"S^{k}F^{e}" for k in range(0, 8, 2) for e in range(2)]
print("4. induced orbit permutation group has order", len(perms),
      "(S^4 acts trivially on sites)")
for nm, lst in stab.items():
    print(f"   words stabilising {nm}: {len(lst)}: {' '.join(lst)}")
print("   s =", {x: s[x] for x in REPS if s[x] != x})
print("   f =", {x: f[x] for x in REPS if f[x] != x})
print("All C2 checks passed.")
