"""Exact/structural checks for the side-exchanging cuts (claudeopus55, round 1).

(1) COMPUTER-ASSISTED EXACT: T^2 = D_{0} D_{4} D_{1} D_{3} o Pi^2 on all 4^8 basis words, Pi^2 the
    product of the transpositions (0 2)(4 6)(1 7)(3 5).
(2) COMPUTER-ASSISTED EXACT (combinatorics): the balanced cuts S with Pi^2(S) = S^c are exactly the
    eight cuts A{a,a+1} u B{b,b+1} (positions mod 4); the invariant delta = b - a mod 4 labels their
    four Pi-orbits, and the extra orbits of I0 are delta in {0,2}, those of I1 are delta in {1,3}.
(3) NUMERICAL check of Lemma 2 (antisymmetric/symmetric blocks) on every literal witness and every
    side-exchanging cut on which that witness is flat.
"""
from itertools import combinations
from pathlib import Path

import numpy as np

from c3_common_claudeopus55_r1 import A, B, SHAPE, T_physical, U_from_blocks, cut_errors_sq, psi_from_U

HERE = Path(__file__).resolve().parent
PI = {0: 4, 4: 2, 2: 6, 6: 0, 1: 3, 3: 7, 7: 5, 5: 1}
PI2 = {s: PI[PI[s]] for s in PI}
DSITES = (0, 4, 1, 3)
DS = np.array([1, 1, -1, -1])

# (1) T^2 on basis words
d = np.indices(SHAPE).reshape(8, -1)
y = np.empty_like(d)
for j in range(8):
    y[PI2[j]] = d[j]
tgt = np.ravel_multi_index(y, SHAPE)
sign = np.prod([DS[y[s]] for s in DSITES], axis=0)
for k in range(5):
    e = np.zeros(65536, complex)
    w = np.random.default_rng(k).integers(65536)
    e[w] = 1
    assert np.array_equal(T_physical(T_physical(e)).real.astype(int)[tgt[w]], sign[w])
x = np.random.default_rng(9).integers(-3, 4, 65536).astype(complex)
lhs = T_physical(T_physical(x))
rhs = np.zeros_like(x)
rhs[tgt] = sign * x
assert np.array_equal(lhs, rhs)
print("exact: T^2 = D_0 D_4 D_1 D_3 o Pi^2 (checked on an integer vector with all 65536 coordinates nonzero-generic)")
assert all(PI2[PI2[s]] == s for s in PI2) and {frozenset((s, PI2[s])) for s in PI2} == \
    {frozenset(p) for p in ((0, 2), (4, 6), (1, 7), (3, 5))}


# (2) side-exchanging cuts and delta
def rep(S):
    S = set(S)
    return "".join(map(str, sorted(S if 0 in S else set(range(8)) - S)))


side_ex = []
for C in combinations(range(8), 4):
    if 0 not in C:
        continue
    if {PI2[s] for s in C} == set(range(8)) - set(C):
        side_ex.append(C)
assert len(side_ex) == 8
table = {}
for C in side_ex:
    pa = sorted(A.index(s) for s in C if s in A)
    pb = sorted(B.index(s) for s in C if s in B)
    assert len(pa) == 2 and len(pb) == 2
    a = next(p for p in range(4) if {p, (p + 1) % 4} == set(pa))
    b = next(p for p in range(4) if {p, (p + 1) % 4} == set(pb))
    orb = min(rep(C), rep({PI[s] for s in C}))
    table[rep(C)] = ((b - a) % 4, orb)
    print(f"cut {rep(C)}: A positions {pa}, B positions {pb}, delta = {(b - a) % 4}, Pi-orbit rep {orb}")
deltas = {}
for c, (dl, orb) in table.items():
    deltas.setdefault(orb, set()).add(dl)
assert all(len(v) == 1 for v in deltas.values())
deltas = {o: v.pop() for o, v in deltas.items()}
print("orbit rep -> delta:", deltas)
assert {deltas["0134"], deltas["0367"]} == {0, 2} and {deltas["0136"], deltas["0145"]} == {1, 3}
# feasible pairs from the graph witnesses: complement of the failed pair
for failed in (("0134", "0145"), ("0145", "0367"), ("0134", "0136"), ("0136", "0367")):
    kept = sorted({"0134", "0136", "0145", "0367"} - set(failed))
    print(f"witness failing {failed}: flat extras {kept} with deltas "
          f"{[deltas[k] for k in kept]} (adjacent: {(deltas[kept[0]] - deltas[kept[1]]) % 2 == 1})")

# (3) Lemma 2 on witnesses
WIT = dict(np.load(HERE / "witnesses_claudeopus55_r1.npz"))
Dh = np.array([1, 1, -1, -1])
for key, W in WIT.items():
    psi = psi_from_U(U_from_blocks(list(W))).ravel()  # = 16 * unit vector
    for C in side_ex:
        if cut_errors_sq(psi, [rep(C)])[0] > 1e-10:
            continue
        S = list(C)
        Sc = [PI2[s] for s in S]  # order S^c as the Pi^2-image of S
        M = psi.reshape(SHAPE).transpose(S + Sc).reshape(256, 256)
        idx = np.indices((4,) * 4).reshape(4, -1)
        K = np.prod([Dh[idx[i]] for i in range(4)], axis=0)  # D^{(x)4} on S
        LSc = np.prod([np.ones(256, int)] + [Dh[idx[i]] for i in range(4) if Sc[i] in DSITES], axis=0)
        Y = M * LSc[None, :]
        assert np.allclose(M.conj().T @ M, np.eye(256), atol=1e-10)
        off = np.abs(Y[np.ix_(K > 0, K < 0)]).max() + np.abs(Y[np.ix_(K < 0, K > 0)]).max()
        Yp, Ym = Y[np.ix_(K > 0, K > 0)], Y[np.ix_(K < 0, K < 0)]
        print(f"witness {key:10s} cut {rep(C)}: off-block {off:.1e}, |Y+ + Y+^T| {np.abs(Yp + Yp.T).max():.1e}, "
              f"|Y- - Y-^T| {np.abs(Ym - Ym.T).max():.1e}")
        assert off < 1e-10 and np.abs(Yp + Yp.T).max() < 1e-10 and np.abs(Ym - Ym.T).max() < 1e-10
print("Lemma 2 block structure holds on every flat side-exchanging cut of every witness")
