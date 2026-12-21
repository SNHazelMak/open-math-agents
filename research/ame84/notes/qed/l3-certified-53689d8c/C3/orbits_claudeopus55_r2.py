"""EXACT bookkeeping for C3, round 2 (claudeopus55).  Integer/set arithmetic only.

Checks, for the literal conventions of ../plan.md (A=(0,4,2,6), B=(1,3,7,5) as positions 0..3,
pi advancing both lists, T = D_0 D_1 P_pi with D = diag(1,1,-1,-1) at destinations 0 and 1):
 1. the 34 mixed balanced cuts fall into the 12 orbits of TESTS under pi and complement;
 2. classification by position type: E is exactly the set of orbits that are NOT
    (adjacent A-pair) x (adjacent B-pair); the four adj x adj orbits are labelled by
    delta = b - a mod 4 (0134:0, 0136:1, 0367:2, 0145:3);
 3. the 2:2 cuts whose A-part and B-part belong to the same pairing of positions
    ({01|23}, {12|30}, {02|13}) are exactly the orbits delta=0, delta=2, 0127, 0235;
    so I0 = {same-pairing 2:2 cuts} + {0123, 0147} + {all four 3:1 orbits};
 4. pi-side-exchanging cuts (pi S = S^c) are exactly 0127 and 0235 (one unordered cut each);
    pi^2-invariant balanced cuts are exactly 0246, 0127, 0235;
 5. T^2 = prod over the pi^2-pairs (a,b) in {(0,2),(4,6),(1,3)->? } of G = D_a SWAP_ab:
    verified on all 4^8 basis words with signs; the pairs are {0,2},{4,6},{1,7},{3,5} with
    D on 0,4,1,3; char poly of G (16x16 integer) is (x-1)^4 (x+1)^4 (x^2+1)^4;
 6. for the cut S=0127 (and 0235) the signed permutation Q of Lemma 3 (twisted transpose)
    is computed exactly; Q^2 = K_S (high-bit parity on S), det Q = 1, and the eigenvalue
    multiplicities of Q are (1:64, -1:64, i:64, -i:64).
"""
from itertools import combinations

import numpy as np
import sympy as sp

A = (0, 4, 2, 6)
B = (1, 3, 7, 5)
PI = {0: 4, 4: 2, 2: 6, 6: 0, 1: 3, 3: 7, 7: 5, 5: 1}
DS = (1, 1, -1, -1)
TESTS = ("0123", "0124", "0126", "0127", "0134", "0135",
         "0136", "0145", "0147", "0235", "0236", "0367")
E = ("0123", "0124", "0126", "0127", "0135", "0147", "0235", "0236")
I0 = E + ("0134", "0367")
ALL = frozenset(range(8))


def canon(S):
    S = frozenset(S)
    return S if 0 in S else ALL - S


def lab(S):
    return "".join(map(str, sorted(canon(S))))


def orbit(S):
    out, cur = set(), frozenset(S)
    for _ in range(8):
        out.add(canon(cur))
        cur = frozenset(PI[j] for j in cur)
    return out


def postype(S):
    a = sorted(A.index(j) for j in S if j in A)
    b = sorted(B.index(j) for j in S if j in B)
    return tuple(a), tuple(b)


def pairkind(p):
    x, y = p
    if (y - x) % 4 == 2:
        return ("opp",)
    s = x if (x + 1) % 4 == y else y  # start of the adjacent pair {s, s+1}
    return ("adj", s)


cuts = [frozenset(c) for c in combinations(range(8), 4) if 0 in c]
assert len(cuts) == 35
mixed = [c for c in cuts if lab(c) != "0246"]
orbs = {}
for c in mixed:
    key = min(lab(x) for x in orbit(c))
    orbs.setdefault(key, set()).add(lab(c))
rep = {}
for t in TESTS:
    hits = [k for k, v in orbs.items() if t in v]
    assert len(hits) == 1
    rep[t] = hits[0]
assert len(set(rep.values())) == 12 and len(orbs) == 12
print("1. 12 mixed orbits; sizes:", {t: len(orbs[rep[t]]) for t in TESTS})

kind = {}
for t in TESTS:
    kinds = set()
    for l in orbs[rep[t]]:
        a, b = postype(frozenset(int(ch) for ch in l))
        if len(a) == 2:
            ka, kb = pairkind(a), pairkind(b)
            if ka[0] == "adj" and kb[0] == "adj":
                kinds.add(("adjxadj", (kb[1] - ka[1]) % 4))
            else:
                kinds.add((ka[0] + "x" + kb[0], None))
        else:
            kinds.add(("3:1", None))
    assert len(kinds) == 1
    kind[t] = kinds.pop()
print("2. orbit kinds:", kind)
assert {t for t in TESTS if kind[t][0] != "adjxadj"} == set(E)
assert {t: kind[t][1] for t in TESTS if kind[t][0] == "adjxadj"} == {"0134": 0, "0136": 1, "0367": 2, "0145": 3}
assert sum(kind[t][0] == "3:1" for t in E) == 4

pairings = [({0, 1}, {2, 3}), ({1, 2}, {3, 0}), ({0, 2}, {1, 3})]
same = set()
for c in mixed:
    a, b = postype(c)
    if len(a) != 2:
        continue
    for P in pairings:
        if set(a) in P and set(b) in P:
            same.add(lab(c))
same_orbits = {t for t in TESTS if orbs[rep[t]] & same}
assert all(orbs[rep[t]] <= same for t in same_orbits)
assert same_orbits == {"0134", "0367", "0127", "0235"}
assert set(I0) == same_orbits | {"0123", "0147"} | {t for t in E if kind[t][0] == "3:1"}
print("3. same-pairing 2:2 orbits:", sorted(same_orbits), "; I0 = these + 0123, 0147 + four 3:1 orbits")

side_ex = sorted({lab(c) for c in cuts if frozenset(PI[j] for j in c) == ALL - c})
pi2 = {j: PI[PI[j]] for j in range(8)}
inv2 = sorted({lab(c) for c in cuts if frozenset(pi2[j] for j in c) == c})
assert side_ex == ["0127", "0235"] and inv2 == ["0127", "0235", "0246"]
print("4. pi S = S^c exactly for", side_ex, "; pi^2-invariant cuts:", inv2)

# 5. T and T^2 on basis words, exact.
words = np.indices((4,) * 8).reshape(8, -1).T


def T_word(x):
    y = [0] * 8
    for j in range(8):
        y[PI[j]] = x[j]
    return tuple(y), DS[y[0]] * DS[y[1]]


def G_word(x):  # product over pi^2 pairs of D_a SWAP_ab, D on a in (0,4,1,3)
    y, s = list(x), 1
    for a, b in ((0, 2), (4, 6), (1, 7), (3, 5)):
        y[a], y[b] = x[b], x[a]
        s *= DS[y[a]]
    return tuple(y), s


bad = 0
for x in map(tuple, words):
    y1, s1 = T_word(x)
    y2, s2 = T_word(y1)
    z, s = G_word(x)
    bad += (y2 != z) or (s1 * s2 != s)
assert bad == 0
G = sp.zeros(16, 16)
for x0 in range(4):
    for x1 in range(4):
        G[4 * x1 + x0, 4 * x0 + x1] = DS[x1]  # |x0 x1> -> D_a |x1 x0>
lam = sp.symbols("lam")
cp = sp.factor(G.charpoly(lam).as_expr())
assert sp.expand(cp - (lam - 1) ** 4 * (lam + 1) ** 4 * (lam ** 2 + 1) ** 4) == 0
print("5. T^2 = prod_p D_a SWAP_ab on all 65536 words, pairs {0,2},{4,6},{1,7},{3,5}; charpoly(G) =", cp)

# 6. twisted transpose for the pi-side-exchanging cuts (Lemma 3), exact integer matrices.
idx = np.indices((4,) * 4).reshape(4, -1).T


def perm_parity(p):
    p, seen, par = list(p), [False] * len(p), 0
    for i in range(len(p)):
        if not seen[i]:
            j, L = i, 0
            while not seen[j]:
                seen[j], j, L = True, p[j], L + 1
            par += L - 1
    return par % 2


for t in ("0127", "0235"):
    S = [int(ch) for ch in t]
    Sc = [PI[s] for s in S]
    assert sorted(S + Sc) == list(range(8))
    sigma = [S.index(pi2[s]) for s in S]  # pi^2 s_k = s_sigma(k)
    # Flattening M[x_S, x_Sc] (S, S^c in the displayed orders).  For the permuted vector,
    # (P_pi psi)(y) = psi(x) with y_{pi j} = x_j, its flattening is N[y_S, y_Sc] = M[y_Sc, y_S o sigma].
    # Check this index rule on all words, then T psi = mu psi reads  Jr Ps M^T Jc = mu M.
    Ps = np.zeros((256, 256), dtype=np.int64)
    Jr = np.zeros(256, dtype=np.int64)
    Jc = np.zeros(256, dtype=np.int64)
    for r, x in enumerate(idx):
        z = tuple(int(x[sigma[k]]) for k in range(4))
        Ps[r, int(np.ravel_multi_index(z, (4,) * 4))] = 1
        Jr[r] = int(np.prod([DS[x[k]] for k in range(4) if S[k] in (0, 1)]))
        Jc[r] = int(np.prod([DS[x[k]] for k in range(4) if Sc[k] in (0, 1)]))
    # brute-force check of the index rule against T_word on all 65536 words
    order = S + Sc
    ok = 0
    for w in map(tuple, words):
        y, s = T_word(w)
        xs, xc = w[:0], None
        rS = int(np.ravel_multi_index([w[j] for j in S], (4,) * 4))
        rC = int(np.ravel_multi_index([w[j] for j in Sc], (4,) * 4))
        yS = int(np.ravel_multi_index([y[j] for j in S], (4,) * 4))
        yC = int(np.ravel_multi_index([y[j] for j in Sc], (4,) * 4))
        # coefficient psi(w)=M[rS,rC] lands at y with sign s:  (T psi)[yS,yC] = s M[rS,rC].
        # Claimed: (T psi)[yS,yC] = Jr[yS] Jc[yC] (Ps M^T)[yS,yC] = Jr[yS] Jc[yC] M[yC, sigma-image of yS]
        tgt = int(np.argmax(Ps[yS]))
        ok += (yC == rS) and (tgt == rC) and (Jr[yS] * Jc[yC] == s)
    assert ok == 65536
    Qp = (Jc[:, None] * Ps.T) * Jr[None, :]  # Q' = Jc Ps^T Jr ;  M' = M Jc satisfies M'^T = mu Q' M'
    K = np.array([int(np.prod([DS[v] for v in x])) for x in idx])
    assert np.array_equal(Qp @ Qp, np.diag(K))
    perm = [int(np.argmax(np.abs(Qp[i]))) for i in range(256)]
    detQ = (-1) ** perm_parity(perm) * int(np.prod([Qp[i, perm[i]] for i in range(256)]))
    ev = np.linalg.eigvals(Qp.astype(float))
    mult = {name: int(np.sum(np.abs(ev - v) < 1e-9)) for name, v in (("1", 1), ("-1", -1), ("i", 1j), ("-i", -1j))}
    print(f"6. cut {t}: S {S}, S^c {Sc}, sigma {sigma}; index rule verified on 65536 words; "
          f"Q'^2 = K_S; det Q' = {detQ}; eigenvalue multiplicities of Q' {mult}")
print("all exact checks passed")
