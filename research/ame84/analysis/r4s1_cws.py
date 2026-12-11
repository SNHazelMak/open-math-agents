"""r4s1 (round 4): exact checks for the CWS / union-stabilizer route to a ((7,4,4))_4 code.

Facts used (proofs in notes/findings.md, r4s1 entry):
 * A ((7,4,4))_4 is pure (Huber-Grassl), so in CWS form span{Z^c|G>: c in C}, 0 in C, the base stabilizer
   state |G> must be 3-uniform, and all nonzero differences c-c' must lie in Good = {syndromes s : the coset of
   the stabilizer with syndrome s has no element of site-weight <= 3}.
 * Binary-additive labels (F4 / Z2^2, i.e. 14-qubit graph with sites = qubit pairs): a 3-clique {0,a,b} gives
   a,b,a+b in Good, so {0,a,b,a+b} is an additive [[7,1,4]]_4 stabilizer code -> excluded by Ball-Moreno-Simoens.
   Check 1 verifies "no a,b in Good with a+b in Good" on sampled pair-3-uniform 14-qubit graph states and
   F4-linear 7-vertex graph states (an independent partial check of BMS, not a proof).
 * Z4 labels: no 3-uniform Z4 stabilizer state on 7 ququarts exists (2-torsion reduction to a pure binary
   [[7,k>=0,4]]_2). Check 2: exhaustive over all 2^21 binary graphs on 7 vertices -> none is 3-uniform; since a
   Z4 graph Gamma with Gamma mod 2 non-3-uniform has a stabilizer X^{2a'}Z^{2 Gamma a'} on <=3 sites, no Z4
   graph state on 7 ququarts is 3-uniform (graph-state special case of the general argument).
Run:  py analysis\\r4s1_cws.py
"""
import itertools
import time

import numpy as np

rng = np.random.default_rng(4401)
t0 = time.time()
n = 7
subsets3 = [s for s in itertools.combinations(range(n), 3)]

# ---------------- Check 2: all binary graphs on 7 vertices, 3-uniformity ----------------
edges = list(itertools.combinations(range(n), 2))
n_graphs = 1 << len(edges)
n_uniform = 0
CH = 1 << 17
for start in range(0, n_graphs, CH):
    g = np.arange(start, min(start + CH, n_graphs), dtype=np.int64)
    rows = np.zeros((g.size, n), dtype=np.int64)
    for e, (u, v) in enumerate(edges):
        bit = (g >> e) & 1
        rows[:, u] |= bit << v
        rows[:, v] |= bit << u
    bad = np.zeros(g.size, dtype=bool)
    for S in subsets3:
        smask = sum(1 << v for v in S)
        for r in range(1, 8):
            A = [S[i] for i in range(3) if (r >> i) & 1]
            x = np.zeros(g.size, dtype=np.int64)
            for v in A:
                x ^= rows[:, v]
            bad |= (x & ~smask & 127) == 0  # stabilizer X_A Z^{Gamma A} supported inside S
    n_uniform += int((~bad).sum())
print(f"[check2] binary graphs on 7 vertices: {n_graphs}, 3-uniform: {n_uniform}  ({time.time()-t0:.1f}s)")

# ---------------- Check 1: binary-additive bases (pairs of qubits) ----------------
def pair_uniform(G):
    """G: 14x14 binary symmetric adjacency (qubit 2i, 2i+1 = site i). 3-uniform over sites?"""
    for S in subsets3:
        q = [2 * v + b for v in S for b in (0, 1)]
        qc = [j for j in range(14) if j not in q]
        M = G[np.ix_(qc, q)] % 2
        if np.linalg.matrix_rank(M.astype(float)) < 6:  # quick screen (real rank >= F2 rank)
            return False
        # exact F2 rank
        A = M.copy()
        r = 0
        for c in range(6):
            piv = [i for i in range(r, A.shape[0]) if A[i, c]]
            if not piv:
                return False
            A[[r, piv[0]]] = A[[piv[0], r]]
            for i in range(A.shape[0]):
                if i != r and A[i, c]:
                    A[i] ^= A[r]
            r += 1
    return True


def good_set_binary(G):
    """Syndromes s in F2^14 (as ints) with no Pauli of site-weight <=3 mapping to s: s = b + G a."""
    cols = [int(sum(int(G[i, j]) << i for i in range(14))) for j in range(14)]  # column j of G as int
    hit = np.zeros(1 << 14, dtype=bool)
    for S in subsets3:
        q = [2 * v + b for v in S for b in (0, 1)]
        bmask = np.array([sum(((r >> i) & 1) << q[i] for i in range(6)) for r in range(64)], dtype=np.int64)
        for r in range(64):
            ga = 0
            for i in range(6):
                if (r >> i) & 1:
                    ga ^= cols[q[i]]
            hit[ga ^ bmask] = True
    good = np.flatnonzero(~hit)
    return good, hit[0]


def has_triangle(good):
    gs = set(good.tolist())
    for i, a in enumerate(good):
        for b in good[i + 1:]:
            if int(a ^ b) in gs:
                return True
    return False


# F4 = F2[w]/(w^2+w+1); element e = e0 + 2*e1 meaning e0 + e1 w. Multiplication by g as 2x2 binary matrix.
def f4_mat(g):
    # basis 1, w: g*1 = g ; g*w
    mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    m = np.zeros((2, 2), dtype=np.int64)
    for j, e in enumerate((1, 2)):
        p = mul[g][e]
        m[0, j], m[1, j] = p & 1, (p >> 1) & 1
    return m


stats = {"f4lin": [0, 0, 0], "bin14": [0, 0, 0]}  # tried, uniform, triangles
t1 = time.time()
while time.time() - t1 < 25 and (stats["f4lin"][1] < 15 or stats["bin14"][1] < 15):
    for kind in ("f4lin", "bin14"):
        if stats[kind][1] >= 15:
            continue
        stats[kind][0] += 1
        if kind == "f4lin":
            Gq = np.triu(rng.integers(0, 4, size=(n, n)), 1)
            Gq = Gq + Gq.T
            G = np.zeros((14, 14), dtype=np.int64)
            for i in range(n):
                for j in range(n):
                    if i != j:
                        G[2 * i:2 * i + 2, 2 * j:2 * j + 2] = f4_mat(int(Gq[i, j]))
            # F4 graph state with trace-symplectic form: X(a)|G> ~ Z(Gamma a) w.r.t. the dual basis; as a binary
            # stabilizer group {(a, M a)} with M the 14x14 binary matrix of Gamma composed with the trace-dual map.
            # Isotropy needs M symmetric: use M = G @ T with T the Gram matrix of tr(x y) in basis (1, w).
            T = np.array([[0, 1], [1, 1]], dtype=np.int64)  # tr(1)=0, tr(w)=1, tr(w^2)=tr(w+1)=1
            Tb = np.kron(np.eye(n, dtype=np.int64), T)
            G = (Tb @ G) % 2
            if not np.array_equal(G, G.T):
                G = (G @ Tb) % 2
            assert np.array_equal(G, G.T)
        else:
            G = np.triu(rng.integers(0, 2, size=(14, 14)), 1)
            G = G + G.T
        if not pair_uniform(G):
            continue
        stats[kind][1] += 1
        good, zero_hit = good_set_binary(G)
        tri = has_triangle(good)
        stats[kind][2] += int(tri)
        print(f"[check1:{kind}] uniform base #{stats[kind][1]}: |Good|={good.size} triangle(0,a,b,a+b)={tri}")
print(f"[check1] summary (tried, pair-3-uniform, with triangle): {stats}  total {time.time()-t0:.1f}s")
