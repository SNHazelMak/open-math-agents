"""Exact cross-check of the k = 3 block-rigidity lemma (L4 note, section 3).  Not a premise of the proof.
Block: rows 1..4, columns 1..4, edges (i,j) with i != j.  For rows i != j the common columns are the other two.
Condition (from Lemma 2 at k = 3): for every row pair, z(i,k) - z(j,k) - z(i,l) + z(j,l) = M/2 (mod M).
Claim: the solution set equals {kappa + delta_i + eps_j}, kappa = (M/2) * 1[(i,j) in {(2,4),(3,2),(4,3)}],
so it has exactly M^7 elements (potentials on a connected bipartite graph with 8 vertices: M^8 / M).
Brute force over all M^12 labellings for M = 2 and M = 4.
"""
import itertools
import numpy as np

edges = [(i, j) for i in range(4) for j in range(4) if i != j]
pos = {e: t for t, e in enumerate(edges)}
rects = []
for i, j in itertools.combinations(range(4), 2):
    k, l = [c for c in range(4) if c not in (i, j)]
    rects.append((pos[(i, k)], pos[(j, k)], pos[(i, l)], pos[(j, l)]))
kappa_edges = {(1, 3), (2, 1), (3, 2)}   # 0-based version of (2,4), (3,2), (4,3)

for M in (2, 4):
    grids = np.array(list(itertools.product(range(M), repeat=12)), dtype=np.int8) if M == 2 else None
    count = 0
    potential_ok = True
    if M == 2:
        Z = grids
    else:
        Z = np.indices((M,) * 12).reshape(12, -1).T.astype(np.int8)
    good = np.ones(len(Z), dtype=bool)
    for a, b, c, d in rects:
        good &= ((Z[:, a] - Z[:, b] - Z[:, c] + Z[:, d]) % M) == M // 2
    S = Z[good]
    count = len(S)
    # every solution minus kappa must be a potential: check all 4-cycles and 6-cycles vanish <=> fix gauge and compare
    kap = np.array([M // 2 if e in kappa_edges else 0 for e in edges], dtype=np.int8)
    Y = (S - kap) % M
    # gauge: delta_0 = 0, eps_j = y(0,j) for j = 1..3, delta_i = y(i,0) - eps_0 with eps_0 = 0
    eps = np.zeros((len(Y), 4), dtype=np.int8); dlt = np.zeros((len(Y), 4), dtype=np.int8)
    for j in (1, 2, 3):
        eps[:, j] = Y[:, pos[(0, j)]]
    for i in (1, 2, 3):
        dlt[:, i] = Y[:, pos[(i, 0)]]
    # remaining freedom: y(i,j) for i,j >= 1 must equal dlt_i + eps_j + c with eps_0 shifted by -c
    c = (Y[:, pos[(1, 2)]] - dlt[:, 1] - eps[:, 2]) % M
    eps[:, 0] = (-c) % M
    dlt[:, 1:] = (dlt[:, 1:] + c[:, None]) % M
    recon = np.stack([(dlt[:, i] + eps[:, j]) % M for (i, j) in edges], axis=1)
    potential_ok = bool(np.all(recon == Y))
    print(f'M={M}: solutions={count}, expected M^7={M**7}, all solutions = kappa + potential: {potential_ok}')
K = np.array([[0, 1, 1, 1], [1, 0, 1, -1], [1, -1, 0, 1], [1, 1, -1, 0]])
print('conference matrix K K^T =', (K @ K.T).tolist())
