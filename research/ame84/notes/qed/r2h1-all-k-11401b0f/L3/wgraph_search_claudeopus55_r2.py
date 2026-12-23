"""Round-2 (claudeopus55) heuristic search over dyadic weighted-graph labels (NUMERICAL/HEURISTIC ONLY).

Labels z(x) = (M/2^mu) * sum_{p<q} Gamma_pq x_p x_q on 16 bits x_p (site s = bits 2s, 2s+1), with
Gamma_pq in Z/2^mu for p, q in different sites (same-site terms are one-site gauge and are omitted).
By the criterion (W) of proof_claudeopus55_r2.md section 3, the L2 test holds on the cut (S,T) iff
for every nonzero delta in {-1,0,1}^8 (S-bits) some coordinate of delta^T Gamma[S-bits, T-bits] is
2^{mu-1} mod 2^mu.  The defect counted here is the number of (cut, +-delta) failures (delta and
-delta identified), summed over the 35 cuts; defect 0 would be an AME(8,4) state (any hit would be
re-verified exactly by verify_wgraph_claudeopus55_r2.py before any claim is made).
Simulated annealing, fixed seeds.  Usage: python wgraph_search_claudeopus55_r2.py mu seeds steps
"""
import sys
import itertools
import numpy as np

mu, nseeds, steps = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
MOD = 2 ** mu
H = MOD // 2
SITES = range(8)
CUTS = [S for S in itertools.combinations(SITES, 4) if 0 in S]
assert len(CUTS) == 35
D = np.array([d for d in itertools.product((-1, 0, 1), repeat=8) if any(d)], dtype=np.int64)
D = D[[i for i, d in enumerate(D) if tuple(-d) > tuple(d)]]   # one of each +-pair
assert len(D) == 3280
bits = lambda S: [2 * s + a for s in S for a in (0, 1)]
CUTBITS = [(bits(S), bits([t for t in SITES if t not in S])) for S in CUTS]
PAIRS = [(p, q) for p in range(16) for q in range(p + 1, 16) if p // 2 != q // 2]
assert len(PAIRS) == 112
AFFECT = {pq: [c for c, (Sb, Tb) in enumerate(CUTBITS) if (pq[0] in Sb) != (pq[1] in Sb)] for pq in PAIRS}


def cut_defect(G, c):
    Sb, Tb = CUTBITS[c]
    C = (D @ G[np.ix_(Sb, Tb)]) % MOD
    return int((~(C == H).any(axis=1)).sum())


def all_defects(G):
    return np.array([cut_defect(G, c) for c in range(35)])


best_overall = None
for seed in range(nseeds):
    rng = np.random.default_rng(seed)
    G = np.zeros((16, 16), dtype=np.int64)
    for p, q in PAIRS:
        G[p, q] = G[q, p] = rng.integers(MOD)
    dv = all_defects(G)
    cur = int(dv.sum())
    best = (cur, G.copy(), dv.copy())
    T0 = 3.0
    for it in range(steps):
        T = T0 * (1 - it / steps) + 0.05
        p, q = PAIRS[rng.integers(len(PAIRS))]
        old = G[p, q]
        new = (old + rng.integers(1, MOD)) % MOD
        G[p, q] = G[q, p] = new
        aff = AFFECT[(p, q)]
        newd = {c: cut_defect(G, c) for c in aff}
        delta = sum(newd[c] - dv[c] for c in aff)
        if delta <= 0 or rng.random() < np.exp(-delta / T):
            for c in aff:
                dv[c] = newd[c]
            cur += delta
            if cur < best[0]:
                best = (cur, G.copy(), dv.copy())
                if cur == 0:
                    break
        else:
            G[p, q] = G[q, p] = old
    nbad = int((best[2] > 0).sum())
    print(f'mu={mu} seed={seed} steps={steps} best total defect={best[0]} failing cuts={nbad} '
          f'per-cut defects of failing cuts={sorted(int(v) for v in best[2] if v)}', flush=True)
    if best_overall is None or best[0] < best_overall[0]:
        best_overall = best
print('best total defect over seeds:', best_overall[0])
np.save(f'wgraph_best_mu{mu}_claudeopus55_r2.npy', best_overall[1])
