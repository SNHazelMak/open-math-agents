# Extension-based test of (4): M = L (+) k twisted by a non-coboundary g in Z^1(W,L).
import sys, random, numpy as np
sys.path.insert(0, '.')
import L2p4_v1_lemma as m

def z1_basis(mats, mul, p):
    n = len(mats); d = mats[0].shape[0]; rows = []
    for x in range(n):
        for y in range(n):
            R = np.zeros((d, n * d), dtype=np.int64)
            R[:, mul[x][y] * d:(mul[x][y] + 1) * d] += np.eye(d, dtype=np.int64)
            R[:, x * d:(x + 1) * d] -= np.eye(d, dtype=np.int64)
            R[:, y * d:(y + 1) * d] -= mats[x]
            rows.append(R % p)
    return m.nullspace(np.concatenate(rows), p)

def main(trials, seed=7):
    rng = random.Random(seed); random.seed(seed)
    hist = {}; tot = 0
    for name, (p, (els, mul)) in m.groups().items():
        n = len(els)
        for t in range(trials):
            L = m.random_module(els, mul, p, rng)
            if L is None or L[0].shape[0] == 0 or L[0].shape[0] > 6: continue
            if rng.random() < 0.4:  # add trivial summands to raise r and h
                k = rng.choice([1, 2])
                L = m.direct_sum([L] + [[np.eye(1, dtype=np.int64)] * n] * k)
            d = L[0].shape[0]
            Z1 = z1_basis(L, mul, p)
            S = m.fixed(L, p)
            h = m.h1(L, mul, p)
            if h == 0: continue
            # random cocycle not a coboundary
            for _ in range(20):
                g = m.rand_comb(Z1, p).reshape(n, d)
                # coboundary test: exists u with g(x) = xu - u
                B = np.concatenate([((L[x] - np.eye(d, dtype=np.int64)) % p) for x in range(n)], axis=0)
                if m.rref_rank(np.concatenate([B, g.reshape(-1, 1)], axis=1), p) > m.rref_rank(B, p): break
            else:
                continue
            M = []
            for x in range(n):
                A = np.zeros((d + 1, d + 1), dtype=np.int64)
                A[:d, :d] = L[x]; A[:d, d] = g[x]; A[d, d] = 1
                M.append(A)
            if len(m.fixed(M, p)) != len(S): print("BAD M^W"); sys.exit(1)
            Zm = m.cocycles(M, mul, p, 0)
            for _ in range(4):
                alpha = m.rand_comb(Zm, p)
                if alpha is None: break
                beta = alpha.reshape(n, n, d + 1)[:, :, d] % p
                ru = m.rank_U(L, mul, p, beta, S)
                tot += 1; hist[(h, ru)] = hist.get((h, ru), 0) + 1
                if ru > h - 1:
                    print("VIOLATION (4)", name, d, h, ru); sys.exit(1)
        print(name, tot, flush=True)
    print("hist (h,rankU):", sorted(hist.items()))
    print("EXT TEST (4) PASS")

main(int(sys.argv[1]) if len(sys.argv) > 1 else 15)
