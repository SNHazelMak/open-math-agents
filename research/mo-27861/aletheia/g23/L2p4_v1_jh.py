# Test of the Section-2 consequence: rank U = h  ==>  j = dim H^2(W,L) = h.
import sys, random, numpy as np
sys.path.insert(0, '.')
import L2p4_v1_lemma as m

def h2(mats, mul, p):
    Z = m.cocycles(mats, mul, p, 0)  # normalized cocycles
    n = len(mats); d = mats[0].shape[0]
    # normalized coboundaries: delta f with f(e)=0
    B = m.coboundary_matrix(mats, mul, p)
    rows = [B[z * d + i] for z in range(1, n) for i in range(d)]  # index 0 is identity element
    return len(Z) - m.rref_rank(np.array(rows), p)

rng = random.Random(11); random.seed(11)
cnt = 0; checked = 0
for name, (p, (els, mul)) in m.groups().items():
    n = len(els)
    triv = [np.eye(1, dtype=np.int64)] * n
    Zk = m.cocycles(triv, mul, p, 0)
    for t in range(25):
        L = m.random_module(els, mul, p, rng)
        if L is None or L[0].shape[0] == 0 or L[0].shape[0] > 6: continue
        if rng.random() < 0.4:
            L = m.direct_sum([L] + [[np.eye(1, dtype=np.int64)] * n] * rng.choice([1, 2]))
        S = m.fixed(L, p); h = m.h1(L, mul, p)
        for _ in range(3):
            beta = m.rand_comb(Zk, p).reshape(n, n)
            ru = m.rank_U(L, mul, p, beta, S)
            cnt += 1
            if ru == h and h > 0:
                j = h2(L, mul, p); checked += 1
                if j != h: print("VIOLATION j=h", name, L[0].shape[0], h, j); sys.exit(1)
    print(name, cnt, checked, flush=True)
print("J=H TEST PASS", cnt, checked)
