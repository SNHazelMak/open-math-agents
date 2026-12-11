import numpy as np, itertools, importlib.util, sys
src = open("analysis/r4s1_cws.py").read().split("# ---------------- Check 2")[0]
exec(src)
exec(open("analysis/r4s1_cws.py").read().split("# ---------------- Check 1: binary-additive bases (pairs of qubits) ----------------")[1].split("stats = ")[0])
rng = np.random.default_rng(5)
found=0
while found<3:
    G = np.triu(rng.integers(0,2,size=(14,14)),1); G=G+G.T
    if not pair_uniform(G): continue
    found+=1
    for w in (2,3):
        subsets3 = list(itertools.combinations(range(7), w))
        # pad to 3 by duplicating is wrong; recompute with size-w subsets
        cols=[int(sum(int(G[i,j])<<i for i in range(14))) for j in range(14)]
        hit=np.zeros(1<<14,bool)
        for S in subsets3:
            q=[2*v+b for v in S for b in (0,1)]; L=len(q)
            bm=np.array([sum(((r>>i)&1)<<q[i] for i in range(L)) for r in range(1<<L)])
            for r in range(1<<L):
                ga=0
                for i in range(L):
                    if (r>>i)&1: ga^=cols[q[i]]
                hit[ga^bm]=True
        print(w, (~hit).sum())
