# Numerics for rounds/r01/h1-structural.md (run: python h1_numerics.py; < 3 minutes)
import numpy as np
from sympy import prime, primerange
A = {3:2,4:4,5:10,6:24,7:31,8:42,9:60,10:74,11:94,12:117,13:148,14:173,15:213,16:236,17:275,18:316,19:364,20:409,21:436}

def maxgap_cyclic(mask):
    idx = np.nonzero(mask)[0]
    d = np.diff(np.concatenate([idx, [idx[0]+len(mask)]]))
    return int(d.max())-1

def g_self(m):
    # largest h-1 such that every k in [1,h-1] has 6k-1 or 6h-(6k-1) with a prime factor in 5..p_m
    ps = list(primerange(5, prime(m)+1)); best = 0
    for h in range(1, A[m]+2):
        ok = True
        for k in range(1, h):
            u, v = 6*k-1, 6*h-6*k+1
            if not any(u % r == 0 or v % r == 0 for r in ps): ok = False; break
        if ok: best = h-1
    return best

def sigma_and_check(m):
    ps = list(primerange(5, prime(m)+1)); P = int(np.prod(ps))
    k = np.arange(P, dtype=np.int64); C = np.zeros(P, bool)
    for r in ps: C |= ((6*k-1) % r == 0)
    T = ~C; sig = 0
    for L in range(1, A[m]+1):
        if maxgap_cyclic(T & np.roll(T, L+1)) >= L: sig = L
    full = None
    if P < 10**5:
        full = max(maxgap_cyclic(T & np.roll(T, s)) for s in range(P))
    return sig, full

for m in range(3, 22):
    sig, full = sigma_and_check(m) if m <= 9 else (None, None)
    print(m, prime(m), 'a', A[m], 'g_self', g_self(m), 'sigma', sig, 'max_s gap(E_s)', full, flush=True)
