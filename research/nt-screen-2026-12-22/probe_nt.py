import sys, time, math
try:
    import gmpy2
    from gmpy2 import is_prime as isp
except ImportError:
    gmpy2 = None
    from sympy import isprime as isp
from sympy import primerange, factorint, divisor_sigma, totient

which = sys.argv[1]
t0 = time.time()

if which == "131973":  # p | sum_{k<p} k^k iff p in {17,19}
    lim = int(sys.argv[2])
    hits = []
    for p in primerange(2, lim):
        s = 0
        for k in range(1, p):
            s += pow(k, k, p)
        if s % p == 0:
            hits.append(p)
            print("hit", p, flush=True)
    print("done", lim, hits, time.time() - t0)

elif which == "490792":  # n^6+6^n composite; look for n with no small factor
    lim = int(sys.argv[2])
    small = list(primerange(2, 2000))
    for n in range(2, lim):
        if n % 2 == 0 or n % 3 == 0:
            continue
        v = None
        for q in small:
            if (pow(n, 6, q) + pow(6, n, q)) % q == 0:
                v = q
                break
        if v is None:
            N = n ** 6 + 6 ** n
            print("n", n, "no factor <2000; prp=", isp(N), flush=True)
    print("done", time.time() - t0)

elif which == "3897185":  # (n-1)^n + n composite for n>=4
    lim = int(sys.argv[2])
    for n in range(4, lim):
        N = (n - 1) ** n + n
        if isp(N):
            print("PRP n=", n, "digits", len(str(N)), flush=True)
    print("done", time.time() - t0)

elif which == "65487":  # sigma(2z-1)=3z -> z even
    lim = int(sys.argv[2])
    import numpy as np
    M = 2 * lim
    sig = np.ones(M + 1, dtype=np.int64)
    for d in range(2, M + 1):
        sig[d::d] += d
    sig[0] = 0
    for z in range(1, lim + 1):
        if sig[2 * z - 1] == 3 * z:
            print("z", z, "m", 2 * z - 1, "even" if z % 2 == 0 else "ODD!", flush=True)
    print("done", time.time() - t0)

elif which == "146589":  # n phi(n) = 2 mod sigma(n) -> prime, n>9
    lim = int(sys.argv[2])
    import numpy as np
    sig = np.ones(lim + 1, dtype=np.int64)
    for d in range(2, lim + 1):
        sig[d::d] += d
    phi = np.arange(lim + 1, dtype=np.int64)
    for p in range(2, lim + 1):
        if phi[p] == p:
            phi[p::p] -= phi[p::p] // p
    n = np.arange(lim + 1, dtype=object)
    for k in range(10, lim + 1):
        s = int(sig[k])
        if (k % s) * (int(phi[k]) % s) % s == 2 % s and not isp(k):
            print("counterexample", k, flush=True)
    print("done", time.time() - t0)
