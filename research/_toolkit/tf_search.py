"""Trial-factor search for N = (2^p + 1)/3 (Wagstaff) or 2^p - 1 (Mersenne).
Candidates q = 2*k*p + 1. Wagstaff: need 2^p = -1 (mod q). Mersenne: 2^p = 1 (mod q).
Usage: python tf_search.py wagstaff|mersenne p kmin kmax nproc outfile
"""
import sys, time, numpy as np
from multiprocessing import Pool
import gmpy2

MODE, P = sys.argv[1], int(sys.argv[2])
KMIN, KMAX, NPROC, OUT = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
BLOCK = 4_000_000
SMALL = [int(x) for x in gmpy2.xmpz(0).__class__.__mro__ and []]  # placeholder
def small_primes(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]
SP = [int(x) for x in small_primes(20000) if x > 2]
TWO_P = 2 * P

def work(k0):
    k1 = min(k0 + BLOCK, KMAX)
    n = k1 - k0
    keep = np.ones(n, dtype=bool)
    ks = np.arange(k0, k1, dtype=np.uint64)
    q8 = (2 * (ks % 4) * (P % 8) + 1) % 8
    if MODE == "wagstaff":
        # k even <=> q = +-1 mod 8
        even = (ks % 2 == 0)
        qpm1 = (q8 == 1) | (q8 == 7)
        keep &= (even == qpm1)
    else:
        keep &= (q8 == 1) | (q8 == 7)
    for l in SP:
        if l == P: continue
        inv = pow(TWO_P % l, -1, l)
        r = (-inv) % l  # k = r mod l gives l | q
        start = (r - k0) % l
        keep[start::l] = False
    found = []
    target = None
    for idx in np.nonzero(keep)[0]:
        k = k0 + int(idx)
        q = TWO_P * k + 1
        v = gmpy2.powmod(2, P, q)
        if (MODE == "wagstaff" and v == q - 1) or (MODE == "mersenne" and v == 1):
            found.append(q)
    return k0, k1, found

if __name__ == "__main__":
    t0 = time.time()
    starts = list(range(KMIN, KMAX, BLOCK))
    with Pool(NPROC) as pool, open(OUT, "a") as f:
        done = 0
        for k0, k1, found in pool.imap_unordered(work, starts, chunksize=1):
            done += 1
            for q in found:
                f.write(f"FACTOR q={q} k={(q-1)//TWO_P}\n"); f.flush()
                print("FACTOR", q, flush=True)
            if done % 50 == 0:
                f.write(f"progress {done}/{len(starts)} blocks, t={time.time()-t0:.0f}s\n"); f.flush()
        f.write(f"done k in [{KMIN},{KMAX}) t={time.time()-t0:.0f}s\n")
