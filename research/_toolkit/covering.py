"""Generic covering-congruence search.

Family: F(n, k) = A(n) * b**k + C(n), k >= k0 (k unbounded).
For each n, try to cover every k mod L (L from Ls) with primes q (q | b**L - 1, q < QMAX):
q covers residue r mod ord_q(b) iff A*b**r + C == 0 (mod q).
A covered n means F(n, k) has a factor q for every k (one must still check F(n,k) > q).
Multiple families per n (e.g. several j) must ALL be covered: pass fams(n) -> list of (A, C).
"""
from sympy import primerange, n_order
from math import lcm

def prime_table(b, Ls, qmax=200000, exclude=()):
    tab = {}
    for q in primerange(2, qmax):
        if b % q == 0 or q in exclude: continue
        o = n_order(b, q)
        for L in Ls:
            if L % o == 0:
                tab.setdefault(L, []).append((q, o))
    return tab

def covered(fam, b, L, qs):
    A, C = fam
    cov = bytearray(L); left = L
    for q, o in qs:
        a = A % q; c = C % q
        if a == 0:
            if c == 0:
                return True  # q divides every term (check size separately)
            continue
        # b^r == -c / a mod q
        t = (-c * pow(a, -1, q)) % q
        x = 1
        for r in range(o):
            if x == t:
                for k in range(r, L, o):
                    if not cov[k]:
                        cov[k] = 1; left -= 1
                break
            x = x * b % q
        if left == 0:
            return True
    return False

def search(fams, b, ns, Ls, qmax=200000, report=print, exclude=()):
    tab = prime_table(b, Ls, qmax, exclude)
    hits = []
    for n in ns:
        F = fams(n)
        for L in Ls:
            if all(covered(f, b, L, tab.get(L, [])) for f in F):
                hits.append((n, L)); report(n, L); break
    return hits

