"""Search for counterexamples to the report's conjecture C7 (even L):
R <= b1 and m0(part of den rho coprime to 2p) <= b1.
Prefixes b_1..b_{L-2} <= B with R = gam/gcd(gam,p) <= b1, then last digit b_{L-1} in [b_{L-2}, Blast].
Distinguished conditions as in audit.py (exact integers). Also reports (ii)-hits.
Usage: py -X utf8 c7_search.py L B Blast
"""
import sys
from math import gcd
from fractions import Fraction as Fr
from audit import conts, m0, word_data


def strip(n, primes):
    for l in primes:
        while n % l == 0:
            n //= l
    return n


def pfactors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def main(L, B, Blast):
    npref = nwords = nfail = 0
    def rec(pre):
        nonlocal npref, nwords, nfail
        if len(pre) == L - 2:
            al, ga = conts(list(pre) + [1])
            gm = ga[L - 1]
            p = 1
            for x in pre:
                p *= x
            R = gm // gcd(gm, p)
            b1 = pre[0]
            if R > b1:
                return
            npref += 1
            ps = [2] + pfactors(p)
            for last in range(pre[-1], Blast + 1):
                w = tuple(pre) + (last,)
                d = word_data(w)
                if d is None:
                    continue
                nwords += 1
                den = d['den']
                new = strip(den, ps)
                if new <= b1 * b1 and m0(new) <= b1:
                    nfail += 1
                    if nfail <= 25:
                        print("C7FAIL", w, "q", d['q'], "R", R, "den", den, "m0(den)", m0(den))
                if m0(den) <= b1:
                    print("(ii)-HIT", w, d['q'], den)
            return
        lo = pre[-1] if pre else 1
        for x in range(lo, B + 1):
            rec(pre + [x])
    rec([])
    print(f"L={L} B={B} Blast={Blast} prefixes with R<=b1: {npref}, distinguished words: {nwords}, C7 failures: {nfail}")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
