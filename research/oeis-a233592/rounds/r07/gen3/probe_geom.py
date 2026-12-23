"""Geometric-digit ansatz: any (i)-solution with minimal_a(n) <= 2X?"""
from fractions import Fraction as F

def chain_cond(q, digs):
    D = q * (q + 4)
    x, y = F(q, 2), F(1, 2)
    for b in reversed(digs):
        nrm = x*x - y*y*D
        ix, iy = x/nrm, -y/nrm
        x, y = b*(1+ix), b*iy
    return x, (2*x+1)**2 - 4*y*y*D

def min_a(n):
    n = abs(int(n))
    a = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            a *= p ** ((e + 1) // 2)
        p = 3 if p == 2 else p + 2
    if n > 1:
        a *= n
    return a

def main():
    hits = []
    close = []
    for b in range(1, 15):
        for r in range(1, 8):
            for L in (3, 4, 5):
                digs = [b * r ** i for i in range(L)]
                q = digs[-1] + 1
                # also try q = 2*digs[-1], 4*digs[-1]+2
                for q in (digs[-1] + 1, 2 * digs[-1], 4 * digs[-1] + 2):
                    if q <= digs[-1]:
                        continue
                    x, cond = chain_cond(q, digs)
                    if cond == 1:
                        ma = min_a(x.numerator)
                        ok = ma <= 2 * x
                        hits.append((digs, q, str(x), ma, ok))
                    elif x > 0 and abs(cond) < 5 and len(close) < 3:
                        close.append((digs, q, cond))
    print("geometric (i) hits", hits)
    print("near", close)

if __name__ == "__main__":
    main()
