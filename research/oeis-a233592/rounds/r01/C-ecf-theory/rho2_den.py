"""Reduced denominator of the depth-2 rho=2 candidate U = z(q+z)/(q(q+4)-z^2)."""
from math import gcd
import sys

def scan(qmax):
    best = None
    hits = []
    den_hist = {}
    for q in range(1, qmax+1):
        # z = 2t-q, t=q//2+1 .. q-1, z and q same parity, z>=1, z<=q-2
        z = 1 if q % 2 else 2
        while z <= q-2:
            den = q*(q+4) - z*z
            num = z*(q+z)
            g = gcd(num, den)
            rd = den // g
            den_hist[rd] = den_hist.get(rd, 0) + 1
            if rd == 1:
                hits.append((q, z, num//g))
            if best is None or rd < best[0]:
                best = (rd, q, z)
            z += 2
    print("min reduced den", best)
    print("hits den=1", len(hits))
    print("sample hits", hits[:10])
    small = sorted(den_hist.items())[:15]
    print("smallest dens", small)
    print("distinct dens", len(den_hist))

if __name__ == "__main__":
    scan(int(sys.argv[1]) if len(sys.argv)>1 else 2000)
