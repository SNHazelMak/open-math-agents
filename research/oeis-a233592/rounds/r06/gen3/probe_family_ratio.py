"""a_min/(2X) along the all-ones prefix families."""
from fractions import Fraction as F

def amin(n):
    n = abs(int(n))
    a, p, m = 1, 2, n
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            a *= p ** ((e + 1) // 2)
        p += 1 if p == 2 else 2
    if m > 1:
        a *= m
    return a

def x_of(q, digs):
    D = q * (q + 4)
    u, v = F(q, 2), F(1, 2)
    for b in reversed(digs):
        nrm = u*u - v*v*D
        iu, iv = u/nrm, -v/nrm
        u, v = b*(1+iu), b*iv
    return u

# families from the dossier: (1,m,4m) q=4m+2; (1,1,m,12m) q=12m+6; (1,1,1,m,30m) q=30m+18
families = []
for m in (1, 2, 3, 5):
    families.append((4*m+2, [1, m, 4*m]))
    families.append((12*m+6, [1, 1, m, 12*m]))
    families.append((30*m+18, [1, 1, 1, m, 30*m]))
    families.append((56*m+42, [1, 1, 1, 1, m, 56*m]))  # guess next coeff 7*8=56? 

for q, digs in families:
    # verify (i)
    D = q*(q+4)
    u = x_of(q, digs)
    # recompute y too
    uu, vv = F(q, 2), F(1, 2)
    for b in reversed(digs):
        nrm = uu*uu - vv*vv*D
        iu, iv = uu/nrm, -vv/nrm
        uu, vv = b*(1+iu), b*iv
    ok = (2*uu+1)**2 - 4*vv*vv*D == 1
    if not ok or uu <= 0:
        print("not (i)", q, digs, ok, uu)
        continue
    am = amin(uu.numerator)
    ratio = F(am) / (2*uu)
    print(q, digs, "X", uu, "ratio", float(ratio), "below1" if ratio < 1 else "")
