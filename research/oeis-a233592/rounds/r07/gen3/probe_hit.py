from fractions import Fraction as F
from math import isqrt

def mul(u, v, q):
    a, b = u
    c, d = v
    return (a*c - 4*b*d, a*d + b*c + b*d*(2*q+4))

def inv(u, q):
    a, b = u
    nrm = a*a + a*b*(2*q+4) + 4*b*b
    return ((a + b*(2*q+4))/nrm, -b/nrm)

def preimage_all(q, digits):
    y = (F(q+1), F(-1, 2))
    ys = [y]
    for b in reversed(digits):
        y1 = (y[0]+1, y[1])
        y = mul((F(b), F(0)), mul(y1, inv(y, q), q), q)
        ys.append(y)
    return ys

q = 6
digits = [1, 1, 1, 4]
ys = preimage_all(q, digits)
print("final", ys[-1], "defect", ys[-1][0] + ys[-1][1]*(q+2))
# x0 = A + B e, e = q+2 - S, S=sqrt(q(q+4))
# x0 = A + B(q+2) - B S = defect - B S
A, B = ys[-1]
print("x0 =", A + B*(q+2), "-", B, "* S")
# if defect 0, x0 = -B * S
lam = -B
print("lambda", lam)
# k = lambda^2 * q(q+4)
k = lam * lam * q * (q+4)
print("k", k)
# check floors by going forward from x0 = lam * S
# S = sqrt(60), x0 = lam * sqrt(60)
