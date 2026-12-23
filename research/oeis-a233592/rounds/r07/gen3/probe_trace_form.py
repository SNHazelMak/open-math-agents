"""Closed form of the trace defect A+B(q+2) for length 3."""
from fractions import Fraction as F

def mul(u, v, q):
    a, b = u
    c, d = v
    return (a*c - 4*b*d, a*d + b*c + b*d*(2*q+4))

def inv(u, q):
    a, b = u
    nrm = a*a + a*b*(2*q+4) + 4*b*b
    return ((a + b*(2*q+4))/nrm, -b/nrm)

def preimage(y, b, q):
    y1 = (y[0]+1, y[1])
    return mul((F(b), F(0)), mul(y1, inv(y, q), q), q)

def defect(q, digits):
    y = (F(q+1), F(-1, 2))
    for b in reversed(digits):
        y = preimage(y, b, q)
    A, B = y
    return A + B*(q+2), A, B

for q in (6, 10, 12):
    for digs in ([1, 1, 1], [1, 1, 2], [1, 2, 2], [2, 2, 2], [1, 2, 4]):
        d, A, B = defect(q, digs)
        print(q, digs, "defect", d, "A", A, "B", B)
