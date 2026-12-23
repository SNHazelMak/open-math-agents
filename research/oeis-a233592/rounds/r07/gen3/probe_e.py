"""Backward preimage in the basis 1,e with e=(q+2)-S, e*(2q+4-e)=4.
Check that hitting (j/c)*S forces a divisibility by w."""
from fractions import Fraction as F

# element = (a, b) meaning a + b*e, with e^2 = (2q+4)*e - 4
def mul(u, v, q):
    # (a+b e)(c+d e) = ac + (ad+bc)e + bd e^2 = ac + bd*(-4) + (ad+bc+bd*(2q+4)) e
    a, b = u
    c, d = v
    return (a*c - 4*b*d, a*d + b*c + b*d*(2*q+4))

def add(u, v):
    return (u[0]+v[0], u[1]+v[1])

def scale(r, u):
    return (r*u[0], r*u[1])

def inv(u, q):
    # norm of a+be: (a+be)(a+b e') . e' = 2q+4-e, so conjugate is a + b(2q+4) - b e
    a, b = u
    # norm = a^2 + a*b*(2q+4) + b^2 * (e e') and e e' = 4? 
    # e*(2q+4-e)=4 so e * e' = 4, e'=2q+4-e
    # (a+be)(a+b e') = a^2 + ab(e+e') + b^2 e e' = a^2 + ab(2q+4) + 4 b^2
    nrm = a*a + a*b*(2*q+4) + 4*b*b
    # inverse = conjugate / norm = (a+b(2q+4) - b e)/nrm
    return ( (a + b*(2*q+4))/nrm, -b/nrm )

def preimage(y, b, q):
    # x = b(y+1)/y
    y1 = add(y, (1, 0))
    return mul(scale(b, y1), inv(y, q), q)

def alpha(q):
    # alpha = q+1 - e/2
    return (F(q+1), F(-1, 2))

def target(q, j, c):
    # (j/c) S = (j/c)(q+2 - e)
    return (F(j*(q+2), c), F(-j, c))

def show(q, digits):
    y = alpha(q)
    for b in reversed(digits):
        y = preimage(y, b, q)
    print("q", q, "digits", digits, "preimage", y)

if __name__ == "__main__":
    # good case k=2, a=1, q=4, j=1, c=4, word length 2: digits b0=1, b1=1? 
    # tail starts at index 2, pre-tail digits b0, b1 = 1, 1? For k=2, b=(1,1,2,4,4..) wait q=4, b1=1, b2=2, b3=4.
    # explicit_two: b0=m, b1=j_good=2a^2/g, q=2*b1. For k=2, g=1, b1=2, q=4. Digits 1,2,4,4.
    # Pre-tail is just b0=1 if tail starts at index 2? x2 should be alpha.
    # b0=1, b1=2, then constant 4 from index 2. So preimage digits before alpha are b1=2 then b0=1? 
    # x1 = b0 (x0 related). Let's just compute preimage of alpha under digit 2, see if we get x1, then under digit 1 get sqrt k.
    show(4, [2])
    show(4, [1, 2])
    # a non-good formal word
    show(6, [1, 1, 4])
