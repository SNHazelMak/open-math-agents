"""Exact counterexamples to the terminal-only rigidity squeeze."""
from fractions import Fraction as F
from math import gcd


def check(word, t, q, square):
    assert 1 < word[0] and list(word) == sorted(word) and word[-1] <= t < q
    assert ((q + 4) // gcd(q, 4)) % (square * square) == 0
    a, s = word[0], word[-1]
    A, B, C, D = 1, 0, 0, 1
    for b in word[:-1]:
        A, B, C, D = A*b+B, A*b, C*b+D, C*b
    pi = abs(A*D-B*C)
    x, N = F(A*D+B*C, pi), F(2*A*C, pi)
    A, B, C, D = A*s+B, A*s, C*s+D, C*s
    delta = abs(A*D-B*C)
    E, G, H = A*D+B*C, 2*B*D, 2*A*C
    W = E*t+G
    assert q*W == H*t*t and H*G*G % W == 0
    X, y = x+N*s, N*s/t
    assert X == F(E, delta) and y == F(G, delta*t)
    p, b = y.denominator, y.numerator
    L = p*X
    R = L-q*b
    assert L.denominator == 1 and R == p*x-(q-t)*b
    assert R*R-p*p == q*b*(b-R)
    assert q % (p*p) == 0
    z, r = q//(p*p), R/p
    assert X*X == 1+b*z*(p*X+b) and r*r-1 == b*z*(b-p*r)
    assert (x-r) % b == 0
    k = F(A*(A*t+2*B), C*(C*t+2*D))
    assert k.denominator > 1 and a*a < k < a*a+2*a
    if len(word) == 5:
        assert y == q+2 and r == q+1 and x+1 == (q-t+1)*(q+2)
        assert X == q*q+3*q+1 and k == F(351, 11)
        assert a*(word[1]+1)-1 == 39
        assert (a*(word[1]+1)-1)**2*(q+4) == k*word[1]**2*q
        assert 1 < r < b and b+r <= x and N*s < p*r*r
    else:
        assert y == r == p == b == 1 and t*delta == G and q*(E+delta) == H*t
        assert k == F(17564093981002727825544, 304898261778564073477)
    print(word, 't Q x N X y r k:', t, q, x, N, X, y, r, k)


def polynomial_certificates():
    from sympy import symbols, expand
    x, J, B, z, q = symbols('x J B z q')
    C, W = J*z+J**2-B-1, (z+J)**2-(B+1)**2
    K = (x-1)*(z-J*B)-(z-J)*C
    assert expand(K.subs(x, (q+2)*J-B) + J*((q+2)*J*B-J**2-B**2-q*z+(z-1)**2)) == 0
    factor = B*J-B*x*z-J**3+J*x**2-J*x+J*z**2+J+x**2*z-2*x*z
    assert expand((x-J*z)*W*(x-1)**2-C*((B+1)*(x-1)-C)*((x-1)**2-(J-z)**2)-K*factor) == 0
    print('C3 polynomial identities OK')


check((5, 7, 9, 9, 10), 132, 143, 7)
check((7, 11, 12, 17, 52, 466, 949, 960), 146221250990080, 146373404799704, 3)
polynomial_certificates()
