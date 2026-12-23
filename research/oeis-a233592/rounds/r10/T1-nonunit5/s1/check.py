"""Exact length-five, third-power certificate. Run: py -X utf8 -B check.py"""

from math import gcd

import sympy as sp


def algebra():
    z, h, x = sp.symbols("z h x")
    W = z-1
    H = z**2+2*z-1
    D = z**2+z-3
    I = 11*z+38
    N = h+2*z+7
    R = h*(5*z-4)-z**2+10
    T = h**2+2*h*z+2*h+z+3
    J = h*H+1
    U = (5*h-z-3)*H+N*(z+3)
    assert sp.expand(R-(5*z-4)*N+W*I) == 0
    assert sp.expand(T-(h-5)*N-I) == 0
    assert sp.expand(U-(5*N-I)*H-N*(z+3)) == 0
    assert sp.expand(R*H-2*N-W*U) == 0
    assert sp.rem(H, W, z) == 2 and sp.rem(D, W, z) == -1
    assert sp.rem(D, z+2, z) == -1
    assert sp.rem(J.subs(h, -z), D, z) == -z-2
    assert sp.rem(J.subs(h, -z-2), D, z) == -3*z-6
    assert sp.rem(J.subs(h, -2*z-7), I, z) == sp.Rational(844, 1331)

    A1 = 16*h**2+216*h*z+388*h-32*z**4-244*z**3-1796*z**2-2262*z+2696
    A2 = 32*h*z**2+212*h*z+230*h+16*z**2+127*z+256
    P = sp.expand((237-16*z)*T*I*H+N*(A1*T+A2*D*N))
    F0 = 60*z**4+249*z**3+197*z**2-127*z-3
    Q = sp.cancel((H**5*P+H**2*W*U**2*F0)/J)
    sp.Poly(Q, h, z, domain=sp.ZZ)
    assert sp.expand(Q*J-H**5*P-H**2*W*U**2*F0) == 0
    assert sp.expand(Q.subs(h, -2*z-7)+2*I**2*H**4*(11*z**2+30*z-15)) == 0
    assert sp.expand(Q.diff(h).subs(h, -2*z-7) -
                     2*I*H**3*(205*z**4+922*z**3+656*z**2-830*z+155)) == 0
    assert sp.Poly(P, h, z).total_degree() == 5
    assert sp.Poly(P.subs(h, z*(1+x)), z).nth(5) == (
        16*x**5+360*x**4+758*x**3-1652*x**2-3060*x-1054)
    low = sum(abs(c)*2**i for (i, j), c in sp.Poly(P, h, z).terms() if i+j < 5)
    assert low == 229679
    assert 16+360*2+758*4 < 120*32
    assert min(sp.Poly(130*(x**2+4*x+3)**2-1652*x**2-3060*x-1054, x).all_coeffs()) > 0
    assert low < 9*96000 and 131*732 < 96000
    assert 131*732*9*844**2 == 614765913408
    assert 2*(8*10**11)**4 < 10**48

    A, j, Z, n = sp.symbols("A j Z n")
    e, R, L = (A*Z-n)/j, (j*Z+2*n)/A, (A+j)/n
    f = e*R-Z**2
    assert sp.cancel(A*f-n*(2*e-Z)) == 0
    assert sp.cancel((2*A-j)*n*Z-f*A*j-2*n**2) == 0
    assert sp.cancel(n*(L*Z-1)-j*(e+Z)) == 0
    assert sp.cancel(A*(h*Z+R)-2*n-(A*h+j)*Z) == 0
    print("Algebra and inequalities: OK")


def small_box():
    total = first = second = 0
    for z in range(1001+(26-1001) % 54, 96000, 54):
        assert z % 54 == 26
        H = z*z+2*z-1
        I = 11*z+38
        D = z*z+z-3
        for h in range(z+(13-z) % 18, (142*z-1)//100+1, 18):
            assert h % 18 == 13 and z <= h and 100*h < 142*z
            total += 1
            N = h+2*z+7
            if N//gcd(N, I*H) > 9:
                continue
            first += 1
            T = (h-5)*N+I
            if D*N % T:
                continue
            second += 1
    print("Small box: total, first cut, both cuts:", total, first, second)
    assert not second


if __name__ == "__main__":
    algebra()
    small_box()
