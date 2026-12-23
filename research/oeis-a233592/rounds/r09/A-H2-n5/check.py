"""Exact checks of the report. Run with py -X utf8 -B check.py."""
from math import gcd, isqrt

import sympy as sp


def eq(left, right):
    assert sp.cancel(left - right) == 0


def identities():
    A, B, C, D, t, q = sp.symbols("A B C D t q")
    P, R = A*D-B*C, A*D+B*C
    Z = 2*B*D
    eq(R*t*(R*t-q*Z)-(P*t)**2-q*Z**2,
       -Z*(q*(R*t+Z)-2*A*C*t**2))
    alpha = sp.symbols("alpha")
    x, y = t*alpha/q, t*(q-alpha)/q
    trace = (A*x+B)*(C*y+D)+(A*y+B)*(C*x+D)
    eq(trace, R*t+Z-2*A*C*t**2/q -
       2*A*C*t**2*(alpha**2-q*alpha-q)/q**2)
    eq(2*C*(A*x+B)*(A*y+B)-A*trace, -P*(A*t+2*B))
    eq(2*A*(C*x+D)*(C*y+D)-C*trace, P*(C*t+2*D))
    E = sp.symbols("E")
    Q = E+1/E
    eq(((E**3-1)/(E**3+1))**2, (Q-2)*(Q+1)**2/((Q+2)*(Q-1)**2))
    a, z, h, m, b, r, s, u = sp.symbols("a z h m b r s u")
    for F in (0, 1):
        G = 1+F*z
        H = z**2+2*z-1
        W = sp.cancel((z**2-1)/G)
        D = sp.cancel((z**3+2*z**2-2*z-2-F)/G)
        K = h*W+sp.cancel((z+F)/G)
        X = z*K-W
        J, Y = h*H+z+2+F, h*z*H+G
        t, q = h*W*H, h*W*H+z-1
        Q = q+2
        l = m+1
        U = K*Y/2
        v = m*D*X/(K*l)
        V = v*l+m
        T = v*U+m*(U+1)/l
        eq(t, h*(D*z+1))
        eq(X*J, K*Y+2)
        eq(H*K, J*W+2)
        eq(H*K, q+3+D)
        eq(H*X, z*(q+4)-z-1)
        eq(K*V, m*W*(Q+1))
        eq(2*l*T, m*H*X*(Q-1))
        eq((T*(Q+1)/(V*(Q-1)))**2*q/(q+4)/(K*u/(2*b))**2,
           (X/l)**2*b**2*H**2*q/(u**2*W**2*(q+4)))
        if F == 0:
            eq(X, h*z*(z**2-1)+1)
        else:
            y, M = sp.symbols("y M")
            T = (z+h)*(z+h+2)-D
            eq(T, h*h+2*h*z+2*h+z+3)
            eq(((T-4*D)*K+(z*z-h-5)*D).subs(h, z+y),
               (z-1)*y**3+(5*z*z-3*z-1)*y**2+
               (3*z**3-3*z*z+17*z-10)*y+6*z*z-18*z+30)
            eq((h+2*z+M+2)*h-(M*h-z-3), T)
            eq((M*h-z-3)*W+h+2*z+M+2, h*(M*W+1)-z*z+M+5)
            N = h+2*z+7
            R = h*(5*z-4)-z*z+10
            Ustar = (5*h-z-3)*H+N*(z+3)
            eq(Ustar*W, R*H-2*N)
            eq(J*N-T*H, Ustar)
            eq((R*J-2*T)*W, K*(R*H-2*N))
            eq(b*(r*J-2*s)*W, K*(b*r*H-2*b*(r+s*W)/K))
            eq(R.subs(z, -1), -9*(h-1))
            eq(X.subs(z, -1), 2*h+1)
            eq((q+4).subs(z, -1), 4*h+2)
            eq(T.subs(z, -1), h*h+2)
            eq(R*H/(2*N), R*J/(2*T)*(1-Ustar/(J*N)))
    Qsym, csym, usym = sp.symbols("Q c u")
    eq((Qsym**3-3*Qsym)**2-usym*csym**2*(Qsym**2-1)**2-4,
       (Qsym**2-1)**2*(Qsym**2-usym*csym**2-4))
    A, j, e, n, Z = sp.symbols("A j e n Z")
    eq(b*(A*Z)**2+n*A*(j*Z+2*n)-n*n*(b+j+2*A),
       (A*Z-n)*(A*Z*b+n*b+n*j))
    eq(((A*Z-n)*(A*Z*b+n*b+n*j)).subs(Z, (e*u+n)/A),
       e*e*u*u*b+n*e*u*(2*b+j))
    eq((A*(j*Z+2*n)).subs(Z, (e*u+n)/A), j*e*u+n*(j+2*A))
    eq((5*A-j)*j**2-2*A**2*(A+j),
       (j-A)*(4*A*j+2*A**2-j**2))
    print("Symbolic identities: OK")


def inequalities():
    counts = [0, 0, 0]
    for z in range(1001, 2001):
        W, D, H = z-1, z*z+z-3, z*z+2*z-1
        for h in range(z, isqrt(2*D)+1):
            K = h*W+1
            J, X = h*H+z+3, h*z*W+1
            T, R = h*h+2*h*z+2*h+z+3, h*(5*z-4)-z*z+10
            N = h+2*z+7
            Ustar = J*N-T*H
            assert 50*h < 71*z and X < J
            assert (T-4*D)*K+(z*z-h-5)*D > 0
            assert 71*T+50*(z*z-h-5) < 300*K
            assert 0 < 500*Ustar < J*N
            assert z**4 < h*W*H+z-1 < 2*z**4
            if z % 2:
                assert (R-T) % 2
                counts[0] += 1
            elif h % 2 == 0:
                assert X*J % 2
                counts[1] += 1
            else:
                assert (h*W*H+z-1) % 2 == 0
                counts[2] += 1
    print("Large-box parity counts:", counts)
    count = 0
    for z in range(162):
        for h in range(162):
            W, H = z-1, z*z+2*z-1
            X, q = h*z*W+1, h*W*H+z-1
            T, R = h*h+2*h*z+2*h+z+3, h*(5*z-4)-z*z+10
            assert 27 % gcd(gcd(X, q+4), R) == 0
            if z % 2 or not h % 2 or X % 3 or (q+4) % 9:
                continue
            if R % (3*gcd(9, T)):
                continue
            assert z % 54 == 26 and h % 18 == 13 and q % 18 == 14
            count += 1
    print("Residues surviving mod 162:", count)
    assert all(value % 27 == 0 for value in (
        13*26*25+1, 13*(5*26-4)-26**2+10, 13*25*(26**2+52-1)+29))


def second_power(limit):
    for n in (1, 2):
        counts = [0, 0, 0]
        for A in range(1, limit+1):
            for j in range(1, 2*A):
                L, rem = divmod(j+A, n)
                if rem or L <= A or gcd(A, L) != 1:
                    continue
                for u in range(j, 2*A):
                    # e | n(b+j+2A), and Z/e > u/A.
                    bmax = (2*A*A*(A+j)-1)//(u*u)
                    g = gcd(j*u, A*A)
                    rhs = -n*(j+2*A)
                    if rhs % g:
                        continue
                    period = A*A//g
                    first = (pow(j*u//g, -1, period)*(rhs//g)-1) % period+1
                    for e in range(first, n*(bmax+j+2*A)+1, period):
                        assert e < (2*A**3+2*A*A+4*A if n == 1 else 14*A)
                        a, m = e*A, e*L-1
                        if a < 2 or a >= m:
                            continue
                        Z, rem = divmod(e*u+n, A)
                        if rem or L*Z*Z >= 2*e*e*L+2*e:
                            continue
                        v, rem = divmod(m*u, j)
                        if rem:
                            continue
                        R, rem = divmod(j*Z+2*n, A)
                        if rem:
                            continue
                        counts[0] += 1
                        step = e//gcd(e, n)
                        for b in range((-j-2*A-1) % step+1, bmax+1, step):
                            h, rem = divmod(b*Z, n)
                            if rem:
                                continue
                            inc, rem = divmod(b*Z*Z+n*R, 2*n*e)
                            p = inc-1
                            if rem or not a < p <= m:
                                continue
                            assert 2*n*e*A*A*inc == e*e*u*u*b+n*e*u*(2*b+j)+n*n*(b+j+2*A)
                            d, rem = divmod(h*v*e, Z*m)
                            if rem or d < v:
                                continue
                            counts[1] += 1
                            N = a*inc-n
                            if (N*N*(L*Z-1)+2*N*j*Z) % (p*p*(L*Z-1)) == 0:
                                counts[2] += 1
        print("Second power A <=", limit, "offset", n, "counts", counts)
        assert counts[-1] == 0


def box():
    count = [0, 0]
    survivors = []
    for F in (0, 1):
        for z in range(2, 101):
            G, H = 1+F*z, z*z+2*z-1
            W = (z*z-1)//G
            D = (z**3+2*z*z-2*z-2-F)//G
            for h in range(1, isqrt(2*D+5//z)+1):
                if h*h*z >= 2*D*z+5 or (z >= 4 and h < z):
                    continue
                if F == 0 and (h % 2 or z % 2):
                    continue
                K = h*W+(z+F)//G
                X, J, Y = z*K-W, h*H+z+2+F, h*z*H+G
                t = h*W*H
                q = t+z-1
                assert K*H == J*W+2 == q+3+D
                assert H*X == z*(q+4)-z-1
                assert X*J == K*Y+2 and t == h*(D*z+1)
                b = gcd(K, D)
                B = K//b
                count[F] += 1
                # Enumerate m directly: B|m, 0 < m <= v < Dz.
                for m in range(B, D*z, B):
                    l = m+1
                    inc, rem = divmod(X*J, 2*l)
                    p = inc-1
                    if rem or not 3 <= p <= m:
                        continue
                    v, rem = divmod(m*D*X, K*l)
                    if rem or not m <= v <= h*D:
                        continue
                    u, rem = divmod(2*p, B)
                    assert not rem
                    r, s = X//gcd(X, l), l//gcd(X, l)
                    assert J % s == 0 and D % (s*b) == 0
                    assert gcd(s, q*b*H*r) == gcd(q+4, b) == 1
                    assert (r+s*W) % B == 0 and (z+h+2) % b == 0
                    assert (r+s*W)*(z+h+2) > s*K
                    A, A1, C, C1 = 1, 0, 0, 1
                    for digit in (1, p, m, v, h*D):
                        A, A1, C, C1 = A*digit+A1, A*digit, C*digit+C1, C*digit
                    assert q*((A*C1+C*A1)*t+2*A1*C1) == 2*A*C*t*t
                    top = r*r*b*b*H*H*q
                    bottom = s*s*u*u*W*W*(q+4)
                    assert A*(A*t+2*A1)*bottom == C*(C*t+2*C1)*top
                    for a in range(1, p+1):
                        assert a*a*top % bottom
                    survivors.append((F, z, h, p, m, v, h*D, t, q))
    print("Shape counts:", count, "ordered:", survivors)
    assert survivors == [(0, 2, 2, 8, 12, 15, 20, 42, 43)]


if __name__ == "__main__":
    identities()
    box()
    inequalities()
    second_power(100)
