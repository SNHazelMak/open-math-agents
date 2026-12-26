"""Independent referee checks for C-rigidity-R3.  py -X utf8 ref_check.py"""
from math import gcd, isqrt
from fractions import Fraction as Fr
import sympy as sp
import sys

# ---------- (1) symbolic identities used in C3/C4/C5/C7 (re-derived independently) ----------
def symbolic():
    m, g, A, B, C, E, X, Y, z, t, q, H, h, R, y, x, u, c, ell, j, s = sp.symbols(
        'm g A B C E X Y z t q H h R y x u c ell j s')
    F = lambda a, b: g*a**2 - 2*m**2*a*b - m**2*b**2
    k = m**2 + g
    # F(x1,1)=0 with sqrt k = m + m/x1
    sk = sp.symbols('sk')
    x1 = m/(sk - m)
    assert sp.simplify((F(x1, 1)).subs(sk, sp.sqrt(k))) == 0
    # pair matrix
    Mb = sp.Matrix([[B, B], [1, 0]])
    assert (Mb**2 - B*sp.Matrix([[B+1, B], [1, 1]])).expand() == sp.zeros(2)
    # discriminant of F o U
    P = sp.Poly(sp.expand(F(A*X+B*Y, C*X+E*Y)), X, Y)
    a2, a1, a0 = P.coeff_monomial(X**2), P.coeff_monomial(X*Y), P.coeff_monomial(Y**2)
    assert sp.expand(a1**2 - 4*a2*a0 - 4*m**2*k*(A*E-B*C)**2) == 0
    # alpha: x_{n-1} = t*alpha/q, z^2 = t z + t^2/q
    al = (q + sp.sqrt(q**2+4*q))/2
    zz = t*al/q
    assert sp.simplify(sp.expand(zz**2 - t*zz - t**2/q)) == 0
    assert sp.simplify(t + t/al - zz) == 0
    # conjugate of alpha is -q/alpha
    assert sp.simplify((q - sp.sqrt(q**2+4*q))/2 + q/al) == 0
    # C3 R-substitutions with q = H h^2
    qq = H*h**2; RR = H*h - 1; tt = qq - h
    assert sp.expand(tt - h*RR) == 0
    assert sp.expand(H*tt - RR*(RR+1)) == 0
    assert sp.simplify(H*tt**2/qq - RR**2) == 0
    # C4
    K = R*(R+1); PP = K + 2*H; W = 2*m**2 + g
    assert sp.expand(PP**2 - (K**2 + 4*H*R**2) - 4*H*(R+H)) == 0
    assert sp.expand(W**2 - 4*m**2*k - g**2) == 0
    # C5 e=+1 identity
    lhs = (c*x - u)*(c*x + 4*y - u) - c**2*x**2
    assert sp.expand(lhs - (2*c*x*(2*y-u) - u*(4*y-u))) == 0
    # C7: qL = H h^2
    L = H*q - 2*H*t + H*t**2/q
    assert sp.simplify(q*L - H*(q-t)**2) == 0
    print("symbolic identities OK")

# ---------- (2) C2 premise: b1 = m  =>  g = 2m, exact orbit ----------
def blazys_digits(k, n):
    # x = (p + sqrt k)/r form, exact via integer floor
    m = isqrt(k)
    # represent x = (P + Q sqrt k)/Rd with rationals
    P, Q, Rd = Fr(0), Fr(1), Fr(1)
    ds = []
    for _ in range(n):
        # floor of (P + Q sqrt k)/Rd with Q>0? use high-precision integer method
        val = P/Rd; coef = Q/Rd
        # floor(val + coef*sqrt k)
        num = coef*coef*k
        # compute floor via binary search on integer f: f <= val + coef sqrt k
        lo, hi = 0, 10**9
        def le(f):
            d = f - val  # need d <= coef*sqrt(k)
            if coef > 0:
                return d <= 0 or d*d <= num
            else:
                return d <= 0 and d*d >= num
        while lo < hi:
            mid = (lo+hi+1)//2
            if le(mid): lo = mid
            else: hi = mid-1
        b = lo
        ds.append(b)
        # x' = b/(x-b); x-b = (val-b) + coef sqrt k ; 1/(a+c sqrt k) = (a - c sqrt k)/(a^2-c^2 k)
        a = val - b; cc = coef
        den = a*a - cc*cc*k
        P, Q, Rd = b*a/den, -b*cc/den, Fr(1)
        if b > 10**6: break
    return ds

def c2_orbit(K=3000):
    bad = 0; cnt = 0
    for k in range(2, K):
        m = isqrt(k)
        if m*m == k: continue
        d = blazys_digits(k, 3)
        if d[1] == d[0]:
            cnt += 1
            if k - m*m != 2*m: bad += 1
            assert d[2] == 2*m, (k, d)
    print("C2 b1=m cases:", cnt, "with g != 2m:", bad)

# ---------- (3) C4 lemma as pure Diophantine statement, brute force ----------
def c4_search(MMAX=1500):
    # Find all (m,g,H,h) with 1<=g<=2m, q=H h^2>=17, R=Hh-1, 4m^2(m^2+g) = R^2(R+1)^2 + 4 H R^2.
    # Report: (a) total solutions; (b) those also with gcd(g,m)=1 and 2m^2<gR ; (c) h=1 ones.
    sols = []
    for m in range(1, MMAX+1):
        lo = 4*m**2*(m**2+1); hi = 4*m**2*(m**2+2*m)
        R = 1
        while R*R*(R+1)**2 < hi:
            base = R*R*(R+1)**2
            for H in sp.divisors(R+1):
                val = base + 4*H*R*R
                if lo <= val <= hi and (val - 4*m**4) % (4*m*m) == 0:
                    g = (val - 4*m**4)//(4*m*m)
                    h = (R+1)//H
                    sols.append((m, g, H, h, R, H*h*h))
            R += 1
    print("C4 raw solutions (any q):", len(sols))
    big = [s for s in sols if s[5] >= 17]
    print("  with q>=17:", len(big), big[:10])
    full = [s for s in big if gcd(s[1], s[0]) == 1 and 2*s[0]**2 < s[1]*s[4]]
    print("  with q>=17, gcd(g,m)=1, 2m^2<gR:", len(full), full[:10])
    full2 = [s for s in big if gcd(s[1], s[0]) == 1 and 2*s[0]**2 < s[1]*s[4] and s[4] > s[0]+1]
    print("  ... and R>m+1:", len(full2), full2[:10])
    small = [s for s in sols if s[5] < 17]
    print("  q<17 examples:", small[:10])

# ---------- (4) C6 witnesses: verify every scalar hypothesis exactly ----------
def scal_ok(q, c, j, D, m, s):
    ok = q >= 17 and j > 0 and gcd(c, j) == 1 and isqrt(D)**2 != D and q*(q+4) == c*c*D
    ok &= q % c != 0 and (q+4) % c != 0 and 3*j < s < c and c*m + s == j*(q+2) and (c*m) % s != 0
    W0 = s*(q+2) - 2*j
    for i in range(1, q+1):
        if i*W0 <= c*m*(q+2) and not (i*W0 <= c*m*(q+1)):
            ok = False
    k = j*j*D
    ok &= 0 < m and m*m < k < (m+1)**2
    return ok

def c6():
    print("singleton witness scalars:", scal_ok(338, 78, 1, 19, 4, 28))
    q, c, j, D, y, e = 338, 78, 1, 19, 6, 0
    x = q*y//c + e
    print("  2jy^2<c:", 2*j*y*y < c, " value cj(Dy^2-x^2)=", c*j*(D*y*y-x*x), "=2*312?", 2*312)
    print("pair witness scalars:", scal_ok(252, 96, 1, 7, 2, 62))
    print("  cjD | 2*2*192 - cj*1^2:", (2*2*192 - 96) % (96*7) == 0)
    # orbit of these k: do they hit any tail?
    for k, q in ((19, 338), (7, 252)):
        print("  digits of sqrt", k, blazys_digits(k, 8))

# ---------- (5) C5 brute force over scalar hypotheses (no orbit, no Icc filter) ----------
def c5(QMAX=6000):
    viol = []; tested = 0; hits = {-1: 0, 0: 0, 1: 0}
    for q in range(17, QMAX+1):
        Q = q*(q+4)
        f = sp.factorint(Q); root = 1
        for p, e in f.items(): root *= p**(e//2)
        for c in sp.divisors(root):
            D = Q//(c*c)
            if isqrt(D)**2 == D or c > q: continue
            for j in range(1, c):
                m, s = divmod(j*(q+2), c)
                if not (3*j < s < c) or m == 0: continue
                k = j*j*D
                if not (m*m < k < (m+1)**2): continue
                g = k - m*m
                y = 1
                while 2*j*y*y < c:
                    for e in (-1, 0, 1):
                        x = q*y//c + e
                        v = c*j*(D*y*y - x*x)
                        tested += 1
                        if v % 2 or not (0 < v//2 < q): continue
                        d = v//2
                        hits[e] += 1
                        if d == m: viol.append(('d=m', q, c, j, y, e))
                        if e == 1: viol.append(('e=1', q, c, j, y, e))
                        if e == -1 and not (j == 1 and y == 1 and g <= 2): viol.append(('e=-1', q, c, j, y, e, g))
                    y += 1
    print("C5 brute: tested", tested, "hits", hits, "violations", viol[:10], len(viol))

if __name__ == "__main__":
    symbolic()
    c2_orbit()
    c6()
    c4_search(int(sys.argv[1]) if len(sys.argv) > 1 else 1500)
    c5(int(sys.argv[2]) if len(sys.argv) > 2 else 6000)
