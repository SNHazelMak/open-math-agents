"""Referee independent checks for A-H2-n5. Run: py -X utf8 -B ind_check.py"""
from fractions import Fraction as Fr
from math import gcd, isqrt
import random
import sympy as sp

# ---------- arithmetic in Q(S), S^2 = Dq ----------
class QS:
    def __init__(s, x, y, Dq):
        s.x, s.y, s.D = Fr(x), Fr(y), Dq
    def __add__(s, o):
        o = o if isinstance(o, QS) else QS(o, 0, s.D)
        return QS(s.x+o.x, s.y+o.y, s.D)
    def __mul__(s, o):
        o = o if isinstance(o, QS) else QS(o, 0, s.D)
        return QS(s.x*o.x+s.D*s.y*o.y, s.x*o.y+s.y*o.x, s.D)
    def conj(s):
        return QS(s.x, -s.y, s.D)
    def norm(s):
        return s.x*s.x-s.D*s.y*s.y
    def inv(s):
        n = s.norm()
        return QS(s.x/n, -s.y/n, s.D)
    def tr(s):
        return 2*s.x


def word_from_shape(F, z, h, m):
    G = 1+F*z; H = z*z+2*z-1
    W = Fr(z*z-1, G); D = Fr(z**3+2*z*z-2*z-2-F, G)
    K = h*W+Fr(z+F, G); X = z*K-W
    J = h*H+z+2+F
    l = m+1
    p = X*J/(2*l)-1
    v = m*D*X/(K*l)
    d = h*D
    t = h*W*H
    q = t+z-1
    return dict(G=G, H=H, W=W, D=D, K=K, X=X, J=J, l=l, p=p, v=v, d=d, t=t, q=q)


def check_eq1(trials=300):
    """Check (1) of C1 and E^3 directly from the folded word, with rational shapes."""
    rnd = random.Random(1)
    for _ in range(trials):
        F = rnd.randint(0, 1)
        z = rnd.randint(2, 40); h = rnd.randint(1, 60); m = rnd.randint(1, 500)
        w = word_from_shape(F, z, h, m)
        q = w['q']
        assert q.denominator == 1
        q = int(q)
        Dq = q*(q+4)
        alpha = QS(Fr(q, 2), Fr(1, 2), Dq)
        x = alpha*Fr(w['t'], q)
        for b in (w['d'], w['v'], m, w['p']):
            x = QS(b, 0, Dq)+x.inv()*b      # x_i = b + b/x_{i+1}
        x1 = x
        y = QS(1, 0, Dq)+x1.inv()            # x0/a
        assert y.tr() == 0, "trace condition fails"
        k_over_a2 = -y.norm()
        H, W, K, X, l, p = w['H'], w['W'], w['K'], w['X'], w['l'], w['p']
        lhs = k_over_a2*(2*p/K)**2*(Fr(l)/X)**2*W**2*(q+4)
        assert lhs == H*H*q, "(1) fails"
        # third power: (pV sqrt k/(aT))^2 = q(Q+1)^2/((q+4)(Q-1)^2)
        U = (p+1)*l-1; V = w['v']*l+m; T = w['v']*U+m*(p+1); Q = q+2
        assert k_over_a2*p*p*V*V/(T*T) == Fr(q*(Q+1)**2, (q+4)*(Q-1)**2)
    print("C1 eq (1) and trace-zero verified on", trials, "rational shapes")


def sym_checks():
    z, h, M, i, j, y = sp.symbols('z h M i j y')
    # F = 1 objects
    H = z**2+2*z-1; W = z-1; D = z**2+z-3; K = h*W+1; X = z*K-W
    J = h*H+z+3; q = h*W*H+z-1
    T = (z+h)*(z+h+2)-D
    assert sp.expand(T-(h**2+2*h*z+2*h+z+3)) == 0
    assert sp.expand(H*K-(J*W+2)) == 0 and sp.expand(H*K-(q+3+D)) == 0
    assert sp.expand(H*X-(z*(q+4)-(z+1))) == 0
    assert sp.expand(K+D-(z+h+2)*W) == 0
    poly = sp.expand(((T-4*D)*K+(z**2-h-5)*D).subs(h, z+y))
    assert sp.expand(poly-((z-1)*y**3+(5*z**2-3*z-1)*y**2+(3*z**3-3*z**2+17*z-10)*y+6*z**2-18*z+30)) == 0
    R = h*(5*z-4)-z**2+10
    assert sp.expand(R - (h*(5*W+1)-z**2+10)) == 0
    N = h+2*z+7; Cs = 5*h-z-3; Us = Cs*H+N*(z+3)
    assert sp.expand(R-(Cs*W+N)) == 0
    assert sp.expand(Us*W-(R*H-2*N)) == 0
    assert sp.expand(J*N-T*H-Us) == 0
    # residues
    Rz = sp.expand(R.subs({z: -1+3*i, h: 1+3*j}))
    assert all(c % 9 == 0 for c in sp.Poly(Rz-3*i, i, j).coeffs())
    k_ = sp.symbols('k_')
    Rz2 = sp.expand(R.subs({z: -1+9*i, h: 4+9*k_}))   # h = 4 mod 9
    assert all(c % 27 == 0 for c in sp.Poly(Rz2-9*i, i, k_).coeffs())
    qz = sp.expand((q+4).subs(z, -1+9*i))
    assert all(c % 9 == 0 for c in sp.Poly(qz-(4*h+2), i, h).coeffs())
    Tz = sp.expand(T.subs(z, -1+9*i))
    assert all(c % 9 == 0 for c in sp.Poly(Tz-(h**2+2), i, h).coeffs())
    assert sp.expand(R.subs(z, -1)+9*(h-1)) == 0 and sp.expand(X.subs(z, -1)-(2*h+1)) == 0
    # F = 0 objects
    H0 = H; W0 = z**2-1; D0 = z**3+2*z**2-2*z-2; K0 = h*W0+z; X0 = z*K0-W0; J0 = h*H0+z+2
    q0 = h*W0*H0+z-1
    assert sp.expand(W0*H0-(z*D0+1)) == 0
    assert sp.expand(K0+D0-(z+h+2)*W0) == 0
    assert sp.expand(H0*K0-(J0*W0+2)) == 0 and sp.expand(H0*X0-(z*(q0+4)-(z+1))) == 0
    assert sp.expand(X0-(h*z*(z**2-1)+1)) == 0
    assert sp.expand(H0.subs(z, -3)) == 2
    # C7 identity
    A, e, u, b, n, jj = sp.symbols('A e u b n jj')
    Z = (e*u+n)/A
    Rr = (jj*Z+2*n)/A
    lhs = A**2*(b*Z**2+n*Rr)
    rhs = e**2*u**2*b+n*e*u*(2*b+jj)+n**2*(b+jj+2*A)
    assert sp.simplify(lhs-rhs) == 0
    assert sp.expand((5*A-jj)*jj**2-2*A**2*(A+jj)-(jj-A)*(4*A*jj+2*A**2-jj**2)) == 0
    print("symbolic checks OK")


def numeric_bounds():
    # C2: inequality chain at F=0 for z in 1001..4000 and extreme h
    for z in range(1001, 4001, 7):
        D = z**3+2*z*z-2*z-2; H = z*z+2*z-1; W = z*z-1
        hmax = isqrt(2*D+1)
        for h in (z, (z+hmax)//2, hmax):
            if h*h*z >= 2*D*z+5:
                continue
            X = h*z*W+1; J = h*H+z+2; q = h*W*H+z-1
            assert X < h*z**3 and 10*J < 11*h*z*z and q+4 > h*z**4 and h*h < 3*z**3
            # r/s < sqrt(2X/J) < 2 sqrt z
            assert 2*X < 4*z*J
    # C3: M range (4,6) over r/s in [K/D, sqrt(2X/J)]
    for z in range(1001, 3001):
        D = z*z+z-3; H = z*z+2*z-1; W = z-1
        for h in range(z, isqrt(2*D)+2):
            if h*h*z >= 2*D*z+5:
                continue
            K = h*W+1; X = h*z*W+1; J = h*H+z+3
            T = h*h+2*h*z+2*h+z+3
            lo = Fr(K, D)
            Mlo = (lo*T+z*z-h-5)/K
            assert Mlo > 4
            # upper: (r/s)^2 <= 2X/J  => M < 6 iff r/s < (6K - z^2+h+5)/T
            bnd = Fr(6*K-z*z+h+5, T)
            assert bnd > 0 and bnd*bnd > Fr(2*X, J)
            N = h+2*z+7
            Us = J*N-T*H
            assert 0 < 500*Us < J*N
    print("numeric bound checks OK")


def c7_falsify(emax=150):
    """Enumerate second-power shapes from r08/test2 C4 relations (without k integrality)
    for small A where the C7 bound could fail; confirm none violate it, and Z | nh."""
    viol = 0; shapes = 0; zn = 0
    for n in (1, 2):
        for A in range(1, 9):
            bound = 2*A**3+2*A*A+4*A if n == 1 else 14*A
            for e in range(1, emax+1):
                a = e*A
                for L in range(A+1, 3*A+3):
                    if gcd(A, L) != 1:
                        continue
                    jv = n*L-A
                    if jv <= 0:
                        continue
                    m = e*L-1
                    if a >= m:
                        continue
                    Zmax = isqrt(2*e*e+2*e)+1
                    for Z in range(1, Zmax+1):
                        if L*Z*Z >= 2*e*e*L+2*e:
                            continue
                        if (jv*Z+2*n) % A:
                            continue
                        R = (jv*Z+2*n)//A
                        num = m*(A*Z-n)
                        if A*Z-n <= 0 or num % (e*jv):
                            continue
                        v = num//(e*jv)
                        if v < m:
                            continue
                        g = gcd(2*e, Z)
                        if R % g:
                            continue
                        per = Z//g
                        r0 = ((R//g)*pow((2*e)//g, -1, per)) % per if per > 1 else 0
                        p0 = a+1+((r0-(a+2)) % per)   # p+1 = r0 mod per
                        for p in range(p0, m+1, per):
                            hz = 2*e*(p+1)-R
                            assert hz % Z == 0
                            if hz <= 0:
                                continue
                            h = hz//Z
                            if (h*(A*Z-n)) % (jv*Z):
                                continue
                            d = h*(A*Z-n)//(jv*Z)
                            if d < v:
                                continue
                            shapes += 1
                            if (n*h) % Z:
                                zn += 1
                            viol += (e >= bound)
    print("C7 falsification: shapes with e >= bound:", shapes, "violations:", viol, "Z!|nh:", zn)


if __name__ == "__main__":
    sym_checks()
    check_eq1()
    numeric_bounds()
    c7_falsify()

