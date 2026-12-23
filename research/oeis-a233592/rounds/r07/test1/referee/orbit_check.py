"""Referee: independent exact checks of C1/C2 on genuine Blazys orbits of sqrt(k), and of
C5-C7/C10 consequences on genuine rational-radicand orbits that reach a constant q-tail.

Elements of Q(r), r = sqrt(k) (k rational), are pairs (A, C) meaning A + C r."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm
from collections import Counter
import itertools
import sys

from mpmath import mp, mpf, sqrt as msqrt
mp.dps = 60


class Fld:
    def __init__(self, k):
        self.k = F(k)

    def mul(self, x, y):
        return (x[0]*y[0] + self.k*x[1]*y[1], x[0]*y[1] + x[1]*y[0])

    def add(self, x, y):
        return (x[0]+y[0], x[1]+y[1])

    def conj(self, x):
        return (x[0], -x[1])

    def norm(self, x):
        return x[0]*x[0] - self.k*x[1]*x[1]

    def inv(self, x):
        n = self.norm(x)
        return (x[0]/n, -x[1]/n)

    def val(self, x):
        return mpf(x[0].numerator)/x[0].denominator + mpf(x[1].numerator)/x[1].denominator*msqrt(mpf(self.k.numerator)/self.k.denominator)

    def floor(self, x):
        n = int(mp.floor(self.val(x)))
        # exact confirmation: n <= A + C r < n+1
        def ge(c0, x):  # A + C r >= c0 ?
            d = x[0]-c0
            c = x[1]
            if c >= 0 and d >= 0:
                return True
            if c <= 0 and d < 0:
                return False
            if c > 0:  # d<0: need c r >= -d
                return c*c*self.k >= d*d
            return d*d >= c*c*self.k  # c<0,d>=0
        assert ge(n, x) and not ge(n+1, x)
        return n


def orbit(k, steps):
    f = Fld(k)
    x = (F(0), F(1))
    xs, bs = [], []
    for _ in range(steps):
        b = f.floor(x)
        xs.append(x)
        bs.append(b)
        fr = (x[0]-b, x[1])
        x = f.mul((F(b), F(0)), f.inv(fr))
    return f, xs, bs


def rcoef(x):
    return x[1]


def array(f, bs, q, sigma, nmin, nmax, rows):
    """sigma = S/r (rational). Returns W[i][n], s[i], H[i], lam[i], beta floats."""
    Q = q + 2
    E = (F(Q, 2), sigma/2)          # (Q + S)/2
    Ei = (F(Q, 2), -sigma/2)        # E^{-1}
    def Epow(n):
        x = (F(1), F(0))
        base = E if n >= 0 else Ei
        for _ in range(abs(n)):
            x = f.mul(x, base)
        return x
    Ep = {n: Epow(n) for n in range(nmin, nmax+1)}
    U = [(F(1), F(0)), (F(bs[0]), F(1))]
    P = [F(1), F(bs[0])]
    for i in range(1, rows+1):
        U.append(f.add(f.mul((F(bs[i]), F(0)), U[i]), f.mul((F(bs[i-1]), F(0)), U[i-1])))
        P.append(P[-1]*bs[i])
    W, s, Hd, lam = {}, {}, {}, {}
    for i in range(1, rows+1):
        W[i] = {n: rcoef(f.mul(Ep[-n] if -n in Ep else Epow(-n), f.mul(U[i], U[i-1])))/P[i-1]
                for n in range(nmin, nmax+1)}
    return W, U, P, Ep


def check_orbit(k, q, rows=7, report=None):
    f, xs, bs = orbit(k, rows+2)
    T = q*(q+4)
    sig2 = F(T)/F(k)
    sg = F(isqrt(sig2.numerator), isqrt(sig2.denominator))
    assert sg*sg == sig2
    Q = q+2
    W, U, P, Ep = array(f, bs, q, sg, -4, 6, rows)
    Ef = (mpf(Q) + msqrt(mpf(T)))/2
    for i in range(1, rows+1):
        # determinant
        A_i, C_i = U[i]
        A_j, C_j = U[i-1]
        assert A_i*C_j - A_j*C_i == (-1)**i*P[i-1]
        x = xs[i]
        y = (-x[0], x[1])  # y = -x'
        xv, yv = f.val(x), f.val(y)
        assert xv > 1 > yv > 0 if i >= 1 else True
        beta_i = (-1)**i*f.val(U[i])/f.val(f.conj(U[i]))
        beta_j = (-1)**(i-1)*f.val(U[i-1])/f.val(f.conj(U[i-1]))
        # ray formula
        for n in range(-4, 7):
            ray = (Ef**n + Ef**(-n)*beta_i*beta_j)/(beta_i+beta_j)
            Wv = mpf(W[i][n].numerator)/W[i][n].denominator
            assert abs(ray-Wv) < mpf(10)**(-30)*max(1, abs(Wv))
        # s_i rational:  S M_i / r = sigma * (x+x')/(x-x') * ... ; M_i/r = (x-y)/(x+y)
        xm = (x[0]+x[0])  # x - y = x + x' = 2A
        xp = 2*x[1]       # (x + y)/r = 2C
        s_i = (Q - sg*xm/xp)/2
        K = s_i*(Q-s_i)-1
        for n in range(-4, 5):
            assert W[i][n+2] == Q*W[i][n+1]-W[i][n]
            assert W[i][n]*W[i][n+2]-W[i][n+1]**2 == K
        Hd = lcm(W[i][0].denominator, s_i.denominator)
        assert all((Hd*W[i][n]).denominator == 1 for n in W[i])
        # minimality: some smaller multiple fails
        assert lcm(*[W[i][n].denominator for n in W[i]]) == Hd
        # contacts
        for n in range(-3, 6):
            if W[i][n] < 1:
                wv, dv = Hd*W[i][n], Hd*(W[i][n+1]-W[i][n-1])
                assert 0 < wv < Hd
                assert (Hd*(Q-2*s_i))**2 - dv*dv == T*(Hd*Hd-wv*wv)
                if report is not None:
                    report['strict contacts'] += 1
        if i >= 2:
            lam_i = sg/(2*x[1])   # S/(x+y) = sigma r/(2 C r)
            for n in range(-4, 6):
                assert lam_i*(W[i-1][n]-W[i][n]) == W[i][n+1]-s_i*W[i][n]
            # backward coefficient recursion
            xm1 = xs[i-1]
            s_im1 = (Q - sg*(2*xm1[0])/(2*xm1[1]))/2
            lam_im1 = sg/(2*xm1[1])
            if i-1 >= 2 or True:
                assert lam_im1 == K/(bs[i-1]*lam_i), (k, q, i)
                assert s_im1 == Q - s_i - bs[i-1]*lam_im1
        if 2 <= i < rows:
            pass
    for i in range(2, rows):
        for n in range(-4, 7):
            assert (W[i][n]-W[i-1][n])*(W[i+1][n]-W[i][n]) == bs[i]*(W[i][n]**2-1)
    if report is not None:
        report['orbits'] += 1
    # W_{1,1} = s_1 = (Q - a c / j)/2  i.e. (Q - a*sigma)/2
    assert W[1][0] == 1 and W[1][1] == (Q - bs[0]*sg)/2


if __name__ == '__main__':
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    qmax = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    rep = Counter()
    for k in range(2, kmax+1):
        if isqrt(k)**2 == k:
            continue
        for q in range(1, qmax+1):
            T = k*q*(q+4)
            if isqrt(T)**2 == T:
                check_orbit(k, q, report=rep)
    print("C1/C2 identities on genuine orbits:", dict(rep))
