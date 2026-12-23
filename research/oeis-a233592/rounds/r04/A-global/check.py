from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
import json
from sympy import factorint

counts = Counter()


def mul(v, w, k):
    a, b = v
    c, d = w
    return a*c + k*b*d, a*d + b*c


def conj(v):
    return v[0], -v[1]


def scale(v, z):
    return v[0]*z, v[1]*z


def div(v, w, k):
    n = w[0]**2 - k*w[1]**2
    return scale(mul(v, conj(w), k), F(1, n))


def sub(v, n):
    return v[0]-n, v[1]


def norm(v, k):
    return v[0]**2 - k*v[1]**2


def floor(v, k):
    a, b = map(F, v)
    assert b > 0
    f = b*b*k*a.denominator**2
    return (a.numerator + isqrt(f.numerator//f.denominator))//a.denominator


def squarepart(n):
    root = 1
    for p, e in factorint(n).items():
        root *= int(p)**(int(e)//2)
    return root, n//(root*root)


def supported(k, d):
    t = 1
    while (g := gcd(k, d)) > 1:
        k //= g
        t *= g
    return t


def check_formal(k, i, pref, col, P, x, eta, beta):
    A, C = pref
    B, D = col
    s = (-1)**(i-1)
    t = 2*x[0]
    q = -t*t/norm(x, k)
    M = F(t, 2*x[1])
    assert M*M*(q+4) == k*q
    assert M*(C*t+2*D) == t*A and M*(A*t+2*B) == t*k*C
    assert 2*M*P == t*abs(norm(pref, k))
    eps = sub(scale(x, q/t), -1)
    assert mul(eta, eps, k) == beta
    assert eta == (F(A*D+B*C, P)-B*D*q/(t*P), B*D*q/(t*P*M))
    lhs = mul(pref, sub(eps, -1), k)
    assert lhs == scale(mul(eps, sub(eta, s), k), F(P, D))
    assert lhs == scale(mul(mul(eps, sub(eta, -s), k), (0, 1), k), F(P, B))
    counts['real', 'formal'] += 1


def check_tail(k, digits, q, Sratio, U, betas, P, genuine, source):
    counts[source, 'tails'] += 1
    a, L, t = digits[0], len(digits)-1, digits[-1]
    A, C = U[L]
    B, D = scale(U[L-1], digits[L-1])
    assert A*D-B*C == (-1)**L * P[L]
    assert Sratio*Sratio*k == q*(q+4)
    M = q/Sratio
    n, d = M.numerator, M.denominator
    assert n*(C*t+2*D) == d*t*A
    assert n*(A*t+2*B) == d*t*k*C
    assert 2*n*P[L] == d*t*abs(norm(U[L], k))
    eps = (1+F(q, 2), Sratio/2)
    assert norm(eps, k) == 1
    eta = (F(A*D+B*C, P[L])-F(B*D*q, t*P[L]), F(B*D, t*P[L])*Sratio)
    assert eta == betas[L-1]
    assert mul(eta, eps, k) == betas[L]
    assert mul(betas[L], eps, k) == betas[L+1]
    s = (-1)**(L-1)
    if L >= 2:
        lhs = mul(U[L], sub(eps, -1), k)
        assert lhs == scale(mul(eps, sub(eta, s), k), F(P[L], D))
        assert lhs == scale(mul(mul(eps, sub(eta, -s), k), (0, 1), k), F(P[L], B))
    if F(2*B*D, t*P[L]).denominator != 1:
        counts[source, 'nonunit'] += 1
        return
    h = 0
    value = (1, 0)
    while value[0] < eta[0]:
        value = mul(value, eps, k)
        h += 1
    assert eta == value
    counts[source, 'exponent', h] += 1
    if L >= 2:
        V = div(mul(eps, sub(eta, (-1)**h), k), sub(eps, -1), k)
        Dh = (2*eta[0]-2*(-1)**h)/(q+4)
        assert Dh.denominator == 1 and Dh == abs(norm(V, k))
        if h == 2:
            assert Dh == q and V == mul(eps, sub(eps, 1), k)
            assert 2*V[0] == q*(q+3)
    if not isinstance(k, int):
        return
    assert 2*P[L] % d == 0
    assert gcd(C*t+2*D, A*t+2*B) % d == 0
    assert gcd(t*A, t*k*C) % n == 0
    if d > 1:
        counts[source, 'nonintegral M'] += 1
    kd = supported(k, d)
    for i in range(L-1, len(U)):
        m, sign = h+i-L+1, (-1)**i
        R, T = 2*betas[i][0], 2*betas[i][1]/Sratio
        assert R.denominator == T.denominator == 1
        assert (R-2*(-1)**m) % (q+4) == 0
        A0, C0 = U[i]
        assert (R+2*sign)*C0 == T*Sratio*A0
        assert (R-2*sign)*A0 == T*k*Sratio*C0
        if (m+i) % 2 == 0:
            assert C0 % d == 0
            if d > 1:
                assert supported(C0, d) == d*supported(A0*T.numerator, d)
        else:
            assert A0 % (d*kd) == 0
            if d > 1:
                assert supported(A0, d) == d*kd*supported(C0*T.numerator, d)
    if L < 2:
        return
    j, u = squarepart(k)
    e = int(s != (-1)**h)
    if e:
        H, z, begin = j, F(j*P[L], B), 1
        assert U[L] == mul((0, z/j), V, k)
    else:
        H, z, begin = a, F(P[L], D), 2
        assert U[L] == scale(V, z)
    assert (u**e * Dh) % (z.denominator**2) == 0
    assert 2*z*V[0] % (2*H) == 0
    J = z.denominator
    f = J*H-z.numerator
    if L >= 4:
        assert 1 <= f < J*H*sum(F(1, x) for x in digits[begin:L-1])
        if genuine:
            assert f < J*(L-3) if not e else f*f*u < (J*(L-2))**2
    if h != 1 or L < 4:
        return
    assert J == 1
    assert z*(q+2) % (2*H) == f*(q+2) % H == 0
    assert (q+2)**2 - u*(Sratio*j)**2 == 4
    for p, v in factorint(H).items():
        if p > 2 and pow(-u, (p-1)//2, p) != 1:
            assert f % (p**v) == 0
    counts[source, 'defect'] += 1


def orbit(k, digits, source, q=None, Sratio=None, genuine=True):
    x = (0, 1)
    pref, col = (1, 0), (0, 1)
    U, betas, P = [pref], [(1, 0)], [1]
    fixed = None
    real = q is None
    for i in range(24 if real else len(digits)+3):
        b = floor(x, k)
        if real:
            digits.append(b)
            if mul(x, x, k) == scale(sub(x, -1), b):
                if fixed is None:
                    fixed = i
                    q, Sratio = b, 2*F(x[1])
                assert i >= fixed and b == q
        elif i == 0 and not genuine:
            b = digits[i]
        else:
            assert b == (digits[i] if i < len(digits) else q)
            if i >= len(digits):
                assert x == (F(q, 2), Sratio/2)
        assert x == scale(div(conj(col), conj(pref), k), -1)
        if real and i >= 2:
            check_formal(k, i, pref, col, P[-1], x, betas[-2], betas[-1])
        y = scale(conj(x), -1)
        new = (b*pref[0]+col[0], b*pref[1]+col[1])
        assert new == mul(pref, sub(y, -b), k)
        assert norm(new, k)*(-1)**(i+1) > 0
        col, pref = scale(pref, b), new
        x = div((b, 0), sub(x, b), k)
        theta = div(x, scale(conj(x), -1), k)
        beta = mul(betas[-1], theta, k)
        assert beta == scale(div(pref, conj(pref), k), (-1)**(i+1))
        assert beta == scale(mul(pref, pref, k), F(1, abs(norm(pref, k))))
        assert norm(theta, k) == norm(beta, k) == 1
        if real and i > 0 and 2*digits[0]**2 % (k-digits[0]**2):
            if (2*beta[0]).denominator == (2*betas[-1][0]).denominator == 1:
                counts[source, 'pair'] += 1
        U.append(pref)
        betas.append(beta)
        P.append(P[-1]*b)
        counts[source, 'steps'] += 1
    if q is not None:
        if real:
            counts[source, 'least index', fixed] += 1
            assert fixed == 2
            digits = digits[:fixed]
        check_tail(k, digits, q, Sratio, U, betas, P, genuine, source)


if __name__ == '__main__':
    for k in range(2, 10001):
        if isqrt(k)**2 < k:
            orbit(k, [], 'real')
    path = Path(__file__).resolve().parents[2] / 'r01' / 'D-compute' / 'mining.json'
    records = json.loads(path.read_text(encoding='utf-8'))['mining']['records']
    assert len(records) == 515
    for record in records:
        X, Y = F(record['X']), F(record['Y'])
        q = record['q']
        assert X*X+X == Y*Y*q*(q+4)
        for a, source in [(1, 'word'), (record['a_min'], 'scaled')]:
            k = a*a*(1+1/X)
            if source == 'scaled':
                assert k.denominator == 1
                k = k.numerator
            orbit(k, [a]+record['digits'], source, q, X/(Y*a), source == 'word')
    for key, n in sorted(counts.items()):
        print(key, n)
