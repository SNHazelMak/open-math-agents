"""Referee checks for r08/test1 (exact integer arithmetic only).
python -B ref_check.py [qmax]
"""
from math import gcd, isqrt
from functools import reduce
import random
import sys


def engel(p, h):
    """Finite division of the report: returns lists of digits, e, ell, pairs (P_d,H_d)."""
    digits, es, ells, pairs = [], [], [], []
    while h:
        pairs.append((p, h))
        b, r = divmod(p, h)
        e = gcd(b, p)
        assert gcd(b, r) == e
        ell = b // e
        digits.append(b); es.append(e); ells.append(ell)
        p, h = ell * h, r // e
    assert p == 1 and h == 0
    return digits, es, ells, pairs


def M(b):
    return ((b, b), (1, 0))


def mul(X, Y):
    return ((X[0][0]*Y[0][0]+X[0][1]*Y[1][0], X[0][0]*Y[0][1]+X[0][1]*Y[1][1]),
            (X[1][0]*Y[0][0]+X[1][1]*Y[1][0], X[1][0]*Y[0][1]+X[1][1]*Y[1][1]))


def prod(ms):
    R = ((1, 0), (0, 1))
    for X in ms:
        R = mul(R, X)
    return R


def content(X):
    return reduce(gcd, [X[0][0], X[0][1], X[1][0], X[1][1]])


def primes_of(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def squarepart_root(n):
    r, d = 1, 2
    while d * d <= n:
        while n % (d*d) == 0:
            n //= d*d; r *= d
        d += 1
    return r


def check_C1_algebra(trials=3000):
    """A=mp, C=mh, det=mE for random coprime p/h; C2 algebra: (m_d,E^d) | content(M)."""
    rng = random.Random(1)
    for _ in range(trials):
        h = rng.randrange(2, 3000)
        p = rng.randrange(h + 1, 40 * h)
        if gcd(p, h) != 1:
            continue
        digits, es, ells, _ = engel(p, h)
        Mx = prod([M(b) for b in digits])
        m = reduce(lambda x, y: x*y, ells, 1); E = reduce(lambda x, y: x*y, es, 1)
        assert Mx[0][0] == m*p and Mx[1][0] == m*h
        assert abs(Mx[0][0]*Mx[1][1]-Mx[0][1]*Mx[1][0]) == m*E
        cont = content(Mx)
        md, Ed = 1, 1
        for d in range(len(digits)+1):
            assert cont % gcd(md, E // Ed) == 0
            if d < len(digits):
                md *= ells[d]; Ed *= es[d]
        # digits nondecreasing
        assert all(digits[t] <= digits[t+1] for t in range(len(digits)-1))
    print("C1/C2 algebra on random rationals: ok")


def P_of(J):
    X = prod([M(x) for x in J])
    return X[0][0] + X[1][0]


def check_C3_C6_C13_algebra(trials=2000):
    rng = random.Random(2)
    for _ in range(trials):
        n = rng.choice([5, 7, 9, 11])
        I = sorted(rng.randrange(2, 60) for _ in range(n))
        # C3 expansion identity at every v
        PI = P_of(I)
        for v in range(n):
            dl = I[v-1] if v >= 1 else 1
            dr = I[v+1] if v+1 < n else 1
            lhs = I[v]*P_of(I[:v])*P_of(I[v+1:]) + dl*dr*P_of(I[:max(v-1, 0)])*P_of(I[v+2:])
            assert lhs == PI, (I, v)
        # C6 determinant identity: X_n P_{n-2} - X_{n-2} P_n = w * prod_{t<=n-2} d_t
        sh = ((1, 0), (1, 1))
        def col(t):
            X = mul(sh, prod([M(x) for x in I[:t]]))
            return X[0][0], X[1][0]
        Xn, Pn = col(n); Xm, Pm = col(n-2)
        T = 1
        for x in I[:n-2]:
            T *= x
        assert Xn*Pm - Xm*Pn == I[-1]*T, I
        # P_t recursion used in C7: P_t = d_t P_{t-1} + d_{t-1} P_{t-2}
        for t in range(2, n+1):
            assert P_of(I[:t]) == I[t-1]*P_of(I[:t-1]) + I[t-2]*P_of(I[:t-2])
    print("C3/C6/C7 continuant identities: ok")


def check_C10():
    rows = [("upper", 32, 264180, 45683, [5, 6, 15, 28, 37, 51], 120, 198135, 3009104752, 4),
            ("lower", 23, 309863, 66045, [4, 5, 6, 15, 28, 37, 51], 480, 198135, -4309587806, None)]
    for name, k, p, h, dig, m0, E0, nrm, j in rows:
        digits, es, ells, _ = engel(p, h)
        m = reduce(lambda x, y: x*y, ells, 1); E = reduce(lambda x, y: x*y, es, 1)
        a = isqrt(k)
        Mx = prod([M(b) for b in digits])
        good = (2*a*a) % (k-a*a) == 0
        if name == "upper":
            z, ok = (j*E) % p == 0 and j*E//p, (j*E) % p == 0
        else:
            z, ok = E % h == 0 and E//h, E % h == 0
        # no-crossing at all cuts
        md, Ed, cross = 1, 1, False
        for d in range(len(digits)+1):
            if z % gcd(md, E // Ed):
                cross = True
            if d < len(digits):
                md *= ells[d]; Ed *= es[d]
        print(name, digits == dig, m == m0, E == E0, p*p-k*h*h == nrm, "content", content(Mx),
              "z", z, "compl", ok, "good", good, "crossing", cross, "a", a, "p//h", p//h,
              "m/(2(a+1)h)", m/(2*(a+1)*h), "F|4k", (4*k) % abs(nrm) == 0)


def check_rays(qmax):
    """C14/C15/C16 on all rational rays q<=qmax."""
    nC16 = nrays = nsplit = nC14 = 0
    for q in range(1, qmax+1):
        rq, r4 = squarepart_root(q), squarepart_root(q+4)
        c = squarepart_root(q*(q+4)) if q <= 20000 else gcd(q, 4)*squarepart_root(q//gcd(q, 4))*squarepart_root((q+4)//gcd(q, 4))
        u = q*(q+4)//(c*c)
        if c < 2:
            continue
        d = gcd(q, 4)
        A0, B0 = squarepart_root(q//d), squarepart_root((q+4)//d)
        s0, t0 = (q//d)//A0**2, ((q+4)//d)//B0**2
        assert c == d*A0*B0 and u == s0*t0, q
        for j in range(1, c):
            if (j*q) % c == 0:
                continue
            k = j*j*u
            a = isqrt(k)
            if (2*a*a) % (k-a*a) == 0:
                continue
            for parity, num in ((1, j*q), (0, j*(q+4))):
                g = gcd(num, c)
                p, h = num//g, c//g
                # C16 formula for N
                if parity:
                    N, J = h, 1
                    assert N == B0//gcd(B0, j)
                else:
                    N, J = p//gcd(p, j), j//gcd(p, j)
                    assert N == B0*t0
                    assert N == (q+4)//gcd(c, q+4)
                nC16 += 1
                if p//h != a or h < 2:
                    continue
                digits, es, ells, pairs = engel(p, h)
                i = len(digits)
                if i < 5 or i % 2 != parity:
                    continue
                E = reduce(lambda x, y: x*y, es, 1); m = reduce(lambda x, y: x*y, ells, 1)
                if (J*E) % N:
                    continue
                nrays += 1
                z = J*E//N
                if parity:
                    assert z == E//h and z < a
                else:
                    assert z*p == j*E and z < j
                # C14 identities
                L0, e, Hp = ells[i-2], es[i-2], pairs[i-2][1]
                Ep = reduce(lambda x, y: x*y, es[:i-2], 1)
                assert pairs[i-1][1] == 1 and digits[i-1] == L0*Hp and E == Ep*e*L0*Hp
                assert Ep*Hp < h and Ep*e < h and 1 <= e < Hp and gcd(e, Hp) == 1
                assert E < (a+1)*h and N >= h
                if max(primes_of(N)) >= h:
                    nC14 += 1
                    assert m > 2*(a+1)*h
                # C15: only conditional on L0 | z (consequence of C2 for genuine words)
                if z % L0 == 0:
                    nsplit += 1
                    Np = N//gcd(N, Ep)
                    r1 = gcd(Np, e); r2 = gcd(Np, Hp)
                    assert r1*r2 == Np and gcd(r1, r2) == 1
                    assert r1*h > N and r2*h > N, (q, j, parity)
                    alpha, beta = e//r1, Hp//r2
                    assert (z*gcd(N, Ep)) == J*Ep*L0*alpha*beta
    print("C16 N-formula checked on", nC16, "rays; hypotheses met", nrays,
          "C14 large-prime cases", nC14, "C15 split cases (L0|z)", nsplit)


if __name__ == '__main__':
    check_C1_algebra()
    check_C3_C6_C13_algebra()
    check_C10()
    check_rays(int(sys.argv[1]) if len(sys.argv) > 1 else 20000)
