"""Referee: capture the D7 certificates from s2/discover.py (read-only import),
then verify them with independent pure-Python integer arithmetic.
Run: py -X utf8 -B certs.py
"""
import json
import random
from fractions import Fraction as Fr
from pathlib import Path
from runpy import run_path

import sympy as sp

HERE = Path(__file__).resolve().parent
SRC = run_path(str(HERE.parent / "s2" / "discover.py"))
solve, Cover = SRC["solve"], SRC["Cover"]
from flint import fmpz_mat, fmpz_poly  # noqa: E402

INTERVALS = [(12910, 13350), (11720, 12040), (10760, 10940)]


# ---------------- capture (uses team code only to *find* vectors) -------------
class Rec(Cover):
    def __init__(self, c, F):
        div = 2 if F % 2 else 1
        self.names, self.V, keys, B, self.den = solve(2, c, F, 11, div)
        self.c = c
        rows = B.tolist()
        support = [k for k, row in zip(keys, B.transpose().tolist()) if any(row)]
        self.z, self.t = map(int, map(max, zip(*support)))
        self.polys = []
        for row in rows:
            data = [[0] * (self.z + 1) for _ in range(self.t - 5)]
            for (i, j), v in zip(keys, row):
                if v:
                    i, j = int(i), int(j)
                    data[j - 6][i] = v * self.H ** (self.z - i) * self.cap ** (2 * (self.t - j))
            self.polys.append([fmpz_poly(line) for line in data])
        self.passed = []
        self.certs = []

    def test(self, m, w):
        center = fmpz_poly([m, w])
        mat = []
        for row in self.polys:
            vals = [v for p in row[:5] for v in (p(center).coeffs() + [0] * 13)[:13]]
            mat.append([vals[0]] + [8 * v for v in vals[1:]])
        M, T = fmpz_mat(mat).lll(transform=True)
        x = Fr(m - w, self.H)
        P = x ** 4 + self.c * x * x
        threshold = self.den * self.H ** self.z * self.cap ** (2 * (self.t - 6) + 1) * (1 + x) ** 11 * P ** 10
        for idx, v in enumerate(M.tolist()):
            if 8 * abs(v[0]) <= sum(map(abs, v[1:])):
                continue
            coeff = [int(a) for a in T.tolist()[idx]]
            const, other = 0, 0
            for j, ps in enumerate(zip(*self.polys)):
                y = sum(a * p for a, p in zip(coeff, ps))(center)
                if j == 0:
                    const = abs(int(y[0]))
                other += sum(map(abs, map(int, y.coeffs())))
            if other < threshold and 2 * const > other:
                self.passed.append((m, w, 0))
                Vl = [[int(a) for a in r] for r in self.V.tolist()]
                vec = [sum(coeff[r] * Vl[r][k] for r in range(len(Vl))) for k in range(len(self.names))]
                self.certs.append((m, w, vec))
                return True
        return False


def capture():
    out = {}
    for c in (0, 1, 2):
        for F in range(1, 25):
            if (16 + 4 * c) % F == 0:
                r = Rec(c, F)
                assert r.run()
                out[f"{c},{F}"] = {"names": [list(map(int, n)) for n in r.names], "certs": r.certs}
    (HERE / "certs.json").write_text(json.dumps(out))
    return out


# ---------------- independent polynomial arithmetic -----------------------------
# polynomials in (x, T) as dict {(i, k): int}
def mul(p, q):
    r = {}
    for (a, b), u in p.items():
        for (c, d), v in q.items():
            r[(a + c, b + d)] = r.get((a + c, b + d), 0) + u * v
    return {k: v for k, v in r.items() if v}


def add(*ps):
    r = {}
    for p in ps:
        for k, v in p.items():
            r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v}


def sc(a, p):
    return {k: a * v for k, v in p.items() if a * v}


def pw(p, n, cache):
    key = (id(p), n)
    if key not in cache:
        r = {(0, 0): 1}
        for _ in range(n):
            r = mul(r, p)
        cache[key] = r
    return cache[key]


X = {(1, 0): 1}
T1 = {(0, 1): 1}
ONE = {(0, 0): 1}


def generators(c, f):
    """Own derivation: ratios to e of the integers e, A', B', lambda, g0 (g0/e^2)."""
    s = sc(f, T1)
    r0 = add(mul(X, X), s)
    P = add(mul(r0, r0), sc(c, mul(X, X)), sc(-2, s))
    a0 = add(sc(2, ONE), sc(-1, X))  # 2 - x
    D0 = add(ONE, X)
    A0 = sc(2, a0)
    L0 = add(sc(2, ONE), X, sc(-1, r0))
    j0 = sc(2, add(sc(2, X), sc(-1, r0)))
    b0 = sc(2, add(r0, sc(c, ONE)))
    lam0 = sc(2, add(mul(A0, b0), sc(2, mul(j0, L0))))
    B0 = add(sc(3, A0), sc(-2, L0))
    N = add(mul(a0, P), sc(2, mul(s, add(a0, sc(-1, s)))))
    inner = add(mul(N, add(mul(N, D0), sc(4, mul(mul(s, s), X)))), sc(-1, mul(mul(mul(a0, P), mul(a0, P)), D0)))
    # divide 4*inner by s = f*T exactly
    G = {}
    for (i, k), v in inner.items():
        assert k >= 1 and (4 * v) % f == 0
        G[(i, k - 1)] = 4 * v // f
    return dict(P=P, D0=D0, A0=A0, B0=B0, lam0=lam0, G=G)


def symbolic_generator_check():
    """Exact check, with c,f symbolic, of the D5 ratio identities from the
    integer definitions of D1-D2 (offset two, m=v)."""
    e, Z, f, c, dl = sp.symbols("e Z f c delta", positive=True)
    R = (Z ** 2 + f) / e
    A = 2 * (2 * e - Z) / f
    j = 2 * (2 * Z - R) / f
    L = (A + j) / 2
    b = 2 * (R + c * e) / f
    p = (R ** 2 + c * Z ** 2 - 2 * f) / (2 * f)
    a = e * A
    # sanity: D1/D2 relations
    assert sp.simplify(A * Z - e * j - 2) == 0
    assert sp.simplify(2 * 2 * e * (p + 1) - (b * Z ** 2 + 2 * R)) == 0
    assert sp.simplify(A * R - (j * Z + 4)) == 0
    N0 = a * (p + 1) - 2
    z = L * Z
    k = (N0 ** 2 + 2 * N0 * j * Z / (z - 1)) / p ** 2
    g0 = k - a ** 2
    lam = 2 * (A * b + j * (A + j)) / (dl * (e + Z))
    x, T = Z / e, 1 / e ** 2
    s = f * T
    r0 = x ** 2 + s
    P = r0 ** 2 + c * x ** 2 - 2 * s
    a0 = 2 - x
    D0 = 1 + x
    A0, L0, j0, b0 = 2 * a0, 2 + x - r0, 2 * (2 * x - r0), 2 * (r0 + c)
    lam0 = 2 * (A0 * b0 + 2 * j0 * L0)
    N = a0 * P + 2 * s * (a0 - s)
    G = 4 * (N * (N * D0 + 4 * s ** 2 * x) - (a0 * P) ** 2 * D0) / s
    checks = [A / dl / e - A0 / (dl * f), (3 * A - 2 * L) / dl / e - (3 * A0 - 2 * L0) / (dl * f),
              lam / e - lam0 / (dl * f ** 2 * D0), g0 / e ** 2 - G / (f * D0 * P ** 2),
              p - e ** 2 * P / (2 * f)]
    for ch in checks:
        assert sp.cancel(sp.together(ch)) == 0
    print("generator ratio identities (symbolic c,f): OK")


def monomial_polys(c, f, names):
    g = generators(c, f)
    dl = 2 if f % 2 else 1
    cache = {}
    out = []
    for (y, i, j, l, gg, h) in names:
        assert y + i + j + l + 2 * gg + 2 * h == 11 and i <= 1 and y * l == 0
        fe = 22 - i - j - 2 * l - gg
        de = 11 - i - j - l
        assert fe >= 0 and de >= 0
        poly = {(0, h): f ** fe * dl ** de}
        for base, ex in ((g["D0"], 11 - l - gg), (g["P"], 10 - 2 * gg), (g["A0"], i), (g["B0"], j),
                         (g["lam0"], l), (g["G"], gg)):
            if ex:
                poly = mul(poly, pw(base, ex, cache))
        out.append(poly)
    return out


def random_point_check(c, f, names, polys, trials=2):
    """Check D*M/e^11 == poly(x,T) at random rational points from integer defs."""
    dl = 2 if f % 2 else 1
    for _ in range(trials):
        e = Fr(random.randint(10 ** 4, 10 ** 6))
        Z = e + Fr(random.randint(1, int(e) // 3)) + Fr(1, random.randint(2, 50))
        R = (Z ** 2 + f) / e
        A = 2 * (2 * e - Z) / f
        j = 2 * (2 * Z - R) / f
        L = (A + j) / 2
        b = 2 * (R + c * e) / f
        p = (R ** 2 + c * Z ** 2 - 2 * f) / (2 * f)
        a = e * A
        N0 = a * (p + 1) - 2
        k = (N0 ** 2 + 2 * N0 * j * Z / (L * Z - 1)) / p ** 2
        g0 = k - a ** 2
        lam = 2 * (A * b + j * (A + j)) / (dl * (e + Z))
        Ap, Bp = A / dl, (3 * A - 2 * L) / dl
        x, T = Z / e, 1 / e ** 2
        s = f * T
        Pv = (x * x + s) ** 2 + c * x * x - 2 * s
        Dn = Fr(f) ** 22 * dl ** 11 * (1 + x) ** 11 * Pv ** 10
        for (y, i, jj, l, gg, h), poly in zip(names, polys):
            M = e ** y * Ap ** i * Bp ** jj * lam ** l * g0 ** gg
            val = sum(v * x ** a_ * T ** k_ for (a_, k_), v in poly.items())
            assert Dn * M / e ** 11 == val, (c, f, (y, i, jj, l, gg, h))


def verify(data):
    total = 0
    for key, item in data.items():
        c, f = map(int, key.split(","))
        dl = 2 if f % 2 else 1
        names = [tuple(n) for n in item["names"]]
        polys = monomial_polys(c, f, names)
        random_point_check(c, f, names, polys)
        lo, hi = INTERVALS[c]
        pos = lo
        maxratio = 0
        for (m, w, vec) in item["certs"]:
            assert m - w <= pos, "gap in coverage"
            pos = max(pos, m + w)
            Bt = {}
            for v, poly in zip(vec, polys):
                if v:
                    for kk, cc in poly.items():
                        Bt[kk] = Bt.get(kk, 0) + v * cc
            Bt = {kk: vv for kk, vv in Bt.items() if vv}
            assert Bt, "zero combination"
            assert all(kk[1] >= 6 for kk in Bt), "low T layers not cancelled"
            # substitute x=(m+w u)/1e4, T=v/1e8 ; collect coefficients in u^a v^b
            coeffs = {}
            for (i, k), cc in Bt.items():
                kk = k - 6
                for a_ in range(i + 1):
                    term = Fr(cc * sp.binomial(i, a_) * m ** (i - a_) * w ** a_, 10 ** (4 * i + 8 * kk))
                    coeffs[(a_, kk)] = coeffs.get((a_, kk), 0) + term
            C0 = abs(coeffs.get((0, 0), 0))
            S0 = sum(abs(v) for v in coeffs.values())
            xm = Fr(m - w, 10 ** 4)
            bound = 10 ** 4 * Fr(f) ** 22 * dl ** 11 * (1 + xm) ** 11 * (xm ** 4 + c * xm ** 2) ** 10
            assert S0 < 2 * C0, (key, m, w)
            assert S0 < bound, (key, m, w)
            maxratio = max(maxratio, S0 / bound)
            total += 1
        assert pos >= hi, (key, pos, hi)
        print(f"c={c} f={f}: {len(item['certs'])} intervals verified, max S0/bound={float(maxratio):.4f}", flush=True)
    print("total certified intervals:", total)


if __name__ == "__main__":
    random.seed(1)
    symbolic_generator_check()
    p = HERE / "certs.json"
    data = json.loads(p.read_text()) if p.exists() else capture()
    verify(data)
