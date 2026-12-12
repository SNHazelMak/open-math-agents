"""Round c13-stab-moments, script 3: what the t <= 4 stabilizer-moment identities force for a putative
F_5^2 SIC, and their compatibility with flat stabilizer distributions.

Notation (see draft_1.md).  For a SIC (|d(z)|^2 = 1/26, z != 0) the GNW identities of scripts 1-2 give
    m3 := sum_S |<S|psi>|^6 = (6/5)(1+M3),
    m4 := sum_S |<S|psi>|^8 = (24 + 96/13 + 96 (M3+Y))/250,
with two UNFORCED real numbers M3 = (1/25) sum_w t_w^3 and Y = (1/25) sum_z d(z)^3 d(2z).
Every stabilizer distribution p_L (156 Lagrangians L, 25 outcomes) is FLAT:
    p_L(x) = (1/25)(1 + 2 r sum_{12 reps y} cos(2 pi y.x/5 - theta_y)),  r = 1/sqrt(26).

Part 1 (EXACT, Fractions / sympy): Hankel window for M3; the exact per-distribution SOS bound
    sum_k (p_k^4 - lam p_k^3) >= -lam^2/52 + 25 m^2,  m = (lam/2 - 1/13)/25,
valid for ALL real p with sum p = 1, sum p^2 = 1/13 (it is sum_k (p_k^2 - (lam/2) p_k + m)^2 >= 0);
the resulting PROVED necessary condition Y >= Y_LP for a SIC; the pseudomoment point (M3_F, Y_F).
Part 2 (RIGOROUS, mpmath interval arithmetic + Krawczyk): there is a flat, strictly positive distribution
    p* with sum p*^3 = (1+M3_F)/130 and sum p*^4 = m4(M3_F, Y_F)/156 EXACTLY.  Hence the assignment
    p_L = p* for all 156 L satisfies every p_L-wise constraint of the route at the pseudomoment values.
Part 3 (NUMERICAL ONLY, labelled): multistart SLSQP minimum gamma_flat of sum(p^4 - (8/25) p^3) over flat p,
    and the conditional threshold Y_crit = (39000 gamma_flat + 72)/96 - 1/13.
Run (from research/two-ququint-sre):  py analysis/aletheia_c13-stab-moments_flat.py
"""
import itertools
import os
import time
from fractions import Fraction as Fr

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import mpmath
import numpy as np
import sympy as sp
from mpmath import iv
from scipy.optimize import minimize

MF = Fr(955633463301359893638247, 15716035654990179271180288)   # F(N^3 M3), script 2
YF = Fr(313669660355436123624227, 7858017827495089635590144)    # F(N^2 Y), script 2


def m3_of(M3):
    return Fr(6, 5) * (1 + M3)


def m4_of(M3, Y):
    return (24 + Fr(96, 13) + 96 * (M3 + Y)) / 250


def part1():
    print("== Part 1 (EXACT) ==")
    # Hankel window: t in R^625, sum t = 25, sum t^2 = 25, sum t^4 = 25 P = 25/13 (SIC).
    # Moment matrix of the counting measure [[625,25,25],[25,25,s],[25,s,25/13]] must be PSD.
    s = sp.symbols("s", real=True)
    H = sp.Matrix([[625, 25, 25], [25, 25, s], [25, s, sp.Rational(25, 13)]])
    det = sp.expand(H.det())
    roots = sp.solve(sp.Eq(det, 0), s)
    print("  det H(s) =", det, "; roots", roots)
    lo, hi = sorted(roots, key=lambda e: float(e))
    print(f"  s = sum t^3 in [{lo}, {hi}] ~ [{float(lo):.6f}, {float(hi):.6f}]")
    M3lo, M3hi = sp.simplify(lo / 25), sp.simplify(hi / 25)
    print(f"  => M3 in [{M3lo}, {M3hi}] ~ [{float(M3lo):.6f}, {float(M3hi):.6f}]")
    # (the 2x2 minors are positive on this interval: 625*25-25^2 > 0, 25*25/13 - s^2 >= 0 there)
    assert float(lo) ** 2 < 625 / 13 and float(hi) ** 2 < 625 / 13
    # Cauchy-Schwarz per distribution: (sum p^2)^2 <= sum p * sum p^3 -> sum p^3 >= 1/169
    cs = 156 * Fr(1, 169)
    print(f"  per-L Cauchy-Schwarz: m3 >= 156/169 => M3 >= {cs * Fr(5, 6) - 1} ~ {float(cs * Fr(5, 6) - 1):.6f} (weaker)")
    # SOS bound for sum (p^4 - lam p^3), all real p with sum p = 1, sum p^2 = 1/13, 25 entries.
    x = sp.symbols("x")
    lam = Fr(8, 25)
    sh = lam / 2
    m = (sh - Fr(1, 13)) / 25
    q = sp.expand(x ** 4 - sp.Rational(lam.numerator, lam.denominator) * x ** 3
                  - (x ** 2 - sp.Rational(sh.numerator, sh.denominator) * x + sp.Rational(m.numerator, m.denominator)) ** 2)
    qc = sp.Poly(q, x).all_coeffs()[::-1] + [0, 0, 0]
    assert all(c == 0 for c in qc[3:5])
    gam = 25 * Fr(str(qc[0])) + Fr(str(qc[1])) + Fr(str(qc[2])) / 13
    print(f"  lam=8/25: p^4 - lam p^3 - (p^2 - {sh} p + {m})^2 = {q}  (quadratic, exact)")
    print(f"  => sum_k g(p_k) >= gamma_LP = {gam} ~ {float(gam):.10f}")
    assert gam == -sh ** 2 / 13 + 25 * m ** 2 == Fr(-4471, 2640625)
    # SIC: sum_L sum_k g = m4 - (8/25) m3 = (96 (Y + 1/13) - 72)/250 >= 156 gamma_LP
    Ysym = sp.symbols("Y")
    lhs = (96 * (Ysym + sp.Rational(1, 13)) - 72) / 250
    # check the M3-cancellation symbolically
    M3s = sp.symbols("M3")
    comb = sp.simplify((24 + sp.Rational(96, 13) + 96 * (M3s + Ysym)) / 250 - sp.Rational(8, 25) * sp.Rational(6, 5) * (1 + M3s) - lhs)
    assert comb == 0
    YLP = Fr(250, 96) * (156 * gam) + Fr(72, 96) - Fr(1, 13)
    print(f"  PROVED necessary condition for an F_5^2 SIC: Y >= Y_LP = {YLP} ~ {float(YLP):.8f}  (a priori |Y| <= 1/13)")
    # same for general lam: half-planes in (M3, Y)
    print("  general lam (exact): m4 - lam m3 >= 156 (-lam^2/52 + (lam/2-1/13)^2/25)")
    for lam_ in (Fr(0), Fr(1, 5), Fr(8, 25), Fr(2, 5), Fr(1, 2)):
        g_ = -lam_ ** 2 / 52 + (lam_ / 2 - Fr(1, 13)) ** 2 / 25
        okF = m4_of(MF, YF) - lam_ * m3_of(MF) >= 156 * g_
        print(f"    lam={lam_}: gamma_LP={float(g_):.10f}; pseudomoment point satisfies it: {okF}")
        assert okF
    print(f"  pseudomoment point: M3_F ~ {float(MF):.8f} in window: {float(M3lo) <= float(MF) <= float(M3hi)};"
          f" Y_F ~ {float(YF):.8f} >= Y_LP: {YF >= YLP}")
    assert float(M3lo) <= float(MF) <= float(M3hi) and YF >= YLP and abs(YF) <= Fr(1, 13)
    a3 = m3_of(MF) / 156
    a4 = m4_of(MF, YF) / 156
    print(f"  per-L targets at the pseudomoment point: a3 = {a3} ~ {float(a3):.12f}, a4 = {a4} ~ {float(a4):.12f}")
    return a3, a4, YLP


# ---------- flat distributions ----------
PTS = list(itertools.product(range(5), repeat=2))
REPS = []
_seen = set()
for _y in PTS:
    if _y == (0, 0) or _y in _seen:
        continue
    REPS.append(_y)
    _seen.add(_y)
    _seen.add(((-_y[0]) % 5, (-_y[1]) % 5))
assert len(REPS) == 12
DOT = np.array([[(y[0] * x[0] + y[1] * x[1]) % 5 for y in REPS] for x in PTS])  # 25 x 12
PH = 2 * np.pi * DOT / 5
R = 1 / np.sqrt(26)


def flat(th):
    return (1 + 2 * R * np.cos(PH - th).sum(1)) / 25


def flat_check_float(th):
    p = flat(th)
    pf = np.fft.fft2(p.reshape(5, 5))
    mags = np.abs(pf).ravel()
    return abs(p.sum() - 1), np.max(np.abs(mags[1:] - R)), np.sum(p ** 2) - 1 / 13


def part2(a3t, a4t):
    print("== Part 2 (RIGOROUS interval/Krawczyk): flat p* hitting the pseudomoment targets exactly ==")
    from scipy.optimize import least_squares
    a3f, a4f = float(a3t), float(a4t)

    def res(th):
        d = flat(th)
        return np.concatenate([[1e4 * (np.sum(d ** 3) - a3f), 1e5 * (np.sum(d ** 4) - a4f)], 10 * np.minimum(d - 0.006, 0)])
    rng = np.random.default_rng(2)
    th = None
    for s in range(200):
        sol = least_squares(res, rng.uniform(0, 2 * np.pi, 12), xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if np.abs(sol.fun).max() < 1e-10:
            th = sol.x
            break
    assert th is not None
    print(f"  float proposal found at start {s}; min entry {flat(th).min():.6f}; flatness check {flat_check_float(th)}")
    # rationalise all 12 phases; phases 0 and 1 become the Krawczyk unknowns
    mpmath.mp.prec = 200
    iv.prec = 200
    rat = [Fr(round(t * 10 ** 12), 10 ** 12) for t in th]
    two_pi = 2 * iv.pi
    rr = 1 / iv.sqrt(26)
    dot = DOT.tolist()

    def ivr(f):
        return iv.mpf(f.numerator) / f.denominator

    def evalF(u, v, jac=False):
        thv = [u, v] + [ivr(t) for t in rat[2:]]
        ps, dps = [], []
        for xi in range(25):
            acc = iv.mpf(1)
            der = [iv.mpf(0), iv.mpf(0)]
            for j in range(12):
                arg = two_pi * dot[xi][j] / 5 - thv[j]
                acc += 2 * rr * iv.cos(arg)
                if jac and j < 2:
                    der[j] = 2 * rr * iv.sin(arg) / 25
            ps.append(acc / 25)
            dps.append(der)
        a3 = sum(p ** 3 for p in ps)
        a4 = sum(p ** 4 for p in ps)
        out = [a3 - ivr(a3t), a4 - ivr(a4t)]
        if not jac:
            return out, ps
        J = [[sum(3 * ps[k] ** 2 * dps[k][j] for k in range(25)) for j in range(2)],
             [sum(4 * ps[k] ** 3 * dps[k][j] for k in range(25)) for j in range(2)]]
        return out, ps, J

    # Newton refinement in mp floats on (u, v)
    u, v = mpmath.mpf(rat[0].numerator) / rat[0].denominator, mpmath.mpf(rat[1].numerator) / rat[1].denominator
    for it in range(60):
        Fv, _, J = evalF(iv.mpf(u), iv.mpf(v), jac=True)
        Fm = [mpmath.mpf(f.mid) for f in Fv]
        Jm = mpmath.matrix([[mpmath.mpf(J[i][j].mid) for j in range(2)] for i in range(2)])
        step = mpmath.lu_solve(Jm, mpmath.matrix(Fm))
        u, v = u - step[0], v - step[1]
    Fv, _, J = evalF(iv.mpf(u), iv.mpf(v), jac=True)
    print(f"  Newton residuals: {[mpmath.nstr(f.mid, 5) for f in Fv]}")
    Jm = mpmath.matrix([[mpmath.mpf(J[i][j].mid) for j in range(2)] for i in range(2)])
    Yp = mpmath.inverse(Jm)
    rad = mpmath.mpf(10) ** -40
    X = [iv.mpf([u - rad, u + rad]), iv.mpf([v - rad, v + rad])]
    Fc, _ = evalF(iv.mpf(u), iv.mpf(v))
    _, psX, JX = evalF(X[0], X[1], jac=True)
    K = []
    for i in range(2):
        val = iv.mpf(u if i == 0 else v) - sum(iv.mpf(Yp[i, k]) * Fc[k] for k in range(2))
        for j in range(2):
            mij = (1 if i == j else 0) - sum(iv.mpf(Yp[i, k]) * JX[k][j] for k in range(2))
            val += mij * (X[j] - (u if j == 0 else v))
        K.append(val)
    inside = all(K[i].a > X[i].a and K[i].b < X[i].b for i in range(2))
    print(f"  Krawczyk box radius 1e-40: K(X) strictly inside X: {inside}")
    assert inside
    pmin = min(p.a for p in psX)
    print(f"  over the whole box: min_x p*(x) >= {mpmath.nstr(pmin, 12)} > 0: {pmin > 0}")
    assert pmin > 0
    # flatness of p* is exact by construction (Fourier coefficients r e^{+-i theta_y}/25 ... see draft), also check float
    th2 = np.array([float(u), float(v)] + [float(t) for t in rat[2:]])
    print(f"  float flatness/collision check at p*: {flat_check_float(th2)}")
    print(f"  p* sorted values (float): {np.round(np.sort(flat(th2)), 6).tolist()}")
    print(f"  rational phases theta_2..theta_11 (exact Fractions, each = round(theta*10^12)/10^12): {[str(t) for t in rat[2:]]}")
    print(f"  theta_0, theta_1 (Krawczyk-unique in box) ~ {mpmath.nstr(u, 30)}, {mpmath.nstr(v, 30)}")
    print("  => EXISTS a flat strictly positive p* with sum p*^3, sum p*^4 equal to the pseudomoment targets exactly.")


def part3():
    print("== Part 3 (NUMERICAL ONLY): min over flat p of sum(p^4 - (8/25) p^3) ==")
    lam = 0.32

    def obj(th):
        p = flat(th)
        dp = (2 * R / 25) * np.sin(PH - th)          # d p_x / d theta_j
        return np.sum(p ** 4 - lam * p ** 3), (4 * p ** 3 - 3 * lam * p ** 2) @ dp

    def con(th):
        return flat(th)

    def conj(th):
        return (2 * R / 25) * np.sin(PH - th)
    rng = np.random.default_rng(7)
    best = None
    vals = []
    for s in range(400):
        res = minimize(obj, rng.uniform(0, 2 * np.pi, 12), jac=True, method="SLSQP",
                       constraints=[{"type": "ineq", "fun": con, "jac": conj}], options={"maxiter": 1000, "ftol": 1e-16})
        p = flat(res.x)
        if p.min() > -1e-12:
            vals.append(res.fun)
            if best is None or res.fun < best[0]:
                best = (res.fun, res.x)
    gam = best[0]
    p = flat(best[1])
    print(f"  {len(vals)} feasible local minima; best gamma_flat ~ {gam:.12f}; #within 1e-9 of best: {sum(v < gam + 1e-9 for v in vals)}")
    print(f"  minimiser: min entry {p.min():.6f}, sum p^3 {np.sum(p**3):.10f}, sum p^4 {np.sum(p**4):.10f}")
    print(f"  sorted values: {np.round(np.sort(p), 6).tolist()}")
    Ycrit = (39000 * gam + 72) / 96 - 1 / 13
    print(f"  CONDITIONAL (if gamma_flat is the true minimum): a SIC needs Y >= Y_crit ~ {Ycrit:.8f}")
    a3, a4 = np.sum(p ** 3), np.sum(p ** 4)
    M3s = 130 * a3 - 1
    Ys = (39000 * a4 - 24 - 96 / 13) / 96 - M3s
    print(f"  all p_L = minimiser gives (M3, Y) ~ ({M3s:.6f}, {Ys:.6f})")
    # range of sum p^3 over flat p
    for sgn in (1, -1):
        bb = None
        for s in range(150):
            res = minimize(lambda th: (sgn * np.sum(flat(th) ** 3), sgn * (3 * flat(th) ** 2) @ ((2 * R / 25) * np.sin(PH - th))),
                           rng.uniform(0, 2 * np.pi, 12), jac=True, method="SLSQP",
                           constraints=[{"type": "ineq", "fun": con, "jac": conj}], options={"maxiter": 1000, "ftol": 1e-16})
            if flat(res.x).min() > -1e-12 and (bb is None or res.fun < bb):
                bb = res.fun
        print(f"  {'min' if sgn > 0 else 'max'} sum p^3 over flat p ~ {sgn * bb:.10f}  -> M3 = 130 a3 - 1 ~ {130 * sgn * bb - 1:.6f}"
              " (if all p_L equal)")


def main():
    t0 = time.process_time()
    a3, a4, _ = part1()
    print(f"Part 1 CPU {time.process_time()-t0:.1f}s")
    part2(a3, a4)
    print(f"Part 2 CPU {time.process_time()-t0:.1f}s")
    part3()
    print(f"total CPU {time.process_time()-t0:.1f}s")


if __name__ == "__main__":
    main()
