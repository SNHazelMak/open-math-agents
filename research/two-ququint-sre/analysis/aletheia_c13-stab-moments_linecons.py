"""Round c13-stab-moments (draft 2), script 5b: RIGOROUS certificate (mpmath interval arithmetic + Krawczyk)
that the line-consistent relaxation (R1)-(R4) of draft_2 sec. 6 is FEASIBLE, i.e. there is a Hermitian, trace-one,
flat operator rho on C^5 (x) C^5 (|tr rho D_z|^2 = 1/26 for z != 0) with
  (R2) tr(rho Pi_{L,k}) > 0 for all 3900 stabilizer projectors Pi_{L,k} = (1/25) sum_{z in L} w^{[k,z]} D_z,
  (R3) sum_{L,k} tr(rho Pi_{L,k})^3 = (6/5)(1 + M3),            M3 = (1/25) sum_z d(z)^2 d(3z),
  (R4) sum_{L,k} tr(rho Pi_{L,k})^4 = (24+96M3+96Y+24P+72C)/250,  Y = (1/25) sum_z d(z)^3 d(2z),
with d(z) = tr(rho D_z), P = (1/25) sum |d|^4 = 1/13 and C = (1/25) sum |d(z)|^2 |d(2z)|^2 = 1/13 (exact by flatness).
(R3), (R4) are the GNW t=3,4 identities of Theorem B written with the line-local (Householder) class values; every
F_5^2 SIC fiducial satisfies (R1)-(R4).  Construction: d(z) = r e^{i theta_z}, theta_{-z} = -theta_z, with
theta = theta0 + s u1 + t u2 (theta0, u1, u2 dyadic rationals from the json file of script 5a) and (s, t) the
Krawczyk-certified unique zero of (R3), (R4) in a small box.  Flatness, Hermiticity and tr rho = d(0) = 1 hold by
construction for every real theta.
Part 0 (float, convention check): for random PURE states, (R3) and (R4) hold to 1e-12 and the 3900 rows are
   expectations of rank-one projectors.  Part 1 (interval): Krawczyk + positivity.  Part 2 (float, diagnostics only):
   tr rho^3, lambda_min(rho), and the anti-identity value (1/625) sum_{z1+z2+z3=0} d d d versus M3.
Run (from research/two-ququint-sre):  py analysis/aletheia_c13-stab-moments_linecons.py
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
import itertools, json, sys, time
from fractions import Fraction as Fr
import numpy as np
import mpmath
from mpmath import iv

F = list(itertools.product(range(5), repeat=4))
IDX = {z: i for i, z in enumerate(F)}


def symp(z, w):
    return (z[0] * w[2] + z[1] * w[3] - z[2] * w[0] - z[3] * w[1]) % 5


def sc(k, z):
    return tuple((k * c) % 5 for c in z)


def geometry():
    lines, seen = [], set()
    for z in F[1:]:
        if z not in seen:
            lines.append(z)
            seen.update(sc(j, z) for j in range(1, 5))
    Ls = set()
    for z in F[1:]:
        for w in F[1:]:
            if symp(z, w) == 0:
                S = frozenset(tuple((a * z[i] + b * w[i]) % 5 for i in range(4)) for a in range(5) for b in range(5))
                if len(S) == 25:
                    Ls.add(S)
    Ls = sorted(sorted(L) for L in Ls)
    inc = {}
    for L in Ls:
        for z in L:
            inc[z] = inc.get(z, 0) + 1
    assert all(inc[z] == 6 for z in F[1:])               # each nonzero z lies in exactly 6 Lagrangians
    rows = []
    for L in Ls:
        assert all(symp(z, w) == 0 for z in L for w in L)
        seenc = set()
        for k in F:
            ch = tuple(symp(k, z) for z in L)
            if ch not in seenc:
                seenc.add(ch)
                rows.append([(z, c) for z, c in zip(L, ch) if z != (0, 0, 0, 0)])
        assert len(seenc) == 25
    assert len(lines) == 156 and len(Ls) == 156 and len(rows) == 3900
    return lines, rows


LINES, ROWS = geometry()


# ---------------- Weyl operators (float), Part 0 ----------------
def weyl1(a, b):
    w = np.exp(2j * np.pi / 5)
    X = np.roll(np.eye(5), 1, axis=0)
    Z = np.diag([w ** x for x in range(5)])
    return w ** ((3 * a * b) % 5) * np.linalg.matrix_power(X, a) @ np.linalg.matrix_power(Z, b)


DW = {z: np.kron(weyl1(z[0], z[2]), weyl1(z[1], z[3])) for z in F}
W5 = np.exp(2j * np.pi / 5)


def part0():
    print("== Part 0 (float convention checks) ==")
    rng = np.random.default_rng(0)
    for (z, _), (w, _) in [(ROWS[5][0], ROWS[5][3])]:
        assert np.allclose(DW[z] @ DW[w], DW[tuple((a + b) % 5 for a, b in zip(z, w))])
    worst_proj = 0
    for i in range(0, 3900, 97):
        Pi = (np.eye(25) + sum(W5 ** c * DW[z] for z, c in ROWS[i])) / 25
        worst_proj = max(worst_proj, np.abs(Pi @ Pi - Pi).max(), abs(np.trace(Pi) - 1), np.abs(Pi - Pi.conj().T).max())
    print(f"  sampled rows: max |Pi^2-Pi|, |tr Pi - 1|, |Pi-Pi^dag| = {worst_proj:.1e}")
    worst = 0
    for _ in range(3):
        psi = rng.normal(size=25) + 1j * rng.normal(size=25)
        psi /= np.linalg.norm(psi)
        d = {z: psi.conj() @ DW[z] @ psi for z in F}
        p = np.array([(1 + sum(W5 ** c * d[z] for z, c in row)).real / 25 for row in ROWS])
        M3 = sum(d[z] ** 2 * d[sc(3, z)] for z in F).real / 25
        Y = sum(d[z] ** 3 * d[sc(2, z)] for z in F).real / 25
        P = sum(abs(d[z]) ** 4 for z in F) / 25
        C = sum(abs(d[z]) ** 2 * abs(d[sc(2, z)]) ** 2 for z in F) / 25
        e3 = np.sum(p ** 3) - 1.2 * (1 + M3)
        e4 = np.sum(p ** 4) - (24 + 96 * M3 + 96 * Y + 24 * P + 72 * C) / 250
        worst = max(worst, abs(e3), abs(e4), abs(p.sum() - 156))
        # plane-separable form (Theorem S): G3, G4 computed from each p_L alone (d|_L recovered by inverse Fourier)
        G3 = G4 = 0
        for li in range(156):
            pr = p[25 * li:25 * li + 25]
            dl = {z: sum(W5 ** (-ROWS[25 * li + kk][m][1]) * pr[kk] for kk in range(25))
                  for m, (z, _) in enumerate(ROWS[25 * li])}
            S3 = sum(dl[z] ** 2 * dl[sc(3, z)] for z in dl).real
            SY = sum(dl[z] ** 3 * dl[sc(2, z)] for z in dl).real
            SP = sum(abs(dl[z]) ** 4 for z in dl)
            SC = sum(abs(dl[z]) ** 2 * abs(dl[sc(2, z)]) ** 2 for z in dl)
            G3 += np.sum(pr ** 3) - S3 / 125
            G4 += np.sum(pr ** 4) - (8 * S3 + 8 * SY + 2 * SP + 6 * SC) / 3125
        worst = max(worst, abs(G3 - 156 / 125), abs(G4 - 444 / 3125))
    print(f"  random pure states: max |R3 residual|, |R4 residual|, |sum p - 156|, |sum_L G3 - 156/125|, |sum_L G4 - 444/3125| = {worst:.1e}")
    assert worst < 1e-10 and worst_proj < 1e-12


# ---------------- interval evaluation ----------------
def load():
    with open("analysis/aletheia_c13-stab-moments_linecons_data.json") as fh:
        data = json.load(fh)
    assert [tuple(z) for z in data["lines"]] == LINES
    th0 = [Fr(n, 2 ** 40) for n in data["theta0_num_over_2^40"]]
    u1 = [Fr(n, 2 ** 20) for n in data["u1_num_over_2^20"]]
    u2 = [Fr(n, 2 ** 20) for n in data["u2_num_over_2^20"]]
    return th0, u1, u2


def phase_tables(th0, u1, u2):
    """theta_w = c0_w + s c1_w + t c2_w (exact dyadic coefficients) for every nonzero w."""
    tab = {}
    for i, z in enumerate(LINES):
        for j, sgn, off in ((1, 1, 0), (4, -1, 0), (2, 1, 156), (3, -1, 156)):
            tab[sc(j, z)] = (sgn * th0[off + i], sgn * u1[off + i], sgn * u2[off + i])
    assert len(tab) == 624
    return tab


def ivq(q):
    return iv.mpf(q.numerator) / q.denominator


def evaluate(tab, s, t, jac):
    """Return (E3, E4), list of p, and (if jac) the 2x2 Jacobian wrt (s, t); s, t are intervals."""
    r = 1 / iv.sqrt(26)
    two_pi5 = 2 * iv.pi / 5
    C5 = [iv.cos(two_pi5 * c) for c in range(5)]
    S5 = [iv.sin(two_pi5 * c) for c in range(5)]
    th, ds, dt, cs, sn = {}, {}, {}, {}, {}
    for w, (c0, c1, c2) in tab.items():
        th[w] = ivq(c0) + ivq(c1) * s + ivq(c2) * t
        ds[w], dt[w] = ivq(c1), ivq(c2)
        cs[w], sn[w] = iv.cos(th[w]), iv.sin(th[w])
    ps, pds, pdt = [], [], []
    for row in ROWS:
        acc, a_s, a_t = iv.mpf(0), iv.mpf(0), iv.mpf(0)
        for z, c in row:
            acc += cs[z] * C5[c] - sn[z] * S5[c]
            if jac:
                sv = sn[z] * C5[c] + cs[z] * S5[c]
                a_s -= sv * ds[z]
                a_t -= sv * dt[z]
        ps.append((1 + r * acc) / 25)
        pds.append(r * a_s / 25)
        pdt.append(r * a_t / 25)
    S3 = S3s = S3t = SY = SYs = SYt = iv.mpf(0)
    for w in tab:
        w2, w3 = sc(2, w), sc(3, w)
        a3 = 2 * th[w] + th[w3]
        aY = 3 * th[w] + th[w2]
        S3 += iv.cos(a3)
        SY += iv.cos(aY)
        if jac:
            S3s -= iv.sin(a3) * (2 * ds[w] + ds[w3]); S3t -= iv.sin(a3) * (2 * dt[w] + dt[w3])
            SYs -= iv.sin(aY) * (3 * ds[w] + ds[w2]); SYt -= iv.sin(aY) * (3 * dt[w] + dt[w2])
    r3, r4 = r ** 3, r ** 4
    M3 = (1 + r3 * S3) / 25
    Y = (1 + r4 * SY) / 25
    E3 = sum(p ** 3 for p in ps) - iv.mpf(6) / 5 * (1 + M3)
    E4 = sum(p ** 4 for p in ps) - (24 + 96 * M3 + 96 * Y + iv.mpf(96) / 13) / 250
    if not jac:
        return (E3, E4), ps, None
    J = [[sum(3 * p ** 2 * a for p, a in zip(ps, pds)) - iv.mpf(6) / 125 * r3 * S3s,
          sum(3 * p ** 2 * a for p, a in zip(ps, pdt)) - iv.mpf(6) / 125 * r3 * S3t],
         [sum(4 * p ** 3 * a for p, a in zip(ps, pds)) - iv.mpf(96) / 6250 * (r3 * S3s + r4 * SYs),
          sum(4 * p ** 3 * a for p, a in zip(ps, pdt)) - iv.mpf(96) / 6250 * (r3 * S3t + r4 * SYt)]]
    return (E3, E4), ps, J


def part1():
    print("== Part 1 (RIGOROUS interval arithmetic, Krawczyk) ==")
    th0, u1, u2 = load()
    tab = phase_tables(th0, u1, u2)
    iv.prec = 113
    mpmath.mp.prec = 113
    s, t = mpmath.mpf(0), mpmath.mpf(0)
    for it in range(6):
        Fv, _, J = evaluate(tab, iv.mpf(s), iv.mpf(t), True)
        Fm = mpmath.matrix([Fv[0].mid, Fv[1].mid])
        Jm = mpmath.matrix([[J[i][j].mid for j in range(2)] for i in range(2)])
        step = mpmath.lu_solve(Jm, Fm)
        s, t = s - step[0], t - step[1]
        print(f"  Newton {it}: |F| ~ {mpmath.nstr(max(abs(Fm[0]), abs(Fm[1])), 3)}", flush=True)
    # dyadic centre and preconditioner
    cs_ = [Fr(int(mpmath.nint(s * 2 ** 100)), 2 ** 100), Fr(int(mpmath.nint(t * 2 ** 100)), 2 ** 100)]
    Fc, _, Jc = evaluate(tab, ivq(cs_[0]), ivq(cs_[1]), True)
    Jm = mpmath.matrix([[Jc[i][j].mid for j in range(2)] for i in range(2)])
    Yi = mpmath.inverse(Jm)
    Yq = [[Fr(int(mpmath.nint(Yi[i, j] * 2 ** 60)), 2 ** 60) for j in range(2)] for i in range(2)]
    detY = Yq[0][0] * Yq[1][1] - Yq[0][1] * Yq[1][0]
    rad = Fr(1, 2 ** 70)
    X = [iv.mpf([ivq(c - rad).a, ivq(c + rad).b]) for c in cs_]
    _, psX, JX = evaluate(tab, X[0], X[1], True)
    K, rown = [], []
    for i in range(2):
        val = ivq(cs_[i]) - sum(ivq(Yq[i][k]) * Fc[k] for k in range(2))
        nrm = iv.mpf(0)
        for j in range(2):
            mij = (1 if i == j else 0) - sum(ivq(Yq[i][k]) * JX[k][j] for k in range(2))
            val += mij * (X[j] - ivq(cs_[j]))
            nrm += abs(mij)
        K.append(val)
        rown.append(nrm)
    inside = all(K[i].a > X[i].a and K[i].b < X[i].b for i in range(2))
    print(f"  centre (s, t) ~ ({mpmath.nstr(s, 20)}, {mpmath.nstr(t, 20)}); box radius 2^-70")
    print(f"  preconditioner Y: exact dyadic, det Y = {float(detY):.6g} (nonzero: {detY != 0})")
    print(f"  row norms of I - Y J(X): sup = {[mpmath.nstr(mpmath.mpf(v.b.a), 3) for v in rown]} (< 1: {all(v.b < 1 for v in rown)})")
    print(f"  Krawczyk K(X) strictly inside X: {inside}")
    assert detY != 0 and inside and all(v.b < 1 for v in rown)
    pmin = min(p.a for p in psX)
    iarg = min(range(3900), key=lambda i: psX[i].a)
    print(f"  over the whole box: min over 3900 stabilizer probabilities >= {mpmath.nstr(mpmath.mpf(pmin.a), 10)} (row {iarg}); > 0: {pmin > 0}")
    assert pmin > 0
    sum_p = sum(psX)
    print(f"  sanity: sum of all 3900 probabilities in [{mpmath.nstr(mpmath.mpf(sum_p.a.a), 25)}, {mpmath.nstr(mpmath.mpf(sum_p.b.a), 25)}] (=156)")
    print("  => (R1)-(R4) have a solution with all 3900 stabilizer probabilities strictly positive.")
    return tab, float(s), float(t), psX


def part2(tab, s, t, psX):
    print("== Part 2 (float diagnostics, NOT claims) ==")
    r = 1 / np.sqrt(26)
    d = {(0, 0, 0, 0): 1.0 + 0j}
    for w, (c0, c1, c2) in tab.items():
        d[w] = r * np.exp(1j * (float(c0) + float(c1) * s + float(c2) * t))
    rho = sum(d[z] * DW[z].conj().T for z in F) / 25
    ev = np.linalg.eigvalsh((rho + rho.conj().T) / 2)
    pf = np.array([float(p.mid) for p in psX])
    print(f"  m3(rho) = sum p^3 = {np.sum(pf**3):.10f}; stabilizer probabilities: min {pf.min():.6f}, max {pf.max():.6f}")
    print(f"  ||rho - rho^dag|| = {np.abs(rho - rho.conj().T).max():.1e}; tr rho = {np.trace(rho).real:.12f}; tr rho^2 = {np.sum(ev**2):.12f}")
    print(f"  tr rho^3 = {np.sum(ev**3):.6f} (pure would be 1); lambda_min = {ev.min():.6f}, lambda_max = {ev.max():.6f}")
    dv = np.array([d[z] for z in F])
    M3 = sum(d[z] ** 2 * d[sc(3, z)] for z in F).real / 25
    Y = sum(d[z] ** 3 * d[sc(2, z)] for z in F).real / 25
    arr = np.array(F)
    tot = 0
    for i, z1 in enumerate(F):
        z3 = (-(arr + np.array(z1))) % 5
        j3 = z3[:, 0] * 125 + z3[:, 1] * 25 + z3[:, 2] * 5 + z3[:, 3]
        tot += dv[i] * np.sum(dv * dv[j3])
    print(f"  M3 (line-local) = {M3:.6f}, Y = {Y:.6f}; anti-identity value (1/625) sum_(z1+z2+z3=0) d d d = {tot.real/625:.6f} (+{tot.imag/625:.1e} i)")
    # the six class-1 values tr R(T) rho^{x3}, T = graph of A pi, A = 4J - I (mod 5), pi in S_3, computed directly
    Am = np.array([[3, 4, 4], [4, 3, 4], [4, 4, 3]])
    ys = np.array(list(itertools.product(range(5), repeat=3)))
    vals = []
    for perm in itertools.permutations(range(3)):
        O = Am[:, list(perm)] % 5
        Oy = (ys @ O.T) % 5
        tot2 = 0
        for y1, Oy1 in zip(ys, Oy):
            for y2, Oy2 in zip(ys, Oy):
                ri = y1 * 5 + y2
                ci = Oy1 * 5 + Oy2
                tot2 += rho[ri[0], ci[0]] * rho[ri[1], ci[1]] * rho[ri[2], ci[2]]
        vals.append(tot2)
    print("  class-1 values tr R(A pi) rho^{x3}, pi in S_3:", [f"{v.real:.6f}{v.imag:+.1e}i" for v in vals])
    print(f"  check of (B_rho): (1/5)[1 + 3 + 2 tr rho^3 + sum class-1] = {(4 + 2 * np.sum(ev**3) + sum(v.real for v in vals)) / 5:.10f}")


def main():
    t0 = time.process_time()
    part0()
    print(f"CPU {time.process_time()-t0:.0f}s", flush=True)
    tab, s, t, psX = part1()
    print(f"CPU {time.process_time()-t0:.0f}s", flush=True)
    part2(tab, s, t, psX)
    print(f"total CPU {time.process_time()-t0:.0f}s")


if __name__ == "__main__":
    main()

