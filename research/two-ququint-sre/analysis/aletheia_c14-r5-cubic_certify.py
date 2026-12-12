"""Round c14-r5-cubic, script 4: RIGOROUS certificate (python-flint ball arithmetic + Krawczyk) for problem B.

Claim certified (Theorem W of draft_1): there is a Hermitian, trace-one, flat operator rho on C^5 (x) C^5
(|d(z)|^2 = 1/26 for z != 0, d(z) = tr rho D_z, d(-z) = conj d(z)) such that
  (R2) tr(rho Pi_{L,k}) > 0 for all 3900 stabilizer projectors,
  (R3) sum p^3 = (6/5)(1 + M3),   (R4) sum p^4 = (24 + 96 M3 + 96 Y + 96/13)/250   (as in c13 Theorem D),
  (R5') v_Ac := (1/25) sum_w tr((A_w rho)^3) = M3,  A_w = (1/25) sum_z w^{[w,z]} D_z (displaced parity),
and moreover, on the same certified box,
  v_A := (1/25) sum_w tr(rho A_w)^3 > 1   (violates the pure-state spectral bound |v_A| <= 1),
  tr rho^3 < 1                             (rho is not a pure state).
Construction: theta = theta0 + s u1 + t u2 + q u3 with exact dyadic theta0, u_k (json written by this script from the
float continuation output analysis/aletheia_c14-r5-cubic_continue_B.json), d(z) = 26^{-1/2} e^{i theta_z}; (s,t,q) is the
Krawczyk-certified unique zero of (E3, E4, v_Ac - M3) in a box of radius 2^-60.
Part 0 (float convention check, exact by discreteness): A_w = D_{-2w} Pi (Pi|x> = |-x>), against the defining sum.
Run (from research/two-ququint-sre):  py analysis/aletheia_c14-r5-cubic_certify.py
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
import importlib.util, json, sys, time
from fractions import Fraction as Fr
import numpy as np
import flint
from flint import arb, acb, acb_mat, fmpq

_spec = importlib.util.spec_from_file_location("s1", os.path.join(os.path.dirname(__file__), "aletheia_c14-r5-cubic_search.py"))
S1 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(S1)
F, IDX, LINES, ROWS, sc, symp = S1.F, S1.IDX, S1.LINES, S1.ROWS, S1.sc, S1.symp
DATA = "analysis/aletheia_c14-r5-cubic_certify_data.json"


def qd(x):
    """index of a two-qudit basis label (x1, x2) -> 5 x1 + x2"""
    return 5 * (x[0] % 5) + (x[1] % 5)


def dz_entries(z):
    """D_z |x> = w^{e} |x + a| with a = (z0, z1), b = (z2, z3), e = sum_j (3 a_j b_j + b_j x_j); returns [(row, col, e)]."""
    a, b = (z[0], z[1]), (z[2], z[3])
    out = []
    for x1 in range(5):
        for x2 in range(5):
            e = (3 * a[0] * b[0] + b[0] * x1 + 3 * a[1] * b[1] + b[1] * x2) % 5
            out.append((qd((x1 + a[0], x2 + a[1])), qd((x1, x2)), e))
    return out


def aw_entries(w):
    """A_w = D_{-2w} Pi = D_{3w} Pi: A_w |x> = D_{3w} |-x>."""
    z2 = sc(3, w)
    D = {col: (row, e) for row, col, e in dz_entries(z2)}
    out = []
    for x1 in range(5):
        for x2 in range(5):
            row, e = D[qd((-x1, -x2))]
            out.append((row, qd((x1, x2)), e))
    return out


def part0():
    print("== Part 0 (float convention check; entries are 5th roots of unity, so agreement to 1e-12 is exact) ==")
    W5 = np.exp(2j * np.pi / 5)
    err = 0
    for w in F:
        M = np.zeros((25, 25), complex)
        for r_, c_, e in aw_entries(w):
            M[r_, c_] = W5 ** e
        err = max(err, np.abs(M - S1.AW[IDX[w]]).max())
    for z in F:
        M = np.zeros((25, 25), complex)
        for r_, c_, e in dz_entries(z):
            M[r_, c_] = W5 ** e
        err = max(err, np.abs(M - S1.DW[IDX[z]]).max())
    print(f"  max |monomial formula - defining matrix| over all 625 A_w and all 625 D_z: {err:.1e}")
    assert err < 1e-12


def make_data():
    with open("analysis/aletheia_c14-r5-cubic_continue_B.json") as fh:
        th = np.array(json.load(fh)[-1]["theta"])
    # float Gauss-Newton polish on the 3 equations
    for _ in range(4):
        g = S1.full(th)
        Fv = np.array([g["e3"], g["e4"], g["vAc"] - g["M3"]])
        J = np.vstack([g["g3"], g["g4"], g["gAc"] - g["gM3"]])
        th = th - J.T @ np.linalg.solve(J @ J.T, Fv)
    g = S1.full(th)
    J = np.vstack([g["g3"], g["g4"], g["gAc"] - g["gM3"]])
    U = np.linalg.qr(J.T)[0].T                              # orthonormal basis of the row space of J
    data = {"theta0_num_over_2^40": [int(round(x * 2 ** 40)) for x in th],
            "u_num_over_2^20": [[int(round(x * 2 ** 20)) for x in u] for u in U],
            "float_min_p": float(g["p"].min())}
    with open(DATA, "w") as fh:
        json.dump(data, fh)
    print(f"  wrote {DATA}: float residual {np.abs([g['e3'], g['e4'], g['vAc']-g['M3']]).max():.1e}, min p {g['p'].min():.6f}")


class Ev:
    def __init__(self):
        with open(DATA) as fh:
            data = json.load(fh)
        th0 = [fmpq(n, 2 ** 40) for n in data["theta0_num_over_2^40"]]
        us = [[fmpq(n, 2 ** 20) for n in u] for u in data["u_num_over_2^20"]]
        self.tab = {}                                       # nonzero z -> (c0, c1, c2, c3) exact
        for i, z in enumerate(LINES):
            for j, sgn, off in ((1, 1, 0), (4, -1, 0), (2, 1, 156), (3, -1, 156)):
                self.tab[sc(j, z)] = tuple(sgn * v[off + i] for v in [th0] + us)
        assert len(self.tab) == 624
        self.W = [acb(arb(2 * k) / 5).exp_pi_i() for k in range(5)]
        self.r = arb(26).rsqrt()
        self.DZ = {z: dz_entries(z) for z in F}
        self.AWM = []
        for w in F:
            ent = [acb(0)] * 625
            for r_, c_, e in aw_entries(w):
                ent[25 * r_ + c_] = self.W[e]
            self.AWM.append(acb_mat(25, 25, ent))

    def rho(self, dv):
        """rho = (1/25) sum_z d(z) D_z^dag; D_z^dag[col,row] = conj(w^e)."""
        ent = [acb(0)] * 625
        for z in F:
            dz = dv[z]
            for r_, c_, e in self.DZ[z]:
                ent[25 * c_ + r_] += dz * self.W[(-e) % 5]
        return acb_mat(25, 25, ent) * acb(fmpq(1, 25))

    def __call__(self, par, jac):
        """par = [s, t, q] (arb balls); returns F (3), p (3900), J (3x3 or None), extras (vA, tr rho^3)."""
        d, dd = {(0, 0, 0, 0): acb(1)}, {(0, 0, 0, 0): [acb(0)] * 3}
        for z, c in self.tab.items():
            th = arb(c[0]) + sum(arb(c[k + 1]) * par[k] for k in range(3))
            d[z] = self.r * acb(0, th).exp()
            dd[z] = [acb(0, arb(c[k + 1])) * d[z] for k in range(3)]
        ps, pj = [], []
        for _, terms in ROWS:
            acc = acb(1)
            accd = [acb(0)] * 3
            for z, c in terms:
                if z == (0, 0, 0, 0):
                    continue
                acc += self.W[c] * d[z]
                if jac:
                    for k in range(3):
                        accd[k] += self.W[c] * dd[z][k]
            ps.append(acc.real / 25)
            pj.append([a.real / 25 for a in accd])
        S3, SY = acb(0), acb(0)
        S3d, SYd = [acb(0)] * 3, [acb(0)] * 3
        for z in F:
            z2, z3 = sc(2, z), sc(3, z)
            S3 += d[z] ** 2 * d[z3]
            SY += d[z] ** 3 * d[z2]
            if jac:
                for k in range(3):
                    S3d[k] += 2 * d[z] * d[z3] * dd[z][k] + d[z] ** 2 * dd[z3][k]
                    SYd[k] += 3 * d[z] ** 2 * d[z2] * dd[z][k] + d[z] ** 3 * dd[z2][k]
        M3, Y = S3.real / 25, SY.real / 25
        E3 = sum(p ** 3 for p in ps) - arb(6) / 5 * (1 + M3)
        E4 = sum(p ** 4 for p in ps) - (24 + 96 * M3 + 96 * Y + arb(96) / 13) / 250
        rho = self.rho(d)
        rhod = [self.rho({z: dd[z][k] for z in F}) for k in range(3)] if jac else []
        vAc, vA = acb(0), arb(0)
        vAcd = [acb(0)] * 3
        for Aw in self.AWM:
            X = Aw * rho
            X2 = X * X
            vAc += (X2 * X).trace()
            vA += X.trace().real ** 3
            if jac:
                for k in range(3):
                    vAcd[k] += 3 * (X2 * (Aw * rhod[k])).trace()
        vAc, vA = vAc.real / 25, vA / 25
        tr3 = (rho * rho * rho).trace().real
        Fv = [E3, E4, vAc - M3]
        J = None
        if jac:
            J = [[3 * sum(p ** 2 * pj[i][k] for i, p in enumerate(ps)) - arb(6) / 125 * S3d[k].real for k in range(3)],
                 [4 * sum(p ** 3 * pj[i][k] for i, p in enumerate(ps)) - arb(96) / 6250 * (S3d[k].real + SYd[k].real)
                  for k in range(3)],
                 [vAcd[k].real / 25 - S3d[k].real / 25 for k in range(3)]]
        return Fv, ps, J, (vA, tr3, M3, vAc, rho)


def inv3(M):
    a = np.array(M, float)
    return np.linalg.inv(a)


def part1():
    print("== Part 1 (RIGOROUS ball arithmetic, Krawczyk in 3 variables) ==", flush=True)
    flint.ctx.prec = 160
    ev = Ev()
    c = [fmpq(0)] * 3
    for it in range(4):
        Fv, _, J, _ = ev([arb(x) for x in c], True)
        Jm = np.array([[float(J[i][k].mid()) for k in range(3)] for i in range(3)])
        Jinv = np.linalg.inv(Jm)
        # quasi-Newton step: float inverse Jacobian, high-precision residual
        c = [(arb(c[i]) - sum(arb(float(Jinv[i, k])) * Fv[k].mid() for k in range(3))).mid() for i in range(3)]
        c = [fmpq(int((x * 2 ** 110).floor().unique_fmpz()), 2 ** 110) for x in c]
        print(f"  Newton {it}: max|F| ~ {max(abs(float(Fv[i].mid())) for i in range(3)):.2e}", flush=True)
    Fc, _, Jc, _ = ev([arb(x) for x in c], True)
    Jm = np.array([[float(Jc[i][k].mid()) for k in range(3)] for i in range(3)])
    Yf = np.linalg.inv(Jm)
    Yq = [[fmpq(int(round(Yf[i, k] * 2 ** 40)), 2 ** 40) for k in range(3)] for i in range(3)]
    rad = fmpq(1, 2 ** 60)
    X = [arb(x - rad).union(arb(x + rad)) for x in c]
    Fx, psX, JX, ext = ev(X, True)
    K, rown, inside = [], [], True
    for i in range(3):
        val = arb(c[i]) - sum(arb(Yq[i][k]) * Fc[k] for k in range(3))
        nrm = arb(0)
        for j in range(3):
            mij = (1 if i == j else 0) - sum(arb(Yq[i][k]) * JX[k][j] for k in range(3))
            val += mij * (X[j] - arb(c[j]))
            nrm += abs(mij)
        K.append(val)
        rown.append(nrm)
        inside = inside and (K[i].lower() > X[i].lower()) and (K[i].upper() < X[i].upper())
    detY = (Yq[0][0] * (Yq[1][1] * Yq[2][2] - Yq[1][2] * Yq[2][1]) - Yq[0][1] * (Yq[1][0] * Yq[2][2] - Yq[1][2] * Yq[2][0])
            + Yq[0][2] * (Yq[1][0] * Yq[2][1] - Yq[1][1] * Yq[2][0]))
    print(f"  centre (s,t,q) ~ ({float(c[0]):.6e}, {float(c[1]):.6e}, {float(c[2]):.6e}); box radius 2^-60")
    print(f"  |F(centre)| <= {max(float(abs(f).upper()) for f in Fc):.2e}")
    print(f"  preconditioner Y exact dyadic, det Y = {float(detY):.6g} (nonzero: {detY != 0})")
    print(f"  row norms of I - Y J(X): upper bounds {[float(v.upper()) for v in rown]} (< 1: {all(v < 1 for v in rown)})")
    print(f"  Krawczyk K(X) strictly inside X: {inside}")
    assert detY != 0 and inside and all(v < 1 for v in rown)
    pmin = min(psX, key=lambda p: float(p.lower()))
    print(f"  over the whole box: min of 3900 stabilizer probabilities >= {float(pmin.lower()):.10f}; > 0: {pmin > 0}")
    assert all(p > 0 for p in psX)
    vA, tr3, M3, vAc, rho = ext
    print(f"  over the whole box: v_A in [{float(vA.lower()):.10f}, {float(vA.upper()):.10f}]  (> 1: {vA > 1})")
    print(f"  over the whole box: tr rho^3 in [{float(tr3.lower()):.10f}, {float(tr3.upper()):.10f}]  (< 1: {tr3 < 1})")
    print(f"  over the whole box: M3 in [{float(M3.lower()):.10f}, {float(M3.upper()):.10f}], v_Ac in "
          f"[{float(vAc.lower()):.10f}, {float(vAc.upper()):.10f}]")
    sp = sum(psX)
    print(f"  sanity: sum of 3900 probabilities in [{float(sp.lower()):.15f}, {float(sp.upper()):.15f}] (= 156)")
    assert vA > 1 and tr3 < 1
    print("  => (R1)-(R4) + (R5': v_Ac = M3) have a solution with all p > 0; it has v_A > 1 and tr rho^3 < 1.")
    return c


def part2(c):
    print("== Part 2 (float diagnostics, NOT claims) ==")
    with open(DATA) as fh:
        data = json.load(fh)
    th = np.array(data["theta0_num_over_2^40"], float) / 2 ** 40
    th = th + sum(float(c[k]) * np.array(data["u_num_over_2^20"][k], float) / 2 ** 20 for k in range(3))
    g = S1.full(th)
    ev = np.linalg.eigvalsh(g["rho"])
    f = (S1.FM @ S1.dvec(th)).real
    print(f"  M3={g['M3']:.6f} Y={g['Y']:.6f} vA={g['vA']:.6f} vAc={g['vAc']:.6f}; eigenvalues of rho in "
          f"[{ev.min():.4f}, {ev.max():.4f}], tr rho^3={np.sum(ev**3):.6f}")
    print(f"  Wigner values f(w)=tr rho A_w in [{f.min():.4f}, {f.max():.4f}] (density operators: [-1,1]); "
          f"argmax w = {F[int(np.argmax(f))]}; #|f|>1: {int(np.sum(np.abs(f) > 1))}")
    print(f"  (B_rho) check: tr rho^3 - [1 + (3 M3 - vA - 2 vAc)/2] = {np.sum(ev**3) - 1 - (3*g['M3']-g['vA']-2*g['vAc'])/2:.2e}")
    with open("analysis/aletheia_c13-stab-moments_linecons_data.json") as fh:
        th13 = np.array(json.load(fh)["theta0_num_over_2^40"], float) / 2 ** 40
    f13 = (S1.FM @ S1.dvec(th13)).real
    print(f"  c13 Theorem D witness (theta0): max_w f(w) = {f13.max():.4f} at w = {F[int(np.argmax(f13))]}, "
          f"v_A = {np.sum(f13**3)/25:.4f}")


def main():
    t0 = time.process_time()
    part0()
    if not os.path.exists(DATA) or "--remake" in sys.argv:
        make_data()
    c = part1()
    print(f"CPU {time.process_time()-t0:.0f}s", flush=True)
    part2(c)
    print(f"total CPU {time.process_time()-t0:.0f}s")


if __name__ == "__main__":
    main()
