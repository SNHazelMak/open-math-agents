"""Round c14-r5-cubic, script 1: NUMERICAL SEARCH (no claim rests on this script).

Looks for flat Hermitian trace-one rho on C^5 (x) C^5 (d(z) = tr rho D_z = r e^{i theta_z}, r = 26^{-1/2}) with
  (R2) all 3900 stabilizer probabilities p_{L,k} >= tau  (tau maximised),
  (R3), (R4) the GNW t=3,4 identities with line-local M3, Y (as in c13 draft_2 sec. 6),
and ONE of the two non-Householder t=3 orbit equalities
  problem A (= R5):  v_A  = M3,   v_A  = tr R(A) rho^{x3}  = (1/25) sum_w f(w)^3,  f(w) = tr(rho A_w),
  problem B (= R5'): v_Ac = M3,   v_Ac = tr R(Ac) rho^{x3} = (1/25) sum_w tr((A_w rho)^3),
where A_w = (1/25) sum_z w^{[w,z]} D_z (displaced parity), plus the pure-state spectral bound on the OTHER class
(|v| <= 1; only the upper bound is imposed, the lower one is implied by tr rho^3 <= 1, see draft_1 Lemma 2).
Usage: py analysis/aletheia_c14-r5-cubic_search.py A|B seed sigma [maxiter]
seed = -1 starts from the c13 Theorem D witness (theta0 of analysis/aletheia_c13-stab-moments_linecons_data.json).
Writes analysis/aletheia_c14-r5-cubic_search_<A|B>_<seed>.json (float theta, 312 numbers) and prints diagnostics.
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
import itertools, json, sys, time
import numpy as np
from scipy.optimize import minimize

F = list(itertools.product(range(5), repeat=4))          # z = (a1, a2, b1, b2)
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
    rows = []
    for li, L in enumerate(Ls):
        seenc = set()
        for k in F:
            ch = tuple(symp(k, z) for z in L)
            if ch not in seenc:
                seenc.add(ch)
                rows.append((li, list(zip(L, ch))))
    assert len(lines) == 156 and len(Ls) == 156 and len(rows) == 3900
    return lines, Ls, rows


LINES, LS, ROWS = geometry()
W5 = np.exp(2j * np.pi / 5)
A = np.zeros((3900, 625), complex)
for i, (_, terms) in enumerate(ROWS):
    for z, c in terms:
        A[i, IDX[z]] = W5 ** c / 25
FM = np.array([[W5 ** symp(w, z) for z in F] for w in F]) / 25      # f = Re(FM d)
R = 1 / np.sqrt(26)
LZ = np.array([[IDX[sc(j, z)] for j in (1, 2, 3, 4)] for z in LINES])
I2 = np.array([IDX[sc(2, z)] for z in F])
I3 = np.array([IDX[sc(3, z)] for z in F])


def weyl1(a, b):
    X = np.roll(np.eye(5), 1, axis=0)
    Z = np.diag([W5 ** x for x in range(5)])
    return W5 ** ((3 * a * b) % 5) * np.linalg.matrix_power(X, a) @ np.linalg.matrix_power(Z, b)


DW = np.array([np.kron(weyl1(z[0], z[2]), weyl1(z[1], z[3])) for z in F])   # D_z
DDAG = DW.conj().transpose(0, 2, 1)
AW = np.einsum("wz,zab->wab", FM, DW)                                       # A_w = (1/25) sum w^{[w,z]} D_z


def dvec(th):
    a, b = th[:156], th[156:]
    d = np.zeros(625, complex)
    d[0] = 1
    d[LZ[:, 0]] = R * np.exp(1j * a); d[LZ[:, 3]] = R * np.exp(-1j * a)
    d[LZ[:, 1]] = R * np.exp(1j * b); d[LZ[:, 2]] = R * np.exp(-1j * b)
    return d


def comb(G):
    return np.concatenate([G[..., LZ[:, 0]] - G[..., LZ[:, 3]], G[..., LZ[:, 1]] - G[..., LZ[:, 2]]], axis=-1)


def full(th):
    d = dvec(th)
    p = (A @ d).real
    Jw = (1j * A * d[None, :]).real
    Jw[:, 0] = 0
    Jp = comb(Jw)
    S3 = (d ** 2 * d[I3]).sum(); SY = (d ** 3 * d[I2]).sum()
    dS3 = (1j * (2 * d ** 2 * d[I3] + d[I2] ** 2 * d)).real; dS3[0] = 0
    dSY = (1j * (3 * d ** 3 * d[I2] + d[I3] ** 3 * d)).real; dSY[0] = 0
    M3, Y = S3.real / 25, SY.real / 25
    gM3 = comb(dS3) / 25
    e3 = np.sum(p ** 3) - 1.2 * (1 + M3)
    g3 = (3 * p ** 2) @ Jp - 1.2 * gM3
    e4 = np.sum(p ** 4) - (24 + 96 * M3 + 96 * Y + 24 / 13 + 72 / 13) / 250
    g4 = (4 * p ** 3) @ Jp - 96 / 250 / 25 * (comb(dS3) + comb(dSY))
    # anti-identity class A
    f = (FM @ d).real
    vA = np.sum(f ** 3) / 25
    Jf = (1j * FM * d[None, :]).real; Jf[:, 0] = 0
    gA = comb((3 * f ** 2 / 25) @ Jf)
    # class Ac
    rho = np.einsum("z,zab->ab", d, DDAG) / 25
    X = AW @ rho
    X2 = X @ X
    vAc = np.einsum("wab,wba->", X2, X).real / 25
    H = 3 * np.einsum("wab,wbc->ac", X2, AW) / 25                         # sum_w A rho A rho A
    trHD = np.einsum("ab,zba->z", H, DDAG)
    gz = (1j * d * trHD / 25).real; gz[0] = 0
    gAc = comb(gz)
    return dict(e3=e3, g3=g3, e4=e4, g4=g4, p=p, Jp=Jp, M3=M3, Y=Y, gM3=gM3, vA=vA, gA=gA, vAc=vAc, gAc=gAc, rho=rho)


def selftest():
    rng = np.random.default_rng(5)
    th = rng.normal(0, 1, 312)
    g = full(th)
    # direct permutation formula for class values, as in c13 linecons Part 2
    rho = g["rho"]
    Am = np.array([[3, 4, 4], [4, 3, 4], [4, 4, 3]])
    ys = np.array(list(itertools.product(range(25), repeat=3)))
    yq = np.stack([ys // 5, ys % 5], axis=-1)                               # (n, 3 copies, 2 qudits)
    vals = []
    for perm in [(0, 1, 2), (1, 2, 0)]:
        O = Am[:, list(perm)] % 5
        Oy = np.einsum("ij,njk->nik", O, yq) % 5
        Oi = Oy[..., 0] * 5 + Oy[..., 1]
        vals.append(np.sum(rho[ys[:, 0], Oi[:, 0]] * rho[ys[:, 1], Oi[:, 1]] * rho[ys[:, 2], Oi[:, 2]]))
    err = max(abs(vals[0] - g["vA"]), abs(vals[1] - g["vAc"]))
    ev = np.linalg.eigvalsh(rho)
    c3 = abs(np.sum(ev ** 3) - (1 + 0.5 * (3 * g["M3"] - g["vA"] - 2 * g["vAc"])
                                 + 0.5 * (5 * np.sum(g["p"] ** 3) - 6 - 6 * g["M3"])))
    # finite-difference gradient check
    h = 1e-6
    e = np.zeros(312); e[7] = h; e[200] = -h
    gp, gm = full(th + e), full(th - e)
    fd = max(abs((gp[k] - gm[k]) / (2 * h) - g[gk] @ (e / h)) for k, gk in
             (("e3", "g3"), ("e4", "g4"), ("vA", "gA"), ("vAc", "gAc"), ("M3", "gM3")))
    print(f"selftest: |class values (direct) - formulas| = {err:.1e}; (B_rho) identity residual = {c3:.1e}; "
          f"grad FD err = {fd:.1e}")
    assert err < 1e-10 and c3 < 1e-10 and fd < 1e-6


def main():
    prob, seed, sigma = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    maxiter = int(sys.argv[4]) if len(sys.argv) > 4 else 600
    t0 = time.process_time()
    selftest()
    if seed < 0:
        with open("analysis/aletheia_c13-stab-moments_linecons_data.json") as fh:
            th0 = np.array(json.load(fh)["theta0_num_over_2^40"], float) / 2 ** 40
    else:
        th0 = np.random.default_rng(seed).normal(0, sigma, 312)
    eqk = ("vA", "gA") if prob == "A" else ("vAc", "gAc")
    bdk = ("vAc", "gAc") if prob == "A" else ("vA", "gA")
    cache = {}

    def G(x):
        key = x[:312].tobytes()
        if key not in cache:
            cache.clear(); cache[key] = full(x[:312])
        return cache[key]

    def cin(x):
        g = G(x); return np.append(g["p"] - x[312], 1 - g[bdk[0]])

    def cinj(x):
        g = G(x)
        return np.vstack([np.hstack([g["Jp"], -np.ones((3900, 1))]), np.append(-g[bdk[1]], 0)])

    def ceq(x):
        g = G(x); return np.array([g["e3"], g["e4"], g[eqk[0]] - g["M3"]])

    def ceqj(x):
        g = G(x)
        return np.vstack([np.append(g["g3"], 0), np.append(g["g4"], 0), np.append(g[eqk[1]] - g["gM3"], 0)])

    g = G(np.append(th0, 0))
    print(f"start: e3={g['e3']:.3g} e4={g['e4']:.3g} v-M3={g[eqk[0]]-g['M3']:.3g} min p={g['p'].min():.4g}")
    x0 = np.append(th0, g["p"].min())
    res = minimize(lambda x: (-x[312], np.append(np.zeros(312), -1.0)), x0, jac=True, method="SLSQP",
                   constraints=[{"type": "ineq", "fun": cin, "jac": cinj}, {"type": "eq", "fun": ceq, "jac": ceqj}],
                   options={"maxiter": maxiter, "ftol": 1e-12})
    th = res.x[:312]
    g = full(th)
    ev = np.linalg.eigvalsh(g["rho"])
    print(f"problem {prob} seed {seed} sigma {sigma}: {res.message} (nit {res.nit})")
    print(f"  e3={g['e3']:.2e} e4={g['e4']:.2e} v_eq-M3={g[eqk[0]]-g['M3']:.2e}  min p={g['p'].min():.6g}  max p={g['p'].max():.6g}")
    print(f"  M3={g['M3']:.6f} Y={g['Y']:.6f} vA={g['vA']:.6f} vAc={g['vAc']:.6f} tr rho^3={np.sum(ev**3):.6f} "
          f"lambda=[{ev.min():.4f},{ev.max():.4f}]  CPU {time.process_time()-t0:.0f}s")
    with open(f"analysis/aletheia_c14-r5-cubic_search_{prob}_{seed}.json", "w") as fh:
        json.dump({"problem": prob, "seed": seed, "sigma": sigma, "theta": th.tolist(), "min_p": float(g["p"].min()),
                   "lines": [list(z) for z in LINES]}, fh)


if __name__ == "__main__":
    main()
