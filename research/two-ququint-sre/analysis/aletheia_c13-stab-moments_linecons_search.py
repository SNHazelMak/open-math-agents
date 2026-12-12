"""Round c13-stab-moments (draft 2), script 5a: NUMERICAL SEARCH (no claim rests on this script) for a
flat Hermitian operator rho on C^5 (x) C^5 that satisfies the line-consistent relaxation (R1)-(R4) of draft_2 sec. 6:
  (R1) d(z) = tr(rho D_z): d(0)=1, d(-z)=conj d(z), |d(z)|^2 = 1/26 (z != 0)   [built in: d = r e^{i theta}]
  (R2) p_{L,k} = tr(rho Pi_{L,k}) >= 0 for all 3900 stabilizer projectors
  (R3) sum_{L,k} p^3 = (6/5)(1 + M3),          M3 = (1/25) sum_z d(z)^2 d(3z)
  (R4) sum_{L,k} p^4 = (24+96 M3+96 Y+24 P+72 C)/250,  Y = (1/25) sum_z d(z)^3 d(2z), P = C = 1/13.
Parameters: two phases (alpha_l, beta_l) per projective line l = <z>: d(z)=r e^{i alpha}, d(2z)=r e^{i beta}.
Output: analysis/aletheia_c13-stab-moments_linecons_data.json with dyadic phases theta0 (numerators over 2^40)
and two dyadic search directions u1, u2 (numerators over 2^20) used by the certifying script 5b.
Run (from research/two-ququint-sre): py analysis/aletheia_c13-stab-moments_linecons_search.py
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
import itertools, json, time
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
    rows = []                                             # (L index, [(z, [k,z]) for z in L])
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
R = 1 / np.sqrt(26)
LZ = np.array([[IDX[sc(j, z)] for j in (1, 2, 3, 4)] for z in LINES])
I2 = np.array([IDX[sc(2, z)] for z in F])
I3 = np.array([IDX[sc(3, z)] for z in F])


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
    e3 = np.sum(p ** 3) - 1.2 * (1 + M3)
    g3 = (3 * p ** 2) @ Jp - 1.2 / 25 * comb(dS3)
    e4 = np.sum(p ** 4) - (24 + 96 * M3 + 96 * Y + 24 / 13 + 72 / 13) / 250
    g4 = (4 * p ** 3) @ Jp - 96 / 250 / 25 * (comb(dS3) + comb(dSY))
    return e3, g3, e4, g4, p, Jp


def main():
    t0 = time.process_time()
    print("theta = 0 (d = r constant): e3, e4, min p =", *[round(float(v), 6) for v in (full(np.zeros(312))[0], full(np.zeros(312))[2], full(np.zeros(312))[4].min())])
    # start: small random phases (seed 2, sigma 0.35); stage = maximise the margin t subject to
    # p >= t on all 3900 rows and e3 = e4 = 0 (SLSQP).  Of six (seed, sigma) trials run during the round,
    # this one gave the largest margin; others ended at local optima with margins in [-4e-4, 7e-4].
    th0 = np.random.default_rng(2).normal(0, 0.35, 312)
    f = full(th0)
    def cin(x): return full(x[:312])[4] - x[312]
    def cinj(x): return np.hstack([full(x[:312])[5], -np.ones((3900, 1))])
    def ceq(x): g = full(x[:312]); return np.array([g[0], g[2]])
    def ceqj(x): g = full(x[:312]); return np.vstack([np.append(g[1], 0), np.append(g[3], 0)])
    x0 = np.append(th0, f[4].min())
    r2 = minimize(lambda x: (-x[312], np.append(np.zeros(312), -1.0)), x0, jac=True, method="SLSQP",
                  constraints=[{"type": "ineq", "fun": cin, "jac": cinj}, {"type": "eq", "fun": ceq, "jac": ceqj}],
                  options={"maxiter": 1500})
    th = r2.x[:312]
    f = full(th)
    print(f"stage 2 (max margin s.t. e3=e4=0): {r2.message}; e3={f[0]:.3g} e4={f[2]:.3g} min p={f[4].min():.6g}  CPU {time.process_time()-t0:.0f}s")
    u1 = f[1] / np.linalg.norm(f[1]); u2 = f[3] - (f[3] @ u1) * u1; u2 /= np.linalg.norm(u2)
    data = {"theta0_num_over_2^40": [int(round(t * 2 ** 40)) for t in th],
            "u1_num_over_2^20": [int(round(t * 2 ** 20)) for t in u1],
            "u2_num_over_2^20": [int(round(t * 2 ** 20)) for t in u2],
            "lines": [list(z) for z in LINES]}
    with open("analysis/aletheia_c13-stab-moments_linecons_data.json", "w") as fh:
        json.dump(data, fh)
    print(f"saved data json; total CPU {time.process_time()-t0:.0f}s")


if __name__ == "__main__":
    main()

