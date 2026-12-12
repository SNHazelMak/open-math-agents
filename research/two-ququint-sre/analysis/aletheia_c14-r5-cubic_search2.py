"""Round c14-r5-cubic, script 2: NUMERICAL SEARCH, penalty/soft-min continuation (no claim rests on this script).

Same problems A (v_A = M3) and B (v_Ac = M3) as script 1 (whose evaluation routine `full` is imported), but solved by
  maximise  softmin_beta(p) - (kappa/2)(E3^2 + E4^2 + E5^2) - (kappa/2) max(0, v_other - 1)^2
with L-BFGS-B over theta in R^312 and a continuation in (beta, kappa), followed by an SLSQP polish of the exact
max-margin problem.  Usage: py analysis/aletheia_c14-r5-cubic_search2.py A|B seed sigma
seed = -1 starts from the c13 Theorem D witness.  Writes analysis/aletheia_c14-r5-cubic_search2_<A|B>_<seed>.json.
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
import importlib.util, json, sys, time
import numpy as np
from scipy.optimize import minimize

_spec = importlib.util.spec_from_file_location("s1", os.path.join(os.path.dirname(__file__), "aletheia_c14-r5-cubic_search.py"))
S1 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(S1)
full = S1.full


def main():
    prob, seed, sigma = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    t0 = time.process_time()
    if seed < 0:
        with open("analysis/aletheia_c13-stab-moments_linecons_data.json") as fh:
            th = np.array(json.load(fh)["theta0_num_over_2^40"], float) / 2 ** 40
    else:
        th = np.random.default_rng(seed).normal(0, sigma, 312)
    eqk = ("vA", "gA") if prob == "A" else ("vAc", "gAc")
    bdk = ("vAc", "gAc") if prob == "A" else ("vA", "gA")

    def obj(x, beta, kappa):
        g = full(x)
        p = g["p"]
        m = p.min()
        w = np.exp(-beta * (p - m))
        sw = w.sum()
        smin = m - np.log(sw) / beta
        gs = (w / sw) @ g["Jp"]
        E = np.array([g["e3"], g["e4"], g[eqk[0]] - g["M3"]])
        JE = np.vstack([g["g3"], g["g4"], g[eqk[1]] - g["gM3"]])
        ex = max(0.0, g[bdk[0]] - 1)
        val = smin - 0.5 * kappa * (E @ E) - 0.5 * kappa * ex ** 2
        grad = gs - kappa * (E @ JE) - kappa * ex * g[bdk[1]]
        return -val, -grad

    for beta, kappa in [(300, 10), (1000, 100), (3000, 1e3), (10000, 1e4), (30000, 1e5)]:
        res = minimize(obj, th, args=(beta, kappa), jac=True, method="L-BFGS-B", options={"maxiter": 1500})
        th = res.x
        g = full(th)
        print(f"beta={beta} kappa={kappa:g}: e3={g['e3']:.2e} e4={g['e4']:.2e} v-M3={g[eqk[0]]-g['M3']:.2e} "
              f"v_other={g[bdk[0]]:.4f} min p={g['p'].min():.6f}  CPU {time.process_time()-t0:.0f}s", flush=True)

    # SLSQP polish of the exact problem
    def cin(x):
        g = full(x[:312]); return np.append(g["p"] - x[312], 1 - g[bdk[0]])

    def cinj(x):
        g = full(x[:312])
        return np.vstack([np.hstack([g["Jp"], -np.ones((3900, 1))]), np.append(-g[bdk[1]], 0)])

    def ceq(x):
        g = full(x[:312]); return np.array([g["e3"], g["e4"], g[eqk[0]] - g["M3"]])

    def ceqj(x):
        g = full(x[:312])
        return np.vstack([np.append(g["g3"], 0), np.append(g["g4"], 0), np.append(g[eqk[1]] - g["gM3"], 0)])

    g = full(th)
    res = minimize(lambda x: (-x[312], np.append(np.zeros(312), -1.0)), np.append(th, g["p"].min()), jac=True,
                   method="SLSQP", constraints=[{"type": "ineq", "fun": cin, "jac": cinj},
                                                {"type": "eq", "fun": ceq, "jac": ceqj}],
                   options={"maxiter": 300, "ftol": 1e-14})
    th2 = res.x[:312]
    g2 = full(th2)
    if np.max(np.abs(ceq(res.x))) < 1e-9 and g2["p"].min() > g["p"].min() - 1e-6:
        th, g = th2, g2
    ev = np.linalg.eigvalsh(g["rho"])
    print(f"problem {prob} seed {seed} sigma {sigma}: polish: {res.message}")
    print(f"  e3={g['e3']:.2e} e4={g['e4']:.2e} v_eq-M3={g[eqk[0]]-g['M3']:.2e}  min p={g['p'].min():.6g}  max p={g['p'].max():.6g}")
    print(f"  M3={g['M3']:.6f} Y={g['Y']:.6f} vA={g['vA']:.6f} vAc={g['vAc']:.6f} tr rho^3={np.sum(ev**3):.6f} "
          f"lambda=[{ev.min():.4f},{ev.max():.4f}]  CPU {time.process_time()-t0:.0f}s")
    with open(f"analysis/aletheia_c14-r5-cubic_search2_{prob}_{seed}.json", "w") as fh:
        json.dump({"problem": prob, "seed": seed, "sigma": sigma, "theta": th.tolist(), "min_p": float(g["p"].min()),
                   "lines": [list(z) for z in S1.LINES]}, fh)


if __name__ == "__main__":
    main()
