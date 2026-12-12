"""Round c14-r5-cubic, script 3: NUMERICAL continuation (no claim rests on this script).

Max-margin problem   max tau  s.t.  p_{L,k} >= tau (3900 rows), E3 = E4 = 0, v - M3 = delta
for v = v_A (problem A) or v = v_Ac (problem B), warm-started along a decreasing/increasing path of delta that
starts at the c13 Theorem D witness (delta_0 = v - M3 there) and ends at delta = 0 (the cubic orbit equality).
Prints the best margin found at each delta.  Usage: py analysis/aletheia_c14-r5-cubic_continue.py A|B nsteps maxiter [polish]
Writes analysis/aletheia_c14-r5-cubic_continue_<A|B>.json (theta at every step).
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
    prob, nsteps, maxiter = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    t0 = time.process_time()
    with open("analysis/aletheia_c13-stab-moments_linecons_data.json") as fh:
        th = np.array(json.load(fh)["theta0_num_over_2^40"], float) / 2 ** 40
    eqk = ("vA", "gA") if prob == "A" else ("vAc", "gAc")
    g = full(th)
    d0 = g[eqk[0]] - g["M3"]
    tau = g["p"].min()
    out = []
    deltas = np.linspace(d0, 0, nsteps + 1)[1:]
    if len(sys.argv) > 4 and sys.argv[4] == "polish":         # resume from the last point, nsteps runs at delta = 0
        with open(f"analysis/aletheia_c14-r5-cubic_continue_{prob}.json") as fh:
            prev = json.load(fh)
        th = np.array(prev[-1]["theta"]); tau = full(th)["p"].min(); deltas = np.zeros(nsteps)
    for delta in deltas:
        def cin(x):
            return full(x[:312])["p"] - x[312]

        def cinj(x):
            return np.hstack([full(x[:312])["Jp"], -np.ones((3900, 1))])

        def ceq(x):
            g = full(x[:312]); return np.array([g["e3"], g["e4"], g[eqk[0]] - g["M3"] - delta])

        def ceqj(x):
            g = full(x[:312])
            return np.vstack([np.append(g["g3"], 0), np.append(g["g4"], 0), np.append(g[eqk[1]] - g["gM3"], 0)])

        res = minimize(lambda x: (-x[312], np.append(np.zeros(312), -1.0)), np.append(th, tau), jac=True,
                       method="SLSQP", constraints=[{"type": "ineq", "fun": cin, "jac": cinj},
                                                    {"type": "eq", "fun": ceq, "jac": ceqj}],
                       options={"maxiter": maxiter, "ftol": 1e-12})
        th, tau = res.x[:312], res.x[312]
        g = full(th)
        ev = np.linalg.eigvalsh(g["rho"])
        print(f"delta={delta:+.4f}: eq resid {np.abs(ceq(res.x)).max():.1e}  min p={g['p'].min():+.6f}  "
              f"M3={g['M3']:.4f} vA={g['vA']:.4f} vAc={g['vAc']:.4f} tr rho^3={np.sum(ev**3):.4f} "
              f"[{res.nit} it, {res.status}]  CPU {time.process_time()-t0:.0f}s", flush=True)
        out.append({"delta": float(delta), "theta": th.tolist(), "min_p": float(g["p"].min())})
    with open(f"analysis/aletheia_c14-r5-cubic_continue_{prob}.json", "w") as fh:
        json.dump(out, fh)


if __name__ == "__main__":
    main()
