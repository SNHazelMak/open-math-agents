"""Round c14-r5-cubic, script 5: NUMERICAL SEARCH (no claim rests on this script) adding the LINEAR displaced-parity
constraints  (R6)  f(w) = tr(rho A_w) <= 1  for all 625 w  (valid for every density operator: A_w is a Hermitian
unitary involution, so -1 <= tr rho A_w <= 1; the lower bound already follows from (R2) via the Wigner relation).
Mode N: (R1)-(R4)+(R6);  mode A: + v_A = M3;  mode B: + v_Ac = M3.
Max-margin SLSQP: maximise tau s.t. p_{L,k} >= tau, (1 - f(w))/25 >= tau, E3 = E4 = 0 [, v - M3 = 0].
Usage: py analysis/aletheia_c14-r5-cubic_parity.py N|A|B start maxiter   (start = c13 | B | seed integer | re_<start>)
Writes analysis/aletheia_c14-r5-cubic_parity_<mode>_<start>.json.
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


def fpart(th):
    d = S1.dvec(th)
    f = (S1.FM @ d).real
    Jw = (1j * S1.FM * d[None, :]).real
    Jw[:, 0] = 0
    return f, S1.comb(Jw)


def main():
    mode, start, maxiter = sys.argv[1], sys.argv[2], int(sys.argv[3])
    t0 = time.process_time()
    if start == "c13":
        with open("analysis/aletheia_c13-stab-moments_linecons_data.json") as fh:
            th0 = np.array(json.load(fh)["theta0_num_over_2^40"], float) / 2 ** 40
    elif start == "B":
        with open("analysis/aletheia_c14-r5-cubic_continue_B.json") as fh:
            th0 = np.array(json.load(fh)[-1]["theta"])
    elif start.startswith("re_"):                             # resume from an earlier output of this script
        with open(f"analysis/aletheia_c14-r5-cubic_parity_{mode}_{start[3:]}.json") as fh:
            th0 = np.array(json.load(fh)["theta"])
    else:
        th0 = np.random.default_rng(int(start)).normal(0, 0.5, 312)
    cache = {}

    def G(x):
        key = x[:312].tobytes()
        if key not in cache:
            cache.clear()
            g = S1.full(x[:312]); g["f"], g["Jf"] = fpart(x[:312]); cache[key] = g
        return cache[key]

    def cin(x):
        g = G(x); return np.concatenate([g["p"] - x[312], (1 - g["f"]) / 25 - x[312]])

    def cinj(x):
        g = G(x)
        return np.vstack([np.hstack([g["Jp"], -np.ones((3900, 1))]), np.hstack([-g["Jf"] / 25, -np.ones((625, 1))])])

    def ceq(x):
        g = G(x); e = [g["e3"], g["e4"]]
        if mode == "A": e.append(g["vA"] - g["M3"])
        if mode == "B": e.append(g["vAc"] - g["M3"])
        return np.array(e)

    def ceqj(x):
        g = G(x); J = [g["g3"], g["g4"]]
        if mode == "A": J.append(g["gA"] - g["gM3"])
        if mode == "B": J.append(g["gAc"] - g["gM3"])
        return np.hstack([np.array(J), np.zeros((len(J), 1))])

    x0 = np.append(th0, 0.0)
    x0[312] = cin(x0).min()
    res = minimize(lambda x: (-x[312], np.append(np.zeros(312), -1.0)), x0, jac=True, method="SLSQP",
                   constraints=[{"type": "ineq", "fun": cin, "jac": cinj}, {"type": "eq", "fun": ceq, "jac": ceqj}],
                   options={"maxiter": maxiter, "ftol": 1e-12})
    th = res.x[:312]
    g = G(res.x)
    ev = np.linalg.eigvalsh(g["rho"])
    print(f"mode {mode} start {start}: {res.message} (nit {res.nit})")
    print(f"  eq resid {np.abs(ceq(res.x)).max():.1e}  min p={g['p'].min():+.6f}  max f={g['f'].max():.4f}  "
          f"margin tau={res.x[312]:+.6f}")
    print(f"  M3={g['M3']:.4f} Y={g['Y']:.4f} vA={g['vA']:.4f} vAc={g['vAc']:.4f} tr rho^3={np.sum(ev**3):.4f} "
          f"lambda=[{ev.min():.4f},{ev.max():.4f}]  CPU {time.process_time()-t0:.0f}s")
    with open(f"analysis/aletheia_c14-r5-cubic_parity_{mode}_{start}.json", "w") as fh:
        json.dump({"theta": th.tolist(), "tau": float(res.x[312])}, fh)


if __name__ == "__main__":
    main()
