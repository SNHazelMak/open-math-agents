"""c15 exploration (floating diagnostics only, not a proof step).

Multi-start local maximisation of tr(sigma^3) over flat Hermitian trace-one sigma (312-dim torus).
Starts: (a) uniform random phases; (b) flat replacements of the Alltop state and of random local P-minimisers
(random phases at zero characteristic values); (c) the c14 Theorem W witness phases.
Also runs an R6-penalised variant: maximise tr sigma^3 - mu * sum_w (f(w)-1)_+^2.
Budget: < 5 CPU minutes, single-threaded.
"""
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import importlib

C = importlib.import_module("aletheia_c15-cubic-bridge_common")
import numpy as np
from scipy.optimize import minimize

from engine import core

T0 = time.process_time()
rng = np.random.default_rng(20261212)
BUDGET = 270.0


def neg_obj(th, mu=0.0):
    v, g = C.cubic_and_grad(th)
    if mu == 0.0:
        return -v, -g
    d = C.d_from_theta(th)
    f = C.fvals(d)
    ex = np.maximum(f - 1, 0)
    pen = (ex ** 2).sum()
    # df(w)/dtheta_z for rep z: (1/25) * 2 Re(i chi[w,z] d(z))  (pair z,-z)
    dz = d[C.REP_I]
    M = C.CHI[:, C.REP_I] * (1j * dz)[None, :]
    dfd = (2 / 25) * M.real
    gpen = 2 * (ex @ dfd)
    return -(v - mu * pen), -(g - mu * gpen)


def run(th0, mu=0.0, maxiter=3000):
    r = minimize(neg_obj, th0, args=(mu,), jac=True, method="L-BFGS-B",
                 options={"maxiter": maxiter, "gtol": 1e-10, "ftol": 1e-15, "maxcor": 30})
    return r.x, C.cubic_and_grad(r.x)[0]


def describe(th):
    d = C.d_from_theta(th)
    s = C.sigma_from_d(d)
    ev, U = np.linalg.eigh(s)
    f = C.fvals(d)
    psi = U[:, -1]
    return dict(cubic=float(np.trace(s @ s @ s).real), eig_top=[float(x) for x in ev[::-1][:4]],
                eig_min=float(ev[0]), neg_mass=float(-ev[ev < 0].sum()), fmax=float(f.max()),
                fmin=float(f.min()), P_top_eigvec=C.purity(psi))


results = []
log = []


def record(tag, th, mu=0.0):
    info = describe(th)
    info.update(tag=tag, mu=mu)
    results.append((info, th))
    line = (f"{tag:28s} mu={mu:<5g} tr s^3={info['cubic']:.10f} lam1={info['eig_top'][0]:.6f} "
            f"lam2={info['eig_top'][1]:.6f} lam_min={info['eig_min']:.5f} max f={info['fmax']:.5f} "
            f"P(top evec)={info['P_top_eigvec']:.7f}  cpu={time.process_time() - T0:.1f}s")
    log.append(line)
    print(line, flush=True)


# timing
t = time.process_time()
for _ in range(50):
    C.cubic_and_grad(rng.uniform(0, 6.3, 312))
print(f"eval+grad cost {(time.process_time() - t) / 50 * 1e3:.2f} ms", flush=True)

# (b) Alltop flat replacement
psiA = C.alltop()
thA, dA = C.flat_replacement(psiA, rng)
print("Alltop: zeros of d:", int((np.abs(dA[1:]) < 1e-9).sum()), "P =", C.purity(psiA))
record("alltop-flat (no opt)", thA)
for k in range(3):
    thA, _ = C.flat_replacement(psiA, rng)
    x, _ = run(thA)
    record(f"alltop-flat opt #{k}", x)

# (c) c14 witness
try:
    data = json.loads((HERE / "aletheia_c14-r5-cubic_certify_data.json").read_text())
    print("c14 data keys:", list(data)[:10])
except Exception as exc:  # noqa
    print("c14 witness not loaded:", exc)

# random P-minimisers (other 49/625 states) and their flat replacements
for k in range(3):
    P, psi = core.local_min(core.random_state(rng))
    # engine convention index 5*x1+x2 identical; d computed by our own D_z
    th, _ = C.flat_replacement(psi, rng)
    record(f"Pmin({P:.7f})-flat", th)
    x, _ = run(th)
    record(f"Pmin-flat opt #{k}", x)

# (a) random starts until budget
k = 0
while time.process_time() - T0 < BUDGET * 0.75:
    x, _ = run(rng.uniform(0, 2 * np.pi, 312))
    record(f"random #{k}", x)
    k += 1

# R6-penalised runs from the best unconstrained points and random
best = sorted(results, key=lambda r: -r[0]["cubic"])[:2]
for info, th in best:
    for mu in (10.0, 1000.0):
        x, _ = run(th, mu=mu)
        record(f"R6pen from {info['tag'][:14]}", x, mu=mu)
while time.process_time() - T0 < BUDGET:
    x, _ = run(rng.uniform(0, 2 * np.pi, 312), mu=1000.0)
    record("R6pen random", x, mu=1000.0)

print("\nSUMMARY")
for mu in sorted(set(r[0]["mu"] for r in results)):
    vals = sorted([r[0]["cubic"] for r in results if r[0]["mu"] == mu], reverse=True)
    print(f"mu={mu}: n={len(vals)} best tr s^3={vals[0]:.10f}; top5={[round(v, 6) for v in vals[:5]]}")
bi, bth = max(results, key=lambda r: r[0]["cubic"] if r[0]["mu"] == 0 else -1)
np.save(HERE / "aletheia_c15-cubic-bridge_explore_best.npy", bth)
pen = [r for r in results if r[0]["mu"] > 0]
if pen:
    pi, pth = max(pen, key=lambda r: r[0]["cubic"] - 1e3 * max(r[0]["fmax"] - 1, 0) ** 2)
    np.save(HERE / "aletheia_c15-cubic-bridge_explore_bestR6.npy", pth)
    print("best penalised:", pi)
print("best unconstrained:", bi)
print(f"total cpu {time.process_time() - T0:.1f}s")
