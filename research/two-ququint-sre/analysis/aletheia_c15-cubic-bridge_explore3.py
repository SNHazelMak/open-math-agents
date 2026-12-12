"""c15 exploration 3 (floating diagnostics only): basin-hopping around the best tr(sigma^3) maximiser and
random starts drawn as flat replacements of Haar-random pure states.  Budget < 100 CPU seconds."""
import sys
import time
from pathlib import Path

HERE = Path(__file__).parent
sys.path.insert(0, str(HERE))
import importlib

C = importlib.import_module("aletheia_c15-cubic-bridge_common")
import numpy as np
from scipy.optimize import minimize

T0 = time.process_time()
rng = np.random.default_rng(31)


def neg(th):
    v, g = C.cubic_and_grad(th)
    return -v, -g


def run(th0):
    r = minimize(neg, th0, jac=True, method="L-BFGS-B",
                 options={"maxiter": 3000, "gtol": 1e-11, "ftol": 1e-16, "maxcor": 30})
    return r.x, -r.fun, np.abs(r.jac).max()


best = np.load(HERE / "aletheia_c15-cubic-bridge_explore_best.npy")
x, v, gmax = run(best)
print(f"re-polished best: tr s^3 = {v:.13f}, max|grad| = {gmax:.2e}")
# numerical Hessian spectrum (finite differences of the analytic gradient)
h = 1e-6
H = np.zeros((312, 312))
g0 = C.cubic_and_grad(x)[1]
for i in range(312):
    e = np.zeros(312); e[i] = h
    H[i] = (C.cubic_and_grad(x + e)[1] - g0) / h
H = (H + H.T) / 2
ev = np.linalg.eigvalsh(H)
print(f"Hessian: largest 6 eigenvalues {np.round(ev[-6:], 8)}; #|ev|<1e-6: {(np.abs(ev) < 1e-6).sum()}")
np.save(HERE / "aletheia_c15-cubic-bridge_explore3_best.npy", x)

vals = []
for scale in (0.2, 0.5, 1.0):
    for _ in range(8):
        _, v2, _ = run(x + rng.normal(scale=scale, size=312))
        vals.append((scale, v2))
print("basin hopping (scale, value):", [(s, round(t, 8)) for s, t in vals])
print("max over hops:", max(t for _, t in vals), " improvement over best:", max(t for _, t in vals) - v)

hv = []
while time.process_time() - T0 < 95:
    psi = rng.normal(size=25) + 1j * rng.normal(size=25)
    th, _ = C.flat_replacement(psi / np.linalg.norm(psi), rng)
    _, v3, _ = run(th)
    hv.append(v3)
hv = np.array(hv)
print(f"Haar-flat starts: n={len(hv)}, max={hv.max():.10f}, #>0.9621={int((hv > 0.9621).sum())}")
print(f"total cpu {time.process_time() - T0:.1f}s")
