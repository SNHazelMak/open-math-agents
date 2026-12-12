"""c15 exploration 2 (floating diagnostics only, not a proof step).

l1 / top-eigenvalue problem.  For a unit psi put c(z) = <psi|D_z|psi> and l1(psi) = sum_{z != 0} |c(z)|.
For flat sigma, lambda_max(sigma) = max_psi (1 + r Re sum_{z!=0} d(z) conj c(z)) / 25, so
  Lambda := sup_{flat sigma} lambda_max(sigma) = (1 + r M1)/25,  M1 := max_psi l1(psi).
Monotone alternating ascent: psi -> aligned flat sigma -> top eigenvector of sigma.  Then L-BFGS polish
of a smoothed l1.  Also reports sum_{z!=0}|c|^3 minima for comparison (Hoelder at p = 3).
Budget: < 4 CPU minutes, single-threaded.
"""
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
rng = np.random.default_rng(15)
R = C.R


def cvec(psi):
    psi = psi / np.linalg.norm(psi)
    return C.d_from_sigma(np.outer(psi, np.conj(psi)))


def l1(psi):
    return float(np.abs(cvec(psi)[1:]).sum())


def ascend(psi, iters=400, tol=1e-13):
    last = -1
    for _ in range(iters):
        c = cvec(psi)
        ph = np.where(np.abs(c) > 1e-14, c / np.maximum(np.abs(c), 1e-300), 1.0)
        d = R * ph
        d[0] = 1.0
        s = C.sigma_from_d(d)
        ev, U = np.linalg.eigh(s)
        psi = U[:, -1]
        if ev[-1] - last < tol:
            break
        last = ev[-1]
    return psi, ev[-1]


EPS = 1e-7


def neg_smooth_l1(x):
    psi = x[:25] + 1j * x[25:]
    n2 = np.vdot(psi, psi).real
    rho = np.outer(psi, np.conj(psi)) / n2
    c = C.d_from_sigma(rho)
    a = np.sqrt(np.abs(c[1:]) ** 2 + EPS ** 2)
    val = a.sum()
    # d val / d conj(c_z) = c_z / (2 a_z);  c_z = psi^dag D_z psi / n2
    w = np.zeros(625, complex)
    w[1:] = c[1:] / (2 * a)
    # d c_z / d conj(psi) = D_z psi / n2 - c_z psi / n2 ; d conj(c_z)/d conj(psi) = D_z^dag psi / n2 - conj(c_z) psi/n2
    M = np.tensordot(np.conj(w), C.DALL, axes=(0, 0)) + np.tensordot(w, C.DDAG, axes=(0, 0))
    g = (M @ psi - (np.vdot(w, c) + np.vdot(c, w)) * psi) / n2
    G = 2 * g
    return -val, -np.concatenate([G.real, G.imag])


def polish(psi):
    r = minimize(neg_smooth_l1, np.concatenate([psi.real, psi.imag]), jac=True, method="L-BFGS-B",
                 options={"maxiter": 3000, "gtol": 1e-11, "ftol": 1e-15})
    p = r.x[:25] + 1j * r.x[25:]
    return p / np.linalg.norm(p)


# gradient check
x = rng.normal(size=50)
v, g = neg_smooth_l1(x)
e = np.zeros(50); e[3] = 1e-6
print("grad check", g[3], (neg_smooth_l1(x + e)[0] - v) / 1e-6, flush=True)

res = []
psiA = C.alltop()
print(f"Alltop: l1={l1(psiA):.10f} (exact value 120), P={C.purity(psiA):.10f}")
pa, lam = ascend(psiA)
pa = polish(pa)
res.append(("alltop", l1(pa), C.purity(pa)))
print(f"alltop -> ascend+polish: l1={l1(pa):.10f} P={C.purity(pa):.8f}", flush=True)

th = np.load(HERE / "aletheia_c15-cubic-bridge_explore_best.npy")
s = C.sigma_from_d(C.d_from_theta(th))
psi0 = np.linalg.eigh(s)[1][:, -1]
pb, lam = ascend(psi0)
pb = polish(pb)
res.append(("cubic-max top evec", l1(pb), C.purity(pb)))
print(f"cubic maximiser top evec: l1 start {l1(psi0):.8f} -> {l1(pb):.10f} P={C.purity(pb):.8f}", flush=True)

k = 0
while time.process_time() - T0 < 150:
    p, lam = ascend(core.random_state(rng))
    p = polish(p)
    res.append((f"random {k}", l1(p), C.purity(p)))
    k += 1
vals = np.array([r[1] for r in res])
order = np.argsort(-vals)
print(f"random ascents: {k}")
for i in order[:12]:
    print(f"  {res[i][0]:22s} l1={res[i][1]:.10f}  P={res[i][2]:.10f}")
print("histogram of local maxima of l1:", np.histogram(vals, bins=[110, 115, 118, 119, 120, 120.5, 121, 122.4]))
M1 = vals.max()
best = None
for name, v, P in res:
    if v == M1:
        best = name
print(f"M1 (numerical) = {M1:.10f}; 24 sqrt26 = {24 * 26 ** 0.5:.10f}; Lambda = {(1 + R * M1) / 25:.10f}")
print(f"Hoelder bridge value (1 + 24^3/M1^2)/25 = {(1 + 24 ** 3 / M1 ** 2) / 25:.10f}  vs 49/625 = {49 / 625}")

# save best psi
pbest = None
k2 = 0
for name, v, P in res:
    pass
np.save(HERE / "aletheia_c15-cubic-bridge_explore2_bestpsi.npy", pb if l1(pb) >= M1 - 1e-9 else pa)

# l3 minimisation (comparison): min sum |c|^3 ; Hoelder gives 25P-1 >= (sum|c|^3)^2/24
def neg_l3(x):
    psi = x[:25] + 1j * x[25:]
    n2 = np.vdot(psi, psi).real
    c = C.d_from_sigma(np.outer(psi, np.conj(psi)) / n2)
    a = np.abs(c[1:])
    val = (a ** 3).sum()
    w = np.zeros(625, complex)
    w[1:] = 1.5 * a * c[1:]
    M = np.tensordot(np.conj(w), C.DALL, axes=(0, 0)) + np.tensordot(w, C.DDAG, axes=(0, 0))
    g = (M @ psi - (np.vdot(w, c) + np.vdot(c, w)) * psi) / n2
    G = 2 * g
    return val, np.concatenate([G.real, G.imag])


l3 = []
while time.process_time() - T0 < 220:
    r = minimize(neg_l3, rng.normal(size=50), jac=True, method="L-BFGS-B",
                 options={"maxiter": 3000, "gtol": 1e-11, "ftol": 1e-15})
    l3.append(r.fun)
l3 = np.array(l3)
print(f"l3 minimisation: {len(l3)} starts, min sum|c|^3 = {l3.min():.10f} (Alltop 24/5 = 4.8); "
      f"#within 1e-8 of 4.8: {(np.abs(l3 - 4.8) < 1e-8).sum()}; next values {np.unique(np.round(l3, 6))[:5]}")
print(f"total cpu {time.process_time() - T0:.1f}s")
