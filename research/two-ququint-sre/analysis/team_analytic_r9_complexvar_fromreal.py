"""Team analytic r9: complex LM started at the real local optimum (team_analytic_r7_lmbest.npy),
phi = conj(psi), plus noise, with row-gauge rebalancing between LM passes (the (C*)^5 row torus
psi(k,.) -> l_k psi(k,.), phi(k,.) -> phi(k,.)/l_k preserves all equations).  Floating point only.
Run from research/two-ququint-sre:  py analysis/team_analytic_r9_complexvar_fromreal.py
"""
import os, sys
os.environ["OMP_NUM_THREADS"] = "1"
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import least_squares
from team_analytic_r9_complexvar import realF, realJ, D

psi0 = np.load("analysis/team_analytic_r7_lmbest.npy")
if np.isrealobj(psi0) and psi0.size == 2 * D:
    psi0 = psi0[:D] + 1j * psi0[D:]
psi0 = psi0.reshape(-1)[:D]
psi0 = psi0 / np.linalg.norm(psi0)


def pack(psi, phi):
    z = np.r_[psi, phi]; return np.r_[z.real, z.imag]


def unpack(x):
    z = x[:2 * D] + 1j * x[2 * D:]; return z[:D], z[D:]


def balance(x):
    psi, phi = unpack(x); psi = psi.copy(); phi = phi.copy()
    for k in range(5):
        a = np.linalg.norm(psi[5 * k:5 * k + 5]); b = np.linalg.norm(phi[5 * k:5 * k + 5])
        if a > 0 and b > 0:
            l = np.sqrt(b / a); psi[5 * k:5 * k + 5] *= l; phi[5 * k:5 * k + 5] /= l
    return pack(psi, phi)


x0 = pack(psi0, psi0.conj())
print("real optimum, complex residual^2 =", float(np.sum(realF(x0) ** 2)))
rng = np.random.default_rng(7)
res = []
for trial in range(60):
    x = x0 + (0 if trial == 0 else 0.05) * rng.normal(size=x0.size)
    for p in range(6):
        r = least_squares(realF, x, jac=realJ, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=2000)
        x = balance(r.x)
    res.append(float(np.sum(realF(x) ** 2)))
res = np.sort(res)
print("from real optimum (+noise), after LM with row-gauge rebalancing: min %.4e, sorted:" % res[0], res[:10])
