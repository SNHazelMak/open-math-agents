"""Sanity tests for twist.py (subspace dims, symmetry of cut errors, gradient)."""
import numpy as np
from twist import *

rng = np.random.default_rng(0)
sp = Subspace(H6, {}, 1.0)
print("plain H6 dim", sp.dim, "(Burnside 11056)")
print("H6 cycles", cycles(H6), "G3", cycles(G3))
d = np.exp(2j * np.pi * np.array([0, 0, 1, 1]) / 2)
sp = Subspace(H6, {0: d}, 1.0)
c = rng.normal(size=sp.dim) + 1j * rng.normal(size=sp.dim)
psi = sp.expand(c); psi /= np.linalg.norm(psi)
print("twisted dim", sp.dim, "T-invariance", np.linalg.norm(sp.T(psi) - psi))
e = PB.cut_errors(psi.reshape(SHAPE))
reps, mult = cut_orbits([H6])
print("orbits", reps, mult)
L = Loss(range(35), np.ones(35))
u, g = L.err2_grad(psi)
print("max |e - core|", np.abs(np.sqrt(u) - e).max())
dv = rng.normal(size=DIM) + 1j * rng.normal(size=DIM)
h = 1e-6
u2, _ = L.err2_grad(psi + h * dv, False)
print("fd", (u2[3] - u[3]) / h, np.vdot(g[3], dv).real)
# cut errors constant on orbits
G = group_closure([H6])
for r in reps:
    S = PB.cuts[r][0]
    vals = []
    for gg in G:
        T = frozenset(gg[s] for s in S)
        T = T if 0 in T else frozenset(range(8)) - T
        j = [i for i, cc in enumerate(PB.cuts) if frozenset(cc[0]) == T][0]
        vals.append(e[j])
    print(r, np.ptp(vals))
