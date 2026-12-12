"""Refine the h6 LU-twisted fit of the incumbent, gauge-fix it, round the twist, and project onto V(D, mu)."""
import sys
import numpy as np
from twist import *
from fit_lu import polar_fit, gauge, monodromy

src = sys.argv[1]
psi = np.load(src).ravel()
psi /= np.linalg.norm(psi)
Us = list(np.load("fit_h6.npy"))
rng = np.random.default_rng(0)
a, f, Us = polar_fit(psi, H6, rng, sweeps=300, Us=Us)
print("refined overlap", a)
np.save("fit_h6_refined.npy", np.array(Us))
A, diag = gauge(Us, H6)
psig = apply_local(psi, {i: A[i] for i in range(N)}).ravel()
print("norm after gauge", np.linalg.norm(psig))
# check: T_gauge psig ~ f psig
Tg = apply_local(apply_perm(psig, H6), {s: np.diag(d) for s, d in diag.items()}).ravel()
print("gauge-form overlap", abs(np.vdot(psig, Tg)))
rd = {}
for s, lam in diag.items():
    r = lam / lam[0]
    k = np.round(np.angle(r) / (2 * np.pi / 12)).astype(int) % 12
    print("site", s, "angles/2pi", np.round(np.angle(lam) / 2 / np.pi, 4), "rounded k/12", k)
    rd[s] = np.exp(2j * np.pi * k / 12)
orb = Orbits(H6, rd)
mus = np.exp(2j * np.pi * np.arange(72) / 72)
wts = orb.spectrum_weights(psig, mus)
order = np.argsort(-wts)[:6]
for j in order:
    sp = orb.subspace(mus[j])
    print("mu k/72", j, "weight", round(wts[j], 4), "dim", sp.dim)
j = order[0]
sp = orb.subspace(mus[j])
c = sp.reduce(psig)
proj = sp.expand(c / np.linalg.norm(c))
print("projected max_err", PB.metrics(proj.reshape(SHAPE))["max_err"])
print("lemma11 violations", lemma11_violations(H6, rd, mus[j])[:5])
np.savez("seed_inc_h6.npz", c=c, k=np.array([np.round(np.angle(v) / (2 * np.pi / 12)).astype(int) % 12 for v in rd.values()]),
         sites=np.array(list(rd.keys())), mu_k=j, A=np.array(A))
