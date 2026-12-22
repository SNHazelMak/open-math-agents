"""Central-difference check of the analytic gradient in complex_search.loss_grad (numerical)."""
import numpy as np
import complex_search as cs

rng = np.random.default_rng(1)
psi = cs.proj(rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8), cs.MU); psi /= np.linalg.norm(psi)
phi = cs.proj(rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8), np.conj(cs.MU)); phi /= np.linalg.norm(phi)
L, gp, gf = cs.loss_grad(psi, phi)
e = 1e-5
for name, which in (('psi', 0), ('phi', 1)):
    d = rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8); d /= np.linalg.norm(d)
    if which == 0:
        Lp = cs.loss_grad(psi + e * d, phi)[0]; Lm = cs.loss_grad(psi - e * d, phi)[0]; an = 2 * np.vdot(gp, d).real
    else:
        Lp = cs.loss_grad(psi, phi + e * d)[0]; Lm = cs.loss_grad(psi, phi - e * d)[0]; an = 2 * np.vdot(gf, d).real
    fd = (Lp - Lm) / (2 * e)
    print(f'{name}: finite-difference {fd:.10f}  analytic {an:.10f}  rel.diff {abs(fd - an) / abs(an):.2e}')
