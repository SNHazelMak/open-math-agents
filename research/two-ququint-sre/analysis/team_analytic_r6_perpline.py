"""Team analytic r6: partial sums over the 125-point subgroup l^perp for an isotropic line l = <z>.
For z = (u,v) = (0,0,1,0) (W_z = Z on qudit 1), l^perp = {u1 = 0}. Question: is
min_psi G(psi), G = sum_{w in l^perp, w != 0} |c(w)|^4, larger than the uniform-SIC value 124/676?
If yes, S = (1/31) sum_l G_l >= (156/31) G_min would beat 12/13. Floating-point exploration only."""
import numpy as np
from scipy.optimize import minimize
from engine.core import char, OM, SHIFT, SHIFTNEG, N, _R, random_state, to_x, to_psi, alltop_f25
pts = np.array([(a, b) for a in range(5) for b in range(5)])
MASK = np.zeros((25, 25))
for iu, u in enumerate(pts):
    if u[0] == 0:
        MASK[iu, :] = 1
MASK[0, 0] = 0

def vg(x, mask=MASK):
    psi = x[:N] + 1j * x[N:]
    n2 = float(np.vdot(psi, psi).real)
    c = char(psi); a2 = np.abs(c) ** 2
    P = float((mask * a2 ** 2).sum())
    Dm = mask * a2 * np.conj(c)
    A = Dm @ OM
    t1 = (A * psi[None, :])[_R, SHIFTNEG].sum(0)
    t2 = (np.conj(A) * psi[SHIFT]).sum(0)
    d = 2 * (t1 + t2)
    F = P / n2 ** 4
    g = 2 * (d / n2 ** 4 - 4 * P * psi / n2 ** 5)
    return F, np.concatenate([g.real, g.imag])

def G(psi, mask=MASK):
    c = char(psi / np.linalg.norm(psi)); return float((mask * np.abs(c) ** 4).sum())

if __name__ == "__main__":
    # gradient check
    rng = np.random.default_rng(0); x = to_x(random_state(rng)); f0, g0 = vg(x)
    e = np.zeros(50); e[3] = 1e-6; print("grad check", (vg(x + e)[0] - vg(x - e)[0]) / 2e-6, g0[3])
    print("SIC-uniform value 124/676 =", 124 / 676, " Alltop G:", G(alltop_f25()))
    best = 9
    for k in range(200):
        r = minimize(vg, to_x(random_state(rng)), jac=True, method="L-BFGS-B", options={"maxiter": 3000, "gtol": 1e-11, "ftol": 1e-15})
        v = G(to_psi(r.x))
        if v < best: best = v; print(k, "new min G", v)
    print("min G over 200 starts:", best, " ratio to 124/676:", best / (124 / 676))
