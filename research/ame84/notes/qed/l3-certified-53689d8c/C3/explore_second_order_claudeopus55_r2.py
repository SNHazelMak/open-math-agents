"""EXPLORATION (numerical): second-order obstruction on the extra first-order directions.
For unit w in span(extra classes) and small t, sum over the satisfied part of I0 of e_C^2 along
exp(i t H_w) phi behaves like t^4 |q(w)|^2; we sample w and report min / max of that ratio, and
the 0127/0235 defect along the best direction."""
import sys, numpy as np
from scipy.linalg import expm
sys.argv = sys.argv[:1] + ["0127", "I0"] if len(sys.argv) < 3 else sys.argv
exec(open("explore_extra_claudeopus55_r2.py").read().split("for ci in range")[0])
rng = np.random.default_rng(1)
t = 0.03
best = None
res = []
dirs = [rng.normal(size=len(Hs)) for _ in range(300)]
if len(Hs) == 2:
    dirs = [np.array([np.cos(a), np.sin(a)]) for a in np.linspace(0, np.pi, 181)]
for w in dirs:
    w = w / np.linalg.norm(w)
    Uop = expm(1j * t * sum(c * H for c, H in zip(w, Hs)))
    psi = (Phi @ Uop.T).reshape(-1)
    s = sum(cut_err2(psi, c) for c in sat) / t ** 4
    res.append(s)
    if best is None or s < best[0]:
        best = (s, w)
print(f"t={t}: min ratio {min(res):.4f}, max ratio {max(res):.4f}, best direction {np.round(best[1], 4)}")
for tt in (0.05, 0.1, 0.2, 0.4):
    Uop = expm(1j * tt * sum(c * H for c, H in zip(best[1], Hs)))
    psi = (Phi @ Uop.T).reshape(-1)
    print(" t", tt, {c: round(cut_err2(psi, c), 6) for c in R.TESTS})
