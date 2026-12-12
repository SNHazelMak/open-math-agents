"""Team analytic r6: linear relations among Clifford-invariant degree-(4,4) (and (3,3)) functions of a pure
two-ququint state: P, sum_u f(u)^4 (Wigner), m4 = sum_S p_S^4, sum_L s_L^2, and cubic ones sum f^3, m3.
Floating-point exploration only (least squares on random + minimiser states)."""
import numpy as np, itertools
from engine.core import purity, random_state, alltop_f25, local_min, D, N, OMEGA, char

vecs = np.load("analysis/stab_states.npy")  # 3900 x 25, ordered 156 L x 25

def wigner(psi):
    f = np.zeros(625)
    k = 0
    for a1, a2, b1, b2 in itertools.product(range(D), repeat=4):
        # A_u |x> = omega^{2 b.(a - x)} |2a - x>
        val = 0
        for x1, x2 in itertools.product(range(D), repeat=2):
            y = ((2 * a1 - x1) % D) * D + (2 * a2 - x2) % D
            val += np.conj(psi[y]) * OMEGA ** ((2 * (b1 * (a1 - x1) + b2 * (a2 - x2))) % D) * psi[x1 * D + x2]
        f[k] = val.real; k += 1
    return f

def feats(psi):
    psi = psi / np.linalg.norm(psi)
    p = np.abs(vecs.conj() @ psi) ** 2
    pL = p.reshape(156, 25)
    sL = (pL ** 2).sum(1)
    f = wigner(psi)
    return dict(P=purity(psi), f4=(f ** 4).sum(), m4=(p ** 4).sum(), sL2=(sL ** 2).sum(),
                f3=(f ** 3).sum(), m3=(p ** 3).sum(), f2=(f ** 2).sum(), f1=f.sum(), fmax=np.abs(f).max())

if __name__ == "__main__":
    rng = np.random.default_rng(1)
    rows = []
    for k in range(60):
        psi = random_state(rng) if k < 45 else local_min(random_state(rng))[1]
        rows.append(feats(psi))
    rows.append(feats(alltop_f25()))
    keys = list(rows[0])
    R = {k: np.array([r[k] for r in rows]) for k in keys}
    print("f1 range", R["f1"].min(), R["f1"].max(), " f2 range", R["f2"].min(), R["f2"].max(), " max|f|", R["fmax"].max())
    one = np.ones(len(rows))
    def fit(y, xs):
        A = np.c_[[R[x] for x in xs] + [one]].T
        coef, *_ = np.linalg.lstsq(A, R[y], rcond=None)
        return coef, np.abs(A @ coef - R[y]).max()
    for y, xs in [("m3", ["f3"]), ("f4", ["P"]), ("f4", ["P", "m4"]), ("sL2", ["P", "m4"]), ("sL2", ["P"]),
                  ("m4", ["P", "f4"]), ("P", ["f4", "m4", "sL2"])]:
        c, r = fit(y, xs)
        print(f"fit {y} ~ {xs} + 1: coef {c}, max resid {r:.3e}")
    print("Alltop:", rows[-1])
