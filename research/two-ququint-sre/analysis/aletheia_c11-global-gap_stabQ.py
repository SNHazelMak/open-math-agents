"""EXPLORATORY (floating point; nothing here is claimed as a certificate).

Compares, on sample states, three single-shot lower bounds of the form 1/13 + (13/12)(x - 1/13)^2:
  frame bound      x = s_L  (best of the 156 Lagrangian collision probabilities; = Round-1 frame bound)
  Q-stabilizer     x = M(psi) = max over the 3900 two-ququint stabilizer states b of <b|Q(psi)|b>   (if > 1/13)
  spectral (ideal) x = lambda_max(Q)  and  x = lambda_min(B_even)
M(psi) depends on the PHASES of c (Q has Weyl coefficients c^2), so it carries information the
q-only frame bound does not see. Question: does the M bound ever beat the frame bound?
Run: py analysis\\aletheia_c11-global-gap_stabQ.py
"""
import sys, os
os.environ.setdefault("OMP_NUM_THREADS", "1")
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import itertools
import numpy as np
from engine.core import purity, alltop_f25, normalize, random_state, char, local_min

D = 5
W = np.exp(2j * np.pi / D)
pts = [(a, b) for a in range(D) for b in range(D)]
idx = lambda a, b: (a % D) * D + (b % D)


def stabilizer_states():
    out = []
    X = np.array(pts)
    # full support: omega^{a x1^2 + b x1 x2 + c x2^2 + l.x}
    for a, b, c, l1, l2 in itertools.product(range(D), repeat=5):
        e = (a * X[:, 0] ** 2 + b * X[:, 0] * X[:, 1] + c * X[:, 1] ** 2 + l1 * X[:, 0] + l2 * X[:, 1]) % D
        out.append(W ** e / 5)
    # support on a line x0 + t w, phase omega^{a t^2 + b t}
    dirs = [(1, k) for k in range(D)] + [(0, 1)]
    for w in dirs:
        offs = set()
        for x0 in pts:
            line = frozenset(((x0[0] + t * w[0]) % D, (x0[1] + t * w[1]) % D) for t in range(D))
            if line in offs:
                continue
            offs.add(line)
            for a, b in itertools.product(range(D), repeat=2):
                v = np.zeros(25, complex)
                for t in range(D):
                    v[idx(x0[0] + t * w[0], x0[1] + t * w[1])] = W ** ((a * t * t + b * t) % D) / np.sqrt(5)
                out.append(v)
    for x in range(25):
        v = np.zeros(25, complex); v[x] = 1; out.append(v)
    S = np.array(out)
    assert S.shape == (3900, 25)
    return S


def lagrangians():
    vecs = [np.array(v) for v in itertools.product(range(D), repeat=4) if any(v)]
    sym = lambda z, w: (z[0] * w[2] + z[1] * w[3] - z[2] * w[0] - z[3] * w[1]) % D
    Ls = set()
    for z in vecs:
        for w in vecs:
            if sym(z, w) == 0:
                span = frozenset(tuple((a * z + b * w) % D) for a in range(D) for b in range(D))
                if len(span) == 25:
                    Ls.add(span)
    assert len(Ls) == 156
    return [list(L) for L in Ls]


S = stabilizer_states()
LAG = lagrangians()


def Qmat(psi):
    Xi = np.zeros((25, 25), complex)
    for s in pts:
        for d in pts:
            Xi[idx(*s), idx(*d)] = psi[idx(s[0] + d[0], s[1] + d[1])] * psi[idx(s[0] - d[0], s[1] - d[1])]
    return Xi @ Xi.conj().T


g = lambda x: 1 / 13 + 13 / 12 * (x - 1 / 13) ** 2


def report(name, psi):
    psi = normalize(psi)
    q = np.abs(char(psi)) ** 2
    sL = [sum(q[idx(z[0], z[1]), idx(z[2], z[3])] for z in L) / 25 for L in LAG]
    Q = Qmat(psi)
    vals = np.real(np.einsum("ki,ij,kj->k", S.conj(), Q, S))
    M = vals.max()
    ev = np.linalg.eigvalsh(Q)
    frame = max(g(s) for s in sL)
    mb = g(M) if M > 1 / 13 else 1 / 13
    print(f"{name:14s} P={purity(psi):.6f} frame={frame:.6f} M={M:.5f} Mbound={mb:.6f} "
          f"lmaxQ={ev[-1]:.5f} -> {g(ev[-1]):.6f}  {'M BEATS FRAME' if mb > frame + 1e-12 else ''}", flush=True)
    return mb > frame + 1e-12


if __name__ == "__main__":
    rng = np.random.default_rng(11)
    report("Alltop", alltop_f25())
    wins = 0
    for i in range(10):
        wins += report(f"random{i}", random_state(rng))
    for i in range(10):
        psi = local_min(random_state(rng))[1]
        wins += report(f"localmin{i}", psi)
    print("states where the Q-stabilizer bound beats the frame bound:", wins, "of 20")


