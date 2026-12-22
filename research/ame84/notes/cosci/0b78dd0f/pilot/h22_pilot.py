import sys, itertools, time
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\snhazelmak-ideal-waffle\research\ame84")
from engine.core import Problem
P = Problem(8, 4)
mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]); tr = np.array([0,0,1,1])
f = [0,0,0,0,1,1,1,2]
X = np.array(list(itertools.product(range(4), repeat=8)))
ph = np.zeros(len(X), int)
for u in range(8):
    for v in range(u+1, 8):
        a = f[u ^ v]
        if a: ph ^= mul[a][mul[X[:, u], X[:, v]]]
C = (-1.0) ** tr[ph]
def p(i, v):
    b = [(v >> j) & 1 for j in range(3)]
    return [b[0] ^ mul[2][b[1]], mul[2][b[1]] ^ b[2], b[2] ^ b[0]][i]
def L(i, x):
    y = np.empty_like(x)
    for v in range(8): y[:, v ^ (1 << i)] = x[:, v] ^ p(i, v)
    return y
idx = lambda x: (x * (4 ** np.arange(7, -1, -1))).sum(1)
perms = [idx(L(i, X)) for i in range(3)]
Gs = [np.arange(len(X))]; seen = {Gs[0].tobytes()}; fr = [Gs[0]]
while fr:
    nf = []
    for g in fr:
        for pm in perms:
            h = pm[g]
            if h.tobytes() not in seen: seen.add(h.tobytes()); nf.append(h); Gs.append(h)
    fr = nf
lab = -np.ones(len(X), int); no = 0
for s in range(len(X)):
    if lab[s] < 0:
        lab[np.array([g[s] for g in Gs])] = no; no += 1
cnt = np.bincount(lab)
# NOTE: the rep computation below is buggy (returns all 35 cuts); harmless here, but compute the 14 translation orbits properly in real jobs
reps = []; seenc = set()
for c in P.cuts:
    S = frozenset(c[0]); key = min(min(frozenset(s ^ t for s in S), frozenset(s ^ t for s in set(range(8)) - S), key=sorted) for t in range(8))
    k2 = tuple(sorted(key))
    if k2 not in seenc: seenc.add(k2); reps.append(c)
print("orbits", no, "cut reps", len(reps), flush=True)
def state(z):
    a = z[:no] + 1j * z[no:]
    return C * a[lab]
def fg(z, beta):
    psi = state(z); nrm = np.vdot(psi, psi).real
    psi_ = psi.reshape((4,)*8)
    e2 = []; grads = []
    for c in reps:
        M = P.flatten(psi_, c)
        R = M @ M.conj().T
        D = 256 * R / nrm - np.eye(256)
        e2.append((np.abs(D)**2).sum() / 256)
        gM = (4 * 256 / 256) * (D @ M) / nrm  # d e2 / d conj(M) ignoring norm term
        gpsi = P.unflatten(gM, c).reshape(-1)
        gpsi = gpsi - (np.vdot(psi, gpsi).real / nrm) * psi  # crude norm correction
        grads.append(gpsi)
    e2 = np.array(e2); w = np.exp(beta * (e2 - e2.max())); w /= w.sum()
    F = np.log(np.exp(beta * (e2 - e2.max())).sum()) / beta + e2.max()
    g = sum(wi * gi for wi, gi in zip(w, grads)) * C
    ga = np.bincount(lab, weights=g.real, minlength=no) + 1j * np.bincount(lab, weights=g.imag, minlength=no)
    return F, np.concatenate([ga.real, ga.imag]) * 2, np.sqrt(e2.max())
rng = np.random.default_rng(3); t0 = time.time()
seed = np.concatenate([np.ones(no), np.zeros(no)])
for s in range(6):
    if s < 3: z = seed + (0.3 + 0.3*s) * rng.normal(size=2*no)
    else: z = rng.normal(size=2*no)
    for beta in (20, 80, 320):
        r = minimize(lambda z: fg(z, beta)[:2], z, jac=True, method="L-BFGS-B", options=dict(maxiter=300))
        z = r.x
    psi = state(z).reshape((4,)*8); psi /= np.linalg.norm(psi)
    print("start", s, "sector max err", round(fg(z, 320)[2], 5), "engine", round(P.cut_errors(psi).max(), 5), "t", round(time.time()-t0, 1), flush=True)
    if time.time() - t0 > 150: break
