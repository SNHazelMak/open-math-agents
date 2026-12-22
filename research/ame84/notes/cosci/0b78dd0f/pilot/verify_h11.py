import numpy as np, time, hashlib
from scipy.linalg import expm
from h11_pilot import *
from h11_pilot import _NEAR_GRAPHS
rng = np.random.default_rng(11)
A = [P4[k] for k in site0]
e = _NEAR_GRAPHS[4][1]
psi = g.state(np.array(e))
errs = P8.cut_errors(psi); bad = [i for i in range(35) if errs[i] > 1e-9][0]
L, R = P8.cuts[bad]; pair = (L[1], R[0])
H = hitsets(psi, pair)
others = [s for s in range(8) if s not in pair]; perm = list(pair) + others
best = (9, None)
t0 = time.time()
while time.time() - t0 < 60:
    G, _ = np.linalg.qr(rng.normal(size=(16,16)) + 1j*rng.normal(size=(16,16)))
    beta = 5.0; eta = 0.05
    for it in range(400):
        e2, _ = errs2(G, H, A)
        w = np.exp(beta*(e2 - e2.max())); w /= w.sum()
        _, Gam = grad(G, H, A, w)
        Om = G.conj().T @ Gam; Om = (Om - Om.conj().T)/2
        f0 = (w*e2).sum()
        while True:
            Gn = G @ expm(-eta*Om)
            e2n, _ = errs2(Gn, H, A)
            if (w*e2n).sum() < f0 or eta < 1e-6: break
            eta /= 2
        u_, s_, vh_ = np.linalg.svd(Gn); G = u_ @ vh_; eta = min(eta*1.3, 0.5)
        if it % 100 == 99: beta *= 2
    m = np.sqrt(errs2(G, H, A)[0].max())
    print("start max", m, flush=True)
    if m < best[0]: best = (m, G)
G = best[1]
ps = psi.transpose(perm).reshape(16, -1)
out = (G @ ps).reshape((4,)*8).transpose(np.argsort(perm))
out = out / np.linalg.norm(out)
ee = P8.cut_errors(out)
print("engine max", ee.max(), "mean", ee.mean(), "n flat", (ee < 1e-9).sum())
print(np.round(np.sort(ee), 5))
np.save("h11_pilot_state.npy", out); np.save("h11_pilot_G.npy", G)
print("sha", hashlib.sha256(out.tobytes()).hexdigest(), "norm", np.linalg.norm(out))
