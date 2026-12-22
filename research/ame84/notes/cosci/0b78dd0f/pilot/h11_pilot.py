import sys, itertools, time
import numpy as np
from scipy.linalg import expm
sys.path.insert(0, r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\snhazelmak-ideal-waffle\research\ame84")
from engine.core import Problem
from strategies.r4s2 import _Graph
from strategies.r5s1 import _NEAR_GRAPHS
P8 = Problem(8, 4); g = _Graph(P8, "field", 4)
I2 = np.eye(2); X = np.array([[0,1],[1,0]]); Y = np.array([[0,-1j],[1j,0]]); Z = np.diag([1,-1])
q1 = [I2, X, Y, Z]
def pauli(idx):  # idx tuple of qubit labels
    m = np.array([[1.0+0j]])
    for i in idx: m = np.kron(m, q1[i])
    return m
P4 = np.array([pauli(t) for t in itertools.product(range(4), repeat=4)])  # 256 x16x16, label = 4 qubits (site0 q0,q1, site1 q0,q1)
lab = list(itertools.product(range(4), repeat=4))
site0 = [k for k,t in enumerate(lab) if t[2:]==(0,0) and t[:2]!=(0,0)]
def wht(a, axis):
    n = a.shape[axis]; a = np.moveaxis(a, axis, -1).copy(); h = 1
    while h < n:
        a = a.reshape(a.shape[:-1] + (n//(2*h), 2, h))
        x, y = a[..., 0, :].copy(), a[..., 1, :].copy()
        a[..., 0, :], a[..., 1, :] = x+y, x-y
        a = a.reshape(a.shape[:-3] + (n,)); h *= 2
    return np.moveaxis(a, -1, axis)
def hitsets(psi, pair):
    others = [s for s in range(8) if s not in pair]
    out = {}
    for T in itertools.combinations(others, 3):
        rest = [s for s in others if s not in T]
        M = psi.transpose(list(pair)+list(T)+rest).reshape(1024, 64)
        rho = M @ M.conj().T
        j = np.arange(1024)
        V = np.array([rho[j ^ x, j] for x in range(1024)])  # V[x, j]
        C = np.abs(wht(V, 1))  # C[x,z] = |tr(rho X^x Z^z)|
        # qubit labels: for each of 10 qubits, (x_bit,z_bit) -> pauli; full weight on T means each T site nonidentity
        xs = np.arange(1024)[:, None]; zs = np.arange(1024)[None, :]
        xz = xs | zs
        fullT = np.ones((1024,1024), bool)
        for s in range(3):
            sh = 2*(2-s)  # T sites occupy low 6 bits, site T[0] bits 5,4
            fullT &= ((xz >> sh) & 3) != 0
        hit = set()
        xi, zi = np.nonzero((C > 1e-6) & fullT)
        for x, z in zip(xi, zi):
            hx, hz = x >> 6, z >> 6
            t = []
            for b in range(3, -1, -1):
                xb, zb = (hx >> b) & 1, (hz >> b) & 1
                t.append({(0,0):0,(1,0):1,(1,1):2,(0,1):3}[(xb,zb)])
            k = lab.index(tuple(t))
            if k != 0: hit.add(k)
        out[T] = sorted(hit)
    return out
def errs2(G, H, A):
    out = []
    Ms = [G.conj().T @ A[p] @ G for p in range(15)]
    C = np.array([np.real(np.einsum('ij,kji->k', M, P4)) / 16 for M in Ms])  # 15 x 256
    for T, h in H.items():
        out.append((C[:, h]**2).sum())
    return np.array(out), C
def grad(G, H, A, w):
    keys = list(H)
    Wh = np.zeros(256)
    for wt, T in zip(w, keys): Wh[H[T]] += wt
    e2, C = errs2(G, H, A)
    Gam = np.zeros((16,16), complex)
    for p in range(15):
        N = np.einsum('k,kij->ij', Wh * C[p], P4)
        Gam += (4/16) * A[p] @ G @ N
    return e2, Gam
if __name__ == "__main__":
    rng = np.random.default_rng(1)
    t0 = time.time()
    A = [P4[k] for k in site0]
    for gi, e in enumerate(_NEAR_GRAPHS[4]):
        psi = g.state(np.array(e))
        errs = P8.cut_errors(psi); bad = [i for i in range(35) if errs[i] > 1e-9][0]
        L, R = P8.cuts[bad]
        pair = (L[1], R[0])
        H = hitsets(psi, pair)
        union = set().union(*H.values())
        print("graph", gi, "pair", pair, "|H|", len(union), "sizes", sorted(len(v) for v in H.values()), flush=True)
        # control vs engine at random G
        Q, _ = np.linalg.qr(rng.normal(size=(16,16)) + 1j*rng.normal(size=(16,16)))
        e2, _ = errs2(Q, H, A)
        others = [s for s in range(8) if s not in pair]
        perm = list(pair) + others
        ps = psi.transpose(perm).reshape(16, -1)
        ps2 = (Q @ ps).reshape((4,)*8).transpose(np.argsort(perm))
        ee = P8.cut_errors(ps2)
        mp = {}
        for i, (l, r) in enumerate(P8.cuts):
            side = l if pair[0] in l else r
            if pair[1] not in side:
                mp[tuple(sorted(set(side) - {pair[0]}))] = ee[i]
        print(" control maxdiff", max(abs(np.sqrt(e2[k]) - mp[T]) for k, T in enumerate(H)), flush=True)
        best = 9
        for start in range(12):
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
                u_, s_, vh_ = np.linalg.svd(Gn); G = u_ @ vh_; eta = min(eta*1.3, 0.5)  # fixed: unbounded steps made G non-unitary
                if it % 100 == 99: beta *= 2
            m = np.sqrt(errs2(G, H, A)[0].max()); best = min(best, m)
            print("  start", start, "max err", round(m, 5), "t", round(time.time()-t0,1), flush=True)
            if time.time() - t0 > 100: break
        print(" best", best, flush=True)
