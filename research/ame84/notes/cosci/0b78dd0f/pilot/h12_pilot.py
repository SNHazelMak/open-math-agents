import sys, itertools, time
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.linalg import expm
sys.path.insert(0, r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\snhazelmak-ideal-waffle\research\ame84")
from engine.core import Problem
P8 = Problem(8, 4)
CUTS = [tuple(c[0]) for c in P8.cuts]
n = 8
def sp(a, b):  # a,b arrays (...,16) x|z
    return (a[..., :8] @ b[..., 8:].T + a[..., 8:] @ b[..., :8].T) % 2
def weight(v): return np.count_nonzero(v[..., :8] | v[..., 8:], axis=-1)
def span(B):
    r = B.shape[0]
    coeffs = np.array(list(itertools.product([0,1], repeat=r)))[1:]
    return (coeffs @ B) % 2
def rank2(M):
    M = M.copy() % 2; r = 0
    for c in range(M.shape[1]):
        piv = np.nonzero(M[r:, c])[0]
        if len(piv) == 0: continue
        p = r + piv[0]; M[[r, p]] = M[[p, r]]
        for i in range(M.shape[0]):
            if i != r and M[i, c]: M[i] ^= M[r]
        r += 1
        if r == M.shape[0]: break
    return r
def rand_code(r, rng, tries=200000):
    for _ in range(tries):
        B = np.zeros((0, 16), dtype=np.int64)
        ok = True
        while B.shape[0] < r:
            v = rng.integers(0, 2, 16)
            if B.shape[0] and np.any(sp(v[None], B)): continue
            if weight(v) < 5: ok = False; break
            B2 = np.vstack([B, v])
            if rank2(B2) < B2.shape[0]: continue
            if weight(span(B2)).min() < 5: ok = False; break
            B = B2
        if ok: return B
    return None
def nullspace2(A):  # solutions x of A x = 0 over F2, A (m,N)
    A = A.copy() % 2; m, N = A.shape; piv = []; r = 0
    for c in range(N):
        p = np.nonzero(A[r:, c])[0] if r < m else []
        if len(p) == 0: continue
        p = r + p[0]; A[[r, p]] = A[[p, r]]
        for i in range(m):
            if i != r and A[i, c]: A[i] ^= A[r]
        piv.append(c); r += 1
        if r == m: break
    free = [c for c in range(N) if c not in piv]
    out = []
    for f in free:
        x = np.zeros(N, dtype=np.int64); x[f] = 1
        for i, c in enumerate(piv): x[c] = A[i, f]
        out.append(x)
    return np.array(out)
def logicals(S):
    J = np.block([[np.zeros((8,8),int), np.eye(8,dtype=int)], [np.eye(8,dtype=int), np.zeros((8,8),int)]])
    N = nullspace2(S @ J)  # normalizer basis
    # reduce mod S: pick complement
    L = []
    cur = S.copy()
    for v in N:
        if rank2(np.vstack([cur, v])) > cur.shape[0]:
            cur = np.vstack([cur, v]); L.append(v)
    L = np.array(L)
    # symplectic Gram-Schmidt
    Xs, Zs = [], []
    L = list(L)
    while L:
        a = L.pop(0)
        j = next((j for j, b in enumerate(L) if sp(a[None], b[None])[0,0]), None)
        b = L.pop(j)
        Xs.append(a); Zs.append(b)
        newL = []
        for c in L:
            c = c.copy()
            if sp(c[None], b[None])[0,0]: c ^= a
            if sp(c[None], a[None])[0,0]: c ^= b
            newL.append(c)
        L = newL
    return np.array(Xs), np.array(Zs)
def cut_classes(S, Xs, Zs, C):
    k = len(Xs)
    mask = np.zeros(16, bool); mask[list(C)] = True; mask[[8+c for c in C]] = True
    # Paulis on C: 8-dim; condition commute with S
    basis = np.eye(16, dtype=np.int64)[mask]
    A = sp(basis, S).T  # (r, 8)
    sol = nullspace2(A)
    vecs = (sol @ basis) % 2 if len(sol) else np.zeros((0,16),int)
    # logical coords: x-part via sp with Z, z-part via sp with X
    cx = sp(vecs, Zs) if len(vecs) else np.zeros((0,k),int)
    cz = sp(vecs, Xs) if len(vecs) else np.zeros((0,k),int)
    coords = np.hstack([cx, cz]) % 2
    sp_ = span(coords) if len(coords) else np.zeros((0, 2*k), int)
    ids = sorted(set(int("".join(map(str, row)), 2) for row in sp_) - {0})
    return ids
def setup(SU, SV):
    XU, ZU = logicals(SU); XV, ZV = logicals(SV)
    k = len(XU); K = 2**k
    R = [(cut_classes(SU, XU, ZU, C), cut_classes(SV, XV, ZV, C)) for C in CUTS]
    ncov = np.zeros((4**k, 4**k), int)
    for a, b in R: ncov[np.ix_(a, b)] += 1
    return dict(XU=XU, ZU=ZU, XV=XV, ZV=ZV, k=k, K=K, R=R, n=ncov[1:, 1:])
I2 = np.eye(2); X = np.array([[0,1],[1,0]]); Zm = np.diag([1.,-1.])
def logical_paulis(k):
    out = []
    for idx in range(4**k):
        bits = [(idx >> (2*k-1-i)) & 1 for i in range(2*k)]
        x, z = bits[:k], bits[k:]
        m = np.array([[1.0+0j]])
        for i in range(k):
            f = np.linalg.matrix_power(X, x[i]) @ np.linalg.matrix_power(Zm, z[i])
            if x[i] and z[i]: f = 1j * f
            m = np.kron(m, f)
        out.append(m)
    return np.array(out)
def T_of(W, Lp, K):
    M = np.einsum('ij,bjk,kl->bil', W.conj().T, Lp, W)
    return np.real(np.einsum('aji,bij->ab', Lp, M)) / K
def errs2(W, Lp, K, R):
    T = T_of(W, Lp, K)
    return np.array([(T[np.ix_(a, b)]**2).sum() for a, b in R]), T
def minimax(W, Lp, K, R, iters, beta0=5.0):
    beta = beta0; eta = 0.05
    for it in range(iters):
        e2, T = errs2(W, Lp, K, R)
        w = np.exp(beta*(e2 - e2.max())); w /= w.sum()
        Wt = np.zeros_like(T)
        for wc, (a, b) in zip(w, R): Wt[np.ix_(a, b)] += wc
        G = Wt * T
        Nb = np.einsum('ab,aij->bij', G, Lp)
        Gam = (4.0/K) * np.einsum('bij,jk,bkl->il', Lp, W, Nb)
        Om = W.conj().T @ Gam; Om = (Om - Om.conj().T)/2
        f0 = (w*e2).sum()
        while True:
            Wn = W @ expm(-eta*Om)
            if (w*errs2(Wn, Lp, K, R)[0]).sum() < f0 or eta < 1e-7: break
            eta /= 2
        u, s, vh = np.linalg.svd(Wn); W = u @ vh; eta = min(eta*1.3, 0.5)
        if it % 60 == 59: beta *= 2
    return W, np.sqrt(errs2(W, Lp, K, R)[0].max())
def encoder(S, Xs, Zs):
    def op(v):
        m = np.array([[1.0+0j]])
        for i in range(8):
            f = np.linalg.matrix_power(X, v[i]) @ np.linalg.matrix_power(Zm, v[8+i])
            if v[i] and v[8+i]: f = 1j * f
            m = np.kron(m, f)
        return m
    Pj = np.eye(256, dtype=complex)
    for g in list(S) + list(Zs):
        Pj = Pj @ (np.eye(256) + op(g)) / 2
    v0 = Pj[:, np.argmax(np.abs(np.diag(Pj)))]; v0 /= np.linalg.norm(v0)
    k = len(Xs); cols = []
    for s in itertools.product([0,1], repeat=k):
        v = v0.copy()
        for i in range(k-1, -1, -1):
            if s[i]: v = op(Xs[i]) @ v
        cols.append(v)
    return np.array(cols).T
def build_state(d, SU, SV, W):
    EU = encoder(SU, d["XU"], d["ZU"]); EV = encoder(SV, d["XV"], d["ZV"])
    psi = EU @ (EV @ W).T / np.sqrt(d["K"])  # (256u, 256v)
    psi = psi.reshape((2,)*16)
    order = [x for j in range(8) for x in (j, 8+j)]
    return psi.transpose(order).reshape((4,)*8)
if __name__ == "__main__":
    rng = np.random.default_rng(5); t0 = time.time()
    for k in (3,):
        codes = [c for c in (rand_code(8-k, rng, 3000) for _ in range(12)) if c is not None]
        print("k", k, "codes", len(codes), "t", round(time.time()-t0,1), flush=True)
        bounds = []
        for i in range(min(40, len(codes)**2)):
            SU, SV = codes[rng.integers(len(codes))], codes[rng.integers(len(codes))]
            d = setup(SU, SV)
            r, c = linear_sum_assignment(d["n"]); val = d["n"][r, c].sum()
            bounds.append((np.sqrt(val/35), (d["n"] > 0).mean(), SU, SV))
        bounds.sort(key=lambda t: t[0])
        print(" assignment LB min/median/max", round(bounds[0][0],4), round(bounds[len(bounds)//2][0],4), round(bounds[-1][0],4), "coverage", round(np.mean([b[1] for b in bounds]),3), flush=True)
        if k >= 3:
            SU, SV = bounds[0][2], bounds[0][3]; d = setup(SU, SV); K = d["K"]; Lp = logical_paulis(k)
            best = 9
            for s in range(3):
                W, _ = np.linalg.qr(rng.normal(size=(K,K)) + 1j*rng.normal(size=(K,K)))
                W, m = minimax(W, Lp, K, d["R"], 240 if k == 3 else 120)
                print("  start", s, "max err", round(m, 5), "t", round(time.time()-t0,1), flush=True)
                if m < best: best, Wb = m, W
            psi = build_state(d, SU, SV, Wb); ee = P8.cut_errors(psi)
            print("  engine max", ee.max(), "formula", best, "norm", np.linalg.norm(psi), flush=True)
