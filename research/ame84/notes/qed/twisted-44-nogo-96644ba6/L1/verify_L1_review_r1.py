"""Independent verifier check of L1 (review_gpt62astra_r1). Builds T directly from its
definition (site j moves to pi(j), then D at sites 0,1), compares with R(x)R in cycle order,
checks traces/dimensions exactly, the flattening rule, and the L / K equivalences numerically."""
import itertools, numpy as np
d = np.array([1, 1, -1, -1])
pi = {0: 4, 4: 2, 2: 6, 6: 0, 1: 3, 3: 7, 7: 5, 5: 1}
N = 4**8
words = np.array(list(itertools.product(range(4), repeat=8)))  # site 0 most significant
def idx(w):
    r = 0
    for s in range(w.shape[-1]):
        r = r * 4 + w[..., s]
    return r
# T as signed permutation: T|x> = sign |y>, y[pi(j)] = x[j]
def build_T(perm):
    y = np.empty_like(words)
    for j in range(8):
        y[:, perm[j]] = words[:, j]
    sign = d[y[:, 0]] * d[y[:, 1]]
    return idx(y), sign
tgt, sgn = build_T(pi)
def applyT(v, tgt=tgt, sgn=sgn):
    out = np.zeros_like(v); out[tgt] = sgn * v; return out
# exact traces of T^k (integers)
def trace_power(tgt, sgn, k):
    cur = np.arange(N); s = np.ones(N, dtype=np.int64)
    for _ in range(k):
        s = s * sgn[cur]; cur = tgt[cur]
    return int(s[cur == np.arange(N)].sum())
trT = [trace_power(tgt, sgn, k) for k in range(9)]
print("tr T^k, k=0..8:", trT)
zeta = np.exp(2j*np.pi/8)
dimsV = [sum(zeta**(-m*k)*trT[k] for k in range(8)).real/8 for m in range(8)]
print("dim V_m:", np.round(dimsV, 9))
# T^4 = D^{x8}
v = np.random.default_rng(0).standard_normal(N)
w = v.copy()
for _ in range(4): w = applyT(w)
D8 = np.prod(d[words], axis=1)
print("T^4 == D^x8:", np.allclose(w, D8 * v))
# R on one half, ordered (c0,c1,c2,c3): R|x0x1x2x3> = d(x3)|x3x0x1x2>
w4 = np.array(list(itertools.product(range(4), repeat=4)))
R = np.zeros((256, 256))
for a, x in enumerate(w4):
    y = [x[3], x[0], x[1], x[2]]
    R[idx(np.array(y)), a] = d[x[3]]
print("R orthogonal:", np.allclose(R @ R.T, np.eye(256)))
R4 = np.linalg.matrix_power(R, 4)
print("R^4 == D^x4:", np.allclose(R4, np.diag(np.prod(d[w4], axis=1))), " R^8 == I:", np.allclose(np.linalg.matrix_power(R, 8), np.eye(256)))
trR = [int(round(np.trace(np.linalg.matrix_power(R, k)))) for k in range(8)]
print("tr R^k:", trR)
A = [0, 4, 2, 6]; B = [1, 3, 7, 5]
def flat(v):  # rows on A in order A, columns on B in order B
    return v.reshape([4]*8).transpose(A + B).reshape(256, 256)
def unflat(M):
    t = M.reshape([4]*8)
    inv = np.argsort(A + B)
    return t.transpose(inv).reshape(N)
# T = R(x)R in cycle order: flat(T v) == R flat(v) R^T
rng = np.random.default_rng(1)
v = rng.standard_normal(N) + 1j*rng.standard_normal(N)
print("flat(Tv) == R M R^T:", np.allclose(flat(applyT(v)), R @ flat(v) @ R.T))
# eigen projectors of R
PR = [sum(zeta**(-j*k)*np.linalg.matrix_power(R, k) for k in range(8))/8 for j in range(8)]
print("dim H_j:", [int(round(np.trace(P).real)) for P in PR], "rank:", [np.linalg.matrix_rank(P, tol=1e-8) for P in PR])
def projV(v, m):
    out = np.zeros(N, complex); cur = v.astype(complex)
    for k in range(8):
        out += zeta**(-m*k) * cur; cur = applyT(cur)
    return out/8
cuts = list(itertools.combinations(range(8), 4))
def errs(psi):
    psi = psi/np.linalg.norm(psi)
    t = psi.reshape([4]*8); out = []
    for C in cuts:
        rest = [s for s in range(8) if s not in C]
        M = t.transpose(list(C)+rest).reshape(256, 256)
        rho = M @ M.conj().T
        out.append(16*np.linalg.norm(rho - np.eye(256)/256))
    return np.array(out)
S = np.zeros((4, 4)); S[[2, 3, 0, 1], [0, 1, 2, 3]] = 1
print("S D S^-1 == -D:", np.allclose(S @ np.diag(d) @ S.T, -np.diag(d)))
def applyL(v):
    t = v.reshape([4]*8)
    for s in A:
        t = np.moveaxis(np.tensordot(S, t, axes=([1], [s])), 0, s)
    return t.reshape(N)
for m in range(8):
    psi = projV(rng.standard_normal(N) + 1j*rng.standard_normal(N), m)
    ok_eig = np.allclose(applyT(psi), zeta**m * psi)
    M = flat(psi)
    ok_int = np.allclose(R @ M, zeta**m * M @ R)
    ok_maps = all(np.allclose(PR[(j+m) % 8] @ M @ PR[j], M @ PR[j]) for j in range(8))
    Lp = applyL(psi); Kp = psi.conj()
    ok_L = np.allclose(applyT(Lp), zeta**(m+4)*Lp); ok_K = np.allclose(applyT(Kp), zeta**(-m)*Kp)
    e0, eL, eK = errs(psi), errs(Lp), errs(Kp)
    print(f"m={m}: Tpsi=z^m psi {ok_eig}, RM=z^m MR {ok_int}, M H_j in H_(j+m) {ok_maps}, "
          f"L:V_m->V_m+4 {ok_L}, K:V_m->V_-m {ok_K}, e_C(L) same {np.allclose(e0,eL)}, e_C(K) same {np.allclose(e0,eK)}, max e={e0.max():.4f}")
# converse: random intertwiner built from blocks Hom(H_j,H_{j+m}) lands in V_m
m = 3
Mr = sum(PR[(j+m) % 8] @ (rng.standard_normal((256, 256))+1j*rng.standard_normal((256, 256))) @ PR[j] for j in range(8))
psi = unflat(Mr)
print("converse (m=3): block-built M gives T-eigenvector:", np.allclose(applyT(psi), zeta**m*psi))
# opposite convention (site pi(j) moves to j) for robustness
pinv = {v_: k_ for k_, v_ in pi.items()}
tgt2, sgn2 = build_T(pinv)
print("tr T^k other convention:", [trace_power(tgt2, sgn2, k) for k in range(9)])
