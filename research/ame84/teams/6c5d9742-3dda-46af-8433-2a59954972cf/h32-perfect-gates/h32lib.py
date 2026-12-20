"""H32 circuit family: six perfect (2-unitary) F4-linear gates on four wires, pairings
(01)(23), (02)(13), (03)(12), with U(4) unitaries on the eight interlayer wires.
The 8-party state is the normalised Choi state psi[i0..i3, o0..o3] = U[o, i] / 16."""
import itertools
import numpy as np
from scipy.linalg import expm, expm_frechet

_LOG = {1: 0, 2: 1, 3: 2}
_EXP = [1, 2, 3]


def fmul(a, b):
    if a == 0 or b == 0:
        return 0
    return _EXP[(_LOG[a] + _LOG[b]) % 3]


def tr(c):
    return 1 if c in (2, 3) else 0


def mat(s):
    v = [int(ch) for ch in s]
    return [[v[0], v[1]], [v[2], v[3]]]


def apply(M, v):
    return (fmul(M[0][0], v[0]) ^ fmul(M[0][1], v[1]), fmul(M[1][0], v[0]) ^ fmul(M[1][1], v[1]))


def det(M):
    return fmul(M[0][0], M[1][1]) ^ fmul(M[0][1], M[1][0])


GATE_L = ["2231", "1123", "3133", "3331", "1211", "1312"]
CLIFF_S = ["0110", "3121", "2103", "2110", "2221", "1201", "3002", "1011"]
PAIRS = [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]  # gate k acts on PAIRS[k] = (x-wire, y-wire)


def perm_of(L, transpose=False):
    if transpose:
        L = [[L[0][0], L[1][0]], [L[0][1], L[1][1]]]
    p = np.empty(16, int)
    for x in range(4):
        for y in range(4):
            a, b = apply(L, (x, y))
            p[4 * x + y] = 4 * a + b
    return p


def gate_matrix(p, theta):
    G = np.zeros((16, 16), complex)
    G[p, np.arange(16)] = np.exp(1j * theta)
    return G


def is_2unitary(G, tol=1e-12):
    """Unitary, realigned (out x, in x | out y, in y) and partially transposed (out x, in y | out y, in x)."""
    T = G.reshape(4, 4, 4, 4)  # out x, out y, in x, in y
    ok = True
    for perm in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
        R = T.transpose(perm).reshape(16, 16)
        ok &= np.allclose(R @ R.conj().T, np.eye(16), atol=tol)
    return bool(ok)


# ---------- F4 Pauli / Clifford ----------
def pauli(a, b):
    X = np.zeros((4, 4), complex)
    for y in range(4):
        X[y ^ a, y] = 1
    Z = np.diag([(-1.0) ** tr(fmul(b, y)) for y in range(4)])
    return X @ Z


def clifford(M, transpose=False):
    """Unitary U with U P(g) U^dag ∝ P(M g) for all F4 Pauli labels g = (x, z)."""
    if transpose:
        M = [[M[0][0], M[1][0]], [M[0][1], M[1][1]]]
    gens = [(1, 0), (2, 0), (0, 1), (0, 2)]
    blocks = []
    for g in gens:
        P = pauli(*g)
        a, b = apply(M, g)
        Q = pauli(a, b)
        blocks.append((P, Q))
    I4 = np.eye(4)
    best = None
    for lam in itertools.product([1, -1, 1j, -1j], repeat=4):
        rows = []
        for (P, Q), l in zip(blocks, lam):
            # vec(U P - l Q U) with row-major vec: U P -> (I ⊗ P^T), Q U -> (Q ⊗ I)
            rows.append(np.kron(I4, P.T) - l * np.kron(Q, I4))
        A = np.vstack(rows)
        _, s, Vh = np.linalg.svd(A)
        if s[-1] < 1e-9 and s[-2] > 1e-6:
            U = Vh[-1].conj().reshape(4, 4)
            U = U / np.sqrt(abs(np.trace(U.conj().T @ U)) / 4)
            if np.allclose(U.conj().T @ U, I4, atol=1e-9):
                best = U
                break
    if best is None:
        raise ValueError("no Clifford for %s" % M)
    return best


# ---------- circuit ----------
def wire_op(W, w):
    ops = [np.eye(4)] * 4
    ops[w] = W
    out = ops[0]
    for o in ops[1:]:
        out = np.kron(out, o)
    return out


def two_wire_embed(G, a, b):
    """Embed 16x16 gate acting on wires (a=x, b=y) into 256x256 on four wires."""
    T = np.einsum('xyuv,ij,kl->xyikuvjl', G.reshape(4, 4, 4, 4), np.eye(4), np.eye(4))
    rest = [w for w in range(4) if w not in (a, b)]
    order = [a, b] + rest  # tensor index positions correspond to wires in this order
    inv = np.argsort(order)
    T = T.transpose(list(inv) + [4 + i for i in inv])
    return T.reshape(256, 256)


def kron4(Ws):
    out = Ws[0]
    for W in Ws[1:]:
        out = np.kron(out, W)
    return out


class Circuit:
    def __init__(self, gate_T=False, cliff_T=False):
        self.perms = [perm_of(mat(s), gate_T) for s in GATE_L]
        self.cliffs = [clifford(mat(s), cliff_T) for s in CLIFF_S]
        # 256x256 permutation embeddings of each gate (phases are applied as diagonals pre-perm)
        self.P = [two_wire_embed(gate_matrix(p, np.zeros(16)), *PAIRS[k]) for k, p in enumerate(self.perms)]
        # map from 256 input index to each gate's 16-index (x,y) for phase diagonals
        idx = np.array(list(itertools.product(range(4), repeat=4)))
        self.gidx = [4 * idx[:, a] + idx[:, b] for (a, b) in PAIRS]

    def layer(self, l, thetas):
        k1, k2 = 2 * l, 2 * l + 1
        D = np.exp(1j * (thetas[k1][self.gidx[k1]] + thetas[k2][self.gidx[k2]]))
        return (self.P[k1] @ self.P[k2]) * D[None, :]

    def unitary(self, Ws, thetas):
        """Ws: 8 single-wire 4x4 unitaries (Ws[0:4] after layer 0, Ws[4:8] after layer 1)."""
        A = [self.layer(l, thetas) for l in range(3)]
        V1, V2 = kron4(Ws[:4]), kron4(Ws[4:])
        return A[2] @ V2 @ A[1] @ V1 @ A[0]


def choi(U):
    # psi[i, o] = U[o, i] / 16, parties 0-3 inputs, 4-7 outputs
    return (U.T / 16.0).reshape((4,) * 8)


CUTS = None


def cut_list():
    S = [c for c in itertools.combinations(range(8), 4) if 0 in c]
    return [(list(c), [j for j in range(8) if j not in c]) for c in S]


def cut_errs_grad(psi, w=None, need_grad=True):
    """Return errs (35,) with e_c = ||D M M^+ - I||_F^2 / D and, if w given, d(sum w_c e_c)/d psi^* ."""
    cuts = cut_list()
    errs = np.empty(len(cuts))
    g = np.zeros_like(psi) if need_grad else None
    I = np.eye(256)
    for i, (S, Sc) in enumerate(cuts):
        M = psi.transpose(S + Sc).reshape(256, 256)
        E = 256 * (M @ M.conj().T) - I
        errs[i] = np.real(np.vdot(E, E)) / 256
        if need_grad and w is not None and w[i] != 0:
            # d/dM^* ||E||^2/256 = 2 * E M  (E hermitian, factor 256/256)
            GM = 2 * w[i] * (E @ M)
            g += GM.reshape((4,) * 8).transpose(np.argsort(S + Sc))
    return errs, g


_CUTS = None


def lse_errs_grad(psi, tau):
    """Single pass: squared cut errors e (35,), LSE value tau*log sum exp(e/tau), and its d/dpsi^*."""
    global _CUTS
    if _CUTS is None:
        _CUTS = cut_list()
    I = np.eye(256)
    Ms, Es, errs = [], [], np.empty(35)
    for i, (S, Sc) in enumerate(_CUTS):
        M = psi.transpose(S + Sc).reshape(256, 256)
        E = 256 * (M @ M.conj().T) - I
        errs[i] = np.real(np.vdot(E, E)) / 256
        Ms.append(M); Es.append(E)
    m = errs.max()
    w = np.exp((errs - m) / tau)
    f = m + tau * np.log(w.sum())
    w /= w.sum()
    g = np.zeros_like(psi)
    for i, (S, Sc) in enumerate(_CUTS):
        if w[i] > 1e-14:
            g += (2 * w[i] * (Es[i] @ Ms[i])).reshape((4,) * 8).transpose(np.argsort(S + Sc))
    return errs, f, g


def max_err(psi):
    e, _ = cut_errs_grad(psi / np.linalg.norm(psi), need_grad=False)
    return float(np.sqrt(e.max()))
