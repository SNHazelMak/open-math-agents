"""Round c12-no-sic: the 'port-formalism barrier'.

Part A (EXACT, Fractions over Q(w), no numerical recognition): single qutrit, G = Z_3, psi = (0, 1, -1)/sqrt(2) (a Heisenberg-covariant SIC fiducial).
   Checks |c(z)|^2 = 1/4 for z != 0, P = 1/2 = 2/(3+1), and that Pi = 2 Q is a rank-2 orthogonal projector,
   tr(Q A_{u,v}) = c(u, 2v)^2 (2 = 1/2 mod 3), Wigner-squaring tr(Q R_{(a,2b)}) = <R_{(a,b)}>^2.
Part B (NUMERICAL ILLUSTRATION ONLY, float64): cyclic group G = Z_25 (same dimension 25, same even-space dimension 13).
   Local minimisation of P_G(psi) = (1/25) sum_z |c_G(z)|^4 from random starts reaches 1/13 to ~1e-15
   (a Z_25 SIC fiducial; existence is known in the literature, see draft), and the Z_25 sum-port Q has spectrum
   {1/13 x 13, 0 x 12}.  The same optimiser on F_5^2 (engine.core) stalls at >= 0.0784 (round-11 data).
Run: py analysis/aletheia_c12-no-sic_barrier.py
"""
import sys
from fractions import Fraction

import numpy as np
import sympy as sp
from scipy.optimize import minimize


class Qw:
    """Exact element a + b*w of Q(w), w^2 + w + 1 = 0 (w = exp(2 pi i/3)); a, b Fractions."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, Qw) else Qw(o)
        return Qw(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Qw(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Qw) else Qw(o)))

    def __mul__(self, o):
        o = o if isinstance(o, Qw) else Qw(o)
        # (a + b w)(c + d w) = ac + (ad + bc) w + bd w^2,  w^2 = -1 - w
        return Qw(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a - self.b * o.b)

    __rmul__ = __mul__

    def conj(self):  # w -> w^2 = -1 - w
        return Qw(self.a - self.b, -self.b)

    def __eq__(self, o):
        o = o if isinstance(o, Qw) else Qw(o)
        return self.a == o.a and self.b == o.b

    def __repr__(self):
        return f"({self.a} + {self.b} w)"


def wpow(k):
    k %= 3
    return [Qw(1), Qw(0, 1), Qw(-1, -1)][k]


def mat(n, f):
    return [[f(i, j) for j in range(n)] for i in range(n)]


def mmul(X, Y):
    n = len(X)
    return [[sum((X[i][k] * Y[k][j] for k in range(n)), Qw()) for j in range(n)] for i in range(n)]


def tr(X):
    return sum((X[i][i] for i in range(len(X))), Qw())


def dag(X):
    n = len(X)
    return [[X[j][i].conj() for j in range(n)] for i in range(n)]


def part_a():
    """Exact Q(w) arithmetic (no numerical recognition). psi = (0,1,-1)/sqrt2, so rho = psi psi^T and
    xi(s,d) = psi(s+d) psi(s-d) have rational entries (sqrt2^2 = 2)."""
    print("=== Part A: exact Z_3 check (exact arithmetic in Q(w), w^2+w+1=0) ===")
    n, inv2 = 3, 2
    v = [0, 1, -1]  # psi = v / sqrt(2)
    rho = mat(n, lambda i, j: Qw(Fraction(v[i] * v[j], 2)))

    def A(u, b):
        return mat(n, lambda i, j: wpow(b * j) if i == (j + u) % n else Qw())

    def c(u, b, X):
        return tr(mmul(X, A(u, b)))

    qs = {}
    for u in range(n):
        for b in range(n):
            cz = c(u, b, rho)
            qq = cz * cz.conj()
            assert qq.b == 0
            qs[(u, b)] = qq.a
    print("q(z) =", {k: str(x) for k, x in qs.items()})
    assert all(qs[k] == Fraction(1, 4) for k in qs if k != (0, 0)) and qs[(0, 0)] == 1
    P = sum(x ** 2 for x in qs.values()) / n
    print("P =", P, " (2/(d+1) =", Fraction(2, n + 1), ")")
    assert P == Fraction(1, 2)
    xi = [[Fraction(v[(s + d) % n] * v[(s - d) % n], 2) for d in range(n)] for s in range(n)]
    Q = mat(n, lambda s, t: Qw(sum(xi[s][d] * xi[t][d] for d in range(n))))
    Pi = mat(n, lambda i, j: 2 * Q[i][j])
    print("Q =", [[str(Q[i][j].a) for j in range(n)] for i in range(n)], "(all entries rational)")
    assert all(Q[i][j].b == 0 for i in range(n) for j in range(n))
    Pi2 = mmul(Pi, Pi)
    assert all(Pi2[i][j] == Pi[i][j] for i in range(n) for j in range(n))
    import sympy as sp
    rk = sp.Matrix([[Pi[i][j].a for j in range(n)] for i in range(n)]).rank()
    print("Pi = 2Q is idempotent; rank =", rk, "; trace =", tr(Pi))
    assert rk == 2 and tr(Pi) == 2
    for u in range(n):
        for b in range(n):
            lhs = tr(mmul(Q, A(u, b)))
            cz = c(u, (inv2 * b) % n, rho)
            assert lhs == cz * cz
    print("tr(Q A_{u,v}) = c(u, v/2)^2 for all 9 (u,v): OK (exact)")
    R = mat(n, lambda i, j: Qw(1) if i == (-j) % n else Qw())

    def D(a, b):
        return mat(n, lambda i, j: wpow(inv2 * a * b) * A(a, b)[i][j])

    for a in range(n):
        for b in range(n):
            Dab = D(a, b)
            Rab = mmul(mmul(Dab, R), dag(Dab))
            D2 = D(a, (2 * b) % n)
            R2 = mmul(mmul(D2, R), dag(D2))
            t = tr(mmul(rho, Rab))
            assert t.b == 0
            assert tr(mmul(Q, R2)) == t * t
    print("Wigner squaring tr(Q R_(a,2b)) = <R_(a,b)>^2 for all 9 points: OK (exact)")

def char_cyclic(psi):
    n = len(psi)
    out = np.empty((n, n), complex)
    for u in range(n):
        f = np.conj(np.roll(psi, -u)) * psi       # conj psi(x+u) psi(x)
        out[u] = n * np.fft.ifft(f)                # sum_x f(x) e^{2 pi i v x/n}
    return out


def value_grad_cyclic(x, n):
    psi = x[:n] + 1j * x[n:]
    n2 = np.vdot(psi, psi).real
    c = char_cyclic(psi)
    a2 = np.abs(c) ** 2
    Pn = (a2 ** 2).sum() / n
    H = 2 * a2 * np.conj(c)
    Hx = n * np.fft.ifft(H, axis=1)               # Hx[u, x] = sum_v H[u,v] e^{2 pi i v x/n}
    G = np.zeros(n, complex)
    for u in range(n):
        G += np.roll(Hx[u] * psi, u)              # term1: sum_u Hx[u, y-u] psi(y-u)
        G += np.conj(Hx[u]) * np.roll(psi, -u)    # term2: sum_u conj(Hx[u, y]) psi(y+u)
    G = G / n
    F = Pn / n2 ** 4
    dF = G / n2 ** 4 - 4 * Pn * psi / n2 ** 5
    g = 2 * dF
    return F, np.concatenate([g.real, g.imag])


def port_cyclic(psi):
    n = len(psi)
    xi = np.array([[psi[(s + d) % n] * psi[(s - d) % n] for d in range(n)] for s in range(n)])
    return xi @ xi.conj().T


def zauner_eigenspaces(n=25):
    """Eigenspaces of the Zauner Clifford unitary for Z_n (symplectic part [[0,-1],[1,-1]]), via
    Phi = sum_z D_{Fz} E_00 D_z^dagger (proportional to the Clifford unitary)."""
    om = np.exp(2j * np.pi / n)
    h = (n + 1) // 2

    def D(a, b):
        M = np.zeros((n, n), complex)
        for x in range(n):
            M[(x + a) % n, x] = om ** ((h * a * b + b * x) % n)
        return M

    Phi = np.zeros((n, n), complex)
    for a in range(n):
        for b in range(n):
            Phi += D((-b) % n, (a - b) % n)[:, [0]] @ D(a, b)[:, [0]].conj().T
    U = Phi / np.abs(np.linalg.eigvals(Phi)).mean()
    w, V = np.linalg.eig(U)
    lam3 = w[0] ** 3
    assert np.allclose(U @ U @ U, lam3 * np.eye(n), atol=1e-10)
    r = lam3 ** (1 / 3)
    spaces = []
    for k in range(3):
        Pk = sum(np.linalg.matrix_power(U / (r * np.exp(2j * np.pi * k / 3)), j) for j in range(3)) / 3
        u, s, _ = np.linalg.svd(Pk)
        m = int(round(np.trace(Pk).real))
        spaces.append(u[:, :m])
    return spaces


def part_b(trials=60, seed=7):
    print("=== Part B: numerical illustration, G = Z_25 (float64; NOT a proof) ===")
    n = 25
    rng = np.random.default_rng(seed)
    spaces = zauner_eigenspaces(n)
    print("Zauner eigenspace dimensions:", [B.shape[1] for B in spaces])
    best, bestB = None, None
    for t in range(trials):
        B = spaces[t % 3]
        m = B.shape[1]

        def fg(y, B=B, m=m):
            psi = B @ (y[:m] + 1j * y[m:])
            F, g = value_grad_cyclic(np.concatenate([psi.real, psi.imag]), n)
            gc = g[:n] + 1j * g[n:]
            gy = B.conj().T @ gc
            return F, np.concatenate([gy.real, gy.imag])

        res = minimize(fg, rng.normal(size=2 * m), jac=True, method="L-BFGS-B",
                       options={"maxiter": 20000, "ftol": 1e-16, "gtol": 1e-13})
        if best is None or res.fun < best.fun:
            best, bestB = res, B
        if best.fun - 1 / 13 < 1e-13:
            break
    m = bestB.shape[1]
    psi = bestB @ (best.x[:m] + 1j * best.x[m:])
    psi /= np.linalg.norm(psi)
    c = char_cyclic(psi)
    q = np.abs(c) ** 2
    q0 = q.copy()
    q0[0, 0] = np.nan
    print(f"trials used {t + 1}; best P = {best.fun:.16f}; P - 1/13 = {best.fun - 1/13:.3e}")
    print(f"max |q(z) - 1/26| over z != 0: {np.nanmax(np.abs(q0 - 1/26)):.3e}")
    Q = port_cyclic(psi)
    ev = np.sort(np.linalg.eigvalsh(Q))[::-1]
    print("Z_25 sum-port spectrum (13 largest, then max of rest):", np.round(ev[:13], 12).tolist(), f"{np.abs(ev[13:]).max():.2e}")
    print("13*Q idempotency error ||(13Q)^2 - 13Q||_max =", f"{np.abs((13*Q) @ (13*Q) - 13*Q).max():.2e}")
    np.save("analysis/aletheia_c12-no-sic_barrier_z25_fiducial.npy", psi)


if __name__ == "__main__":
    part_a()
    if "--skip-b" not in sys.argv:
        part_b()
