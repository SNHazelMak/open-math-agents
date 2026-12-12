"""Aletheia c11-global-gap: exact / rigorous checks used in draft_1.md.

Part A (exact, integer arithmetic in Z[omega]): the even relative-port Gram matrix of the F_25 Alltop
        state is B = (1/25)[e = +-d], hence spectrum (1/25)^1 (2/25)^12 on the 13-dim even space.
Part B (exact rationals): a Gaussian-rational state psi* with lambda_min(B_even(psi*)) > 1/20 > 1/25,
        certified by an exact LDL^T of the real-symmetric embedding of G - |psi|^4 W^{-1} theta.
        This refutes the sufficient condition "lambda_min(B_even) <= 1/25 for all psi".
Part C (floating sanity checks of identities proved analytically in the draft):
        tr(Q A_{u,v}) = c(u,3v)^2,  tr(Q^2) = tr(B^2) = P,  twisted-convolution purity identity.

Run:  py analysis\\aletheia_c11-global-gap_certify.py   (single-threaded; a few minutes)
"""
import sys, os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import minimize
from engine.core import purity, alltop_f25, normalize, random_state, char

D = 5
pts = [(a, b) for a in range(D) for b in range(D)]
idx = lambda a, b: (a % D) * D + (b % D)
reps = [(0, 0)]
seen = {(0, 0)}
for d in pts:
    if d not in seen:
        reps.append(d); seen.add(d); seen.add(((-d[0]) % D, (-d[1]) % D))
assert len(reps) == 13
add = lambda x, y: ((x[0] + y[0]) % D, (x[1] + y[1]) % D)
neg = lambda x: ((-x[0]) % D, (-x[1]) % D)


# ---------------------------------------------------------------- Part A
def alltop_exp(a, b):
    return (2 * (a ** 3 + 6 * a * b * b)) % D   # psi(a,b) = omega^{this}/5  (engine.core.alltop_f25)


def partA():
    # 625 * B(d,e) = sum_s omega^{E(s+d)+E(s-d)-E(s+e)-E(s-e)}; an element sum n_k omega^k of Z[omega]
    # equals the integer m iff n_k - n_0... i.e. (n_0 - m, n_1, ..., n_4) is a constant vector.
    ok = True
    for d in pts:
        for e in pts:
            cnt = [0] * 5
            for s in pts:
                k = (alltop_exp(*add(s, d)) + alltop_exp(*add(s, neg(d)))
                     - alltop_exp(*add(s, e)) - alltop_exp(*add(s, neg(e)))) % D
                cnt[k] += 1
            target = 25 if (e == d or e == neg(d)) else 0
            v = [cnt[0] - target] + cnt[1:]
            ok &= len(set(v)) == 1
    print("Part A: 625*B(d,e) = 25*[e=+-d] exactly for all 625 pairs (d,e):", ok)
    # even-space matrix: basis |0>, (|d>+|-d>)/sqrt2 -> B_even = diag(1/25, 2/25 x12)
    print("Part A: hence B_even = diag(1/25, 2/25,...,2/25); P = 1/625 + 12*4/625 =", Fr(1, 625) + 12 * Fr(4, 625),
          "(= 49/625:", Fr(1, 625) + 12 * Fr(4, 625) == Fr(49, 625), ")")
    print("        float check of P(Alltop):", purity(alltop_f25()))


# ---------------------------------------------------------------- Part B
def Xi_cols(psi):
    """25 x 13 matrix, column d = psi(s+d)psi(s-d) (no sqrt2)."""
    M = np.zeros((25, 13), complex)
    for j, d in enumerate(reps):
        for s in pts:
            M[idx(*s), j] = psi[idx(*add(s, d))] * psi[idx(*add(s, neg(d)))]
    return M


Wdiag = np.array([1.0] + [2.0] * 12)


def lam_min(psi):
    M = Xi_cols(normalize(psi)) * np.sqrt(Wdiag)[None, :]
    return np.linalg.eigvalsh(M.conj().T @ M)[0]


def ldl_pd(A):
    """Exact test that the symmetric Fraction matrix A is positive definite (all LDL pivots > 0)."""
    n = len(A)
    A = [row[:] for row in A]
    piv = []
    for k in range(n):
        p = A[k][k]
        piv.append(p)
        if p <= 0:
            return False, piv
        for i in range(k + 1, n):
            if A[i][k] != 0:
                f = A[i][k] / p
                for j in range(k + 1, n):
                    A[i][j] -= f * A[k][j]
    return True, piv


def partB():
    rng = np.random.default_rng(7)
    best, bx = -1, None
    f = lambda x: -lam_min(x[:25] + 1j * x[25:])
    for trial in range(8):
        r = minimize(f, rng.normal(size=50), method="L-BFGS-B", options={"maxiter": 4000})
        r = minimize(f, r.x, method="Nelder-Mead", options={"maxiter": 20000, "xatol": 1e-10, "fatol": 1e-14})
        if -r.fun > best:
            best, bx = -r.fun, r.x
        print(f"  trial {trial}: lambda_min = {-r.fun:.6f}  (best {best:.6f})", flush=True)
    psi = normalize(bx[:25] + 1j * bx[25:])
    print("Part B: float best lambda_min(B_even) =", lam_min(psi), " P(psi) =", purity(psi))
    # round to Gaussian rationals with denominator 10^4
    den = 10 ** 4
    re = [Fr(int(round(z.real * den)), den) for z in psi]
    im = [Fr(int(round(z.imag * den)), den) for z in psi]
    print("Part B: psi* (Gaussian rationals, denominator 10^4; index x = 5*x1 + x2):")
    print("  re:", [int(x * den) for x in re])
    print("  im:", [int(x * den) for x in im])
    n2 = sum(a * a + b * b for a, b in zip(re, im))
    # columns xi_d(s) = psi(s+d)psi(s-d), complex as (re, im) pairs of Fractions
    def mul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    P = [(re[i], im[i]) for i in range(25)]
    cols = []
    for d in reps:
        cols.append([mul(P[idx(*add(s, d))], P[idx(*add(s, neg(d)))]) for s in pts])
    # G[j,k] = <xi_j, xi_k> = sum_s conj(xi_j(s)) xi_k(s)
    G = [[None] * 13 for _ in range(13)]
    for j in range(13):
        for k in range(13):
            sr = si = Fr(0)
            for a, b in zip(cols[j], cols[k]):
                sr += a[0] * b[0] + a[1] * b[1]
                si += a[0] * b[1] - a[1] * b[0]
            G[j][k] = (sr, si)
    # B_even(psi/|psi|) = W^{1/2} conj(G) W^{1/2} / n2^2 (corrected per review_1; conj does not change the spectrum);
    # B_even - theta I > 0  <=>  G - n2^2 theta W^{-1} > 0.  SUPERSEDED by certify2.py (frozen witness, asserted).
    for theta in (Fr(1, 25), Fr(1, 20)):
        H = [[(G[j][k][0] - (n2 * n2 * theta / (1 if j == 0 else 2) if j == k else 0), G[j][k][1]) for k in range(13)]
             for j in range(13)]
        # real symmetric embedding [[R, -I],[I, R]] (PD iff the Hermitian H is PD)
        R = [[Fr(0)] * 26 for _ in range(26)]
        for j in range(13):
            for k in range(13):
                R[j][k] = H[j][k][0]; R[j + 13][k + 13] = H[j][k][0]
                R[j][k + 13] = -H[j][k][1]; R[j + 13][k] = H[j][k][1]
        assert all(R[i][j] == R[j][i] for i in range(26) for j in range(26))
        ok, piv = ldl_pd(R)
        print(f"Part B: exact LDL certifies lambda_min(B_even(psi*/|psi*|)) > {theta}: {ok};"
              f"  min pivot ~ {float(min(piv)):.3e}")
    # exact trace check: tr B_even = 1
    tr = sum(G[j][j][0] * (1 if j == 0 else 2) for j in range(13)) / (n2 * n2)
    print("Part B: exact tr B_even(psi*) =", tr)


# ---------------------------------------------------------------- Part C
def partC():
    rng = np.random.default_rng(3)
    psi = random_state(rng)
    c = char(psi)                    # c[u,v], u,v flattened indices
    # Q = tr_d |xi><xi|, xi(s,d) = psi(s+d)psi(s-d) over all d in F_5^2
    Xi = np.zeros((25, 25), complex)
    for s in pts:
        for d in pts:
            Xi[idx(*s), idx(*d)] = psi[idx(*add(s, d))] * psi[idx(*add(s, neg(d)))]
    Q = Xi @ Xi.conj().T
    B = Xi.T @ Xi.conj()
    err = 0
    for (u1, u2) in pts:
        for (v1, v2) in pts:
            # A_{u,v} = T_u M_v : (A phi)(y) = omega^{v.(y-u)} phi(y-u)
            A = np.zeros((25, 25), complex)
            for y in pts:
                x = ((y[0] - u1) % D, (y[1] - u2) % D)
                A[idx(*y), idx(*x)] = np.exp(2j * np.pi * (v1 * x[0] + v2 * x[1]) / D)
            lhs = np.trace(Q @ A)
            rhs = c[idx(u1, u2), idx(3 * v1, 3 * v2)] ** 2
            err = max(err, abs(lhs - rhs))
    print("Part C: max |tr(Q A_{u,v}) - c(u,3v)^2| =", err)
    print("Part C: tr Q =", np.trace(Q).real, " tr Q^2 =", np.trace(Q @ Q).real, " tr B^2 =", np.trace(B @ B).real,
          " P =", purity(psi))
    print("Part C: rank Q (tol 1e-10) =", np.linalg.matrix_rank(Q, tol=1e-10))
    # twisted convolution: sum_w c(w) c(z-w) omega^{-b.(a_z - a)} = 25 c(z), w=(a,b)
    err = 0
    for z in [(u, v) for u in pts for v in pts]:
        (az, bz) = z
        tot = 0
        for a in pts:
            for b in pts:
                a2 = ((az[0] - a[0]) % D, (az[1] - a[1]) % D)
                b2 = ((bz[0] - b[0]) % D, (bz[1] - b[1]) % D)
                ph = np.exp(-2j * np.pi * (b[0] * a2[0] + b[1] * a2[1]) / D)
                tot += c[idx(*a), idx(*b)] * c[idx(*a2), idx(*b2)] * ph
        err = max(err, abs(tot - 25 * c[idx(*az), idx(*bz)]))
    print("Part C: max |sum_w c(w)c(z-w)kappa(w,z) - 25 c(z)| =", err)


if __name__ == "__main__":
    partA()
    partC()
    partB()

