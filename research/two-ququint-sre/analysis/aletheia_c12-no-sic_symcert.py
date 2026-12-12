"""Round c12-no-sic: exact modular certificates excluding Z_5^2 SIC fiducials with a Clifford symmetry
of projective order 13 (and, optionally, of order 5).

Everything is computed in the prime field F_l via the ring homomorphism
    Z[zeta_65, kappa, 1/(65 l' mu)] -> F_l,  zeta_65 -> h (element of order 65),  kappa -> r (13th / 5th root of mu),
see draft_1.md Section 3 for why a full-column-rank result mod l implies full column rank over C.
Pure-Python integers only (no floating point is used for any claimed statement).  Single-threaded.

Conventions (checked below, exactly mod l):
  index x = 5*x1 + x2,  z = (a, b) in F_5^2 x F_5^2,
  A_{a,b} = T_a M_b,  T_a|x> = |x+a>,  M_b|x> = omega^{b.x}|x>,
  D_{a,b} = omega^{3 a.b} A_{a,b}  (3 = 1/2 mod 5),   D_z D_z' = omega^{[z,z']/2} D_{z+z'},
  [z, z'] = a'.b - a.b'.
For a symplectic g, Phi_g = sum_z D_{gz} E_00 D_z^dagger satisfies D_{gw} Phi_g D_w^dagger = Phi_g (exact identity, proof in draft),
hence Phi_g is proportional to the Clifford (Weil) unitary U_g.
Unknown fiducial psi = B alpha (B: basis of an eigenspace W), psi^dagger = beta^T C (C: basis of the row space of the
eigenprojector).  Equations, for every z != 0:
   (beta^T C A_z B alpha) (beta^T C A_z^dagger B alpha) - (1/26) (beta^T C B alpha)^2 = 0,
bihomogeneous of bidegree (2,2) in (alpha, beta).  Optionally multiplied by alpha_i beta_j (degree 3 linearisation).
If the coefficient matrix on the bidegree-(k,k) monomials has full column rank, then every monomial
alpha^I beta^J of that bidegree vanishes, so alpha = 0 or beta = 0, i.e. rho = psi psi^dagger = 0, contradicting tr rho = 1.
"""
from __future__ import annotations

import itertools
import random
import sys
import time

P5 = 5
N = 25
PTS = [(x1, x2) for x1 in range(5) for x2 in range(5)]
IDX = {p: 5 * p[0] + p[1] for p in PTS}
ZS = [(a1, a2, b1, b2) for a1 in range(5) for a2 in range(5) for b1 in range(5) for b2 in range(5)]


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


# ---------------------------------------------------------------- symplectic group over F_5
def sform(z, w):
    a, b = z[:2], z[2:]
    a2, b2 = w[:2], w[2:]
    return (a2[0] * b[0] + a2[1] * b[1] - a[0] * b2[0] - a[1] * b2[1]) % 5


def matvec5(g, z):
    return tuple(sum(g[i][j] * z[j] for j in range(4)) % 5 for i in range(4))


def matmul5(g, h):
    return [[sum(g[i][k] * h[k][j] for k in range(4)) % 5 for j in range(4)] for i in range(4)]


I4 = [[int(i == j) for j in range(4)] for i in range(4)]


def transvection(v, lam):
    # t(x) = x + lam [v, x] v
    cols = []
    for j in range(4):
        e = tuple(int(i == j) for i in range(4))
        s = sform(v, e)
        cols.append(tuple((e[i] + lam * s * v[i]) % 5 for i in range(4)))
    return [[cols[j][i] for j in range(4)] for i in range(4)]


def is_symplectic(g):
    basis = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    for e in basis:
        for f in basis:
            if sform(matvec5(g, e), matvec5(g, f)) != sform(e, f):
                return False
    return True


def mat_order(g, cap=1000):
    h = g
    for k in range(1, cap):
        if h == I4:
            return k
        h = matmul5(h, g)
    return None


def random_symplectic(rng, nt=12):
    g = I4
    for _ in range(nt):
        v = tuple(rng.randrange(5) for _ in range(4))
        if v == (0, 0, 0, 0):
            continue
        g = matmul5(g, transvection(v, rng.randrange(1, 5)))
    return g


def rank5(rows):
    """rank over F_5 of a list of rows."""
    m = [list(r) for r in rows]
    rk, ncol = 0, len(m[0]) if m else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(m)) if m[i][c] % 5), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][c], 3, 5)
        m[rk] = [(x * inv) % 5 for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c] % 5:
                f = m[i][c]
                m[i] = [(x - f * y) % 5 for x, y in zip(m[i], m[rk])]
        rk += 1
    return rk


# ---------------------------------------------------------------- arithmetic mod l
class Field:
    def __init__(self, l, order_needed=65):
        assert is_prime(l) and (l - 1) % order_needed == 0
        self.l = l
        # element h of exact order 65
        for x in range(2, l):
            h = pow(x, (l - 1) // 65, l)
            if pow(h, 13, l) != 1 and pow(h, 5, l) != 1:
                break
        self.h = h
        self.om = pow(h, 13, l)     # image of omega = zeta_65^13, a primitive 5th root
        self.z13 = pow(h, 5, l)     # image of zeta_13 = zeta_65^5
        assert pow(self.om, 5, l) == 1 and self.om != 1
        assert pow(self.z13, 13, l) == 1 and self.z13 != 1

    def inv(self, x):
        return pow(x % self.l, self.l - 2, self.l)


def mm(F, A, B):
    l = F.l
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) % l for col in Bt] for row in A]


def madd(F, A, B, s=1):
    return [[(a + s * b) % F.l for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mscale(F, A, s):
    return [[(a * s) % F.l for a in r] for r in A]


def ident(F):
    return [[int(i == j) for j in range(N)] for i in range(N)]


def D_exp(z):
    """D_z as dict (row, col) -> exponent of omega (entries are omega powers)."""
    a, b = z[:2], z[2:]
    ph = 3 * (a[0] * b[0] + a[1] * b[1])
    out = {}
    for x in PTS:
        row = IDX[((x[0] + a[0]) % 5, (x[1] + a[1]) % 5)]
        out[(row, IDX[x])] = (ph + b[0] * x[0] + b[1] * x[1]) % 5
    return out


def A_exp(z):
    a, b = z[:2], z[2:]
    out = {}
    for x in PTS:
        row = IDX[((x[0] + a[0]) % 5, (x[1] + a[1]) % 5)]
        out[(row, IDX[x])] = (b[0] * x[0] + b[1] * x[1]) % 5
    return out


def to_mat(F, d, dagger=False):
    M = [[0] * N for _ in range(N)]
    for (r, c), e in d.items():
        if dagger:
            M[c][r] = pow(F.om, (-e) % 5, F.l)
        else:
            M[r][c] = pow(F.om, e, F.l)
    return M


def build_phi(F, g, v=None):
    """Phi_g = sum_z D_{gz} E_00 D_z^dagger, optionally left-multiplied by D_v."""
    l = F.l
    Phi = [[0] * N for _ in range(N)]
    for z in ZS:
        Dg = D_exp(matvec5(g, z))
        Dz = D_exp(z)
        # column 0 of D_{gz}: the unique entry (row, 0)
        (rg, eg), = [((r, c), e) for (r, c), e in Dg.items() if c == 0]
        (rz, ez), = [((r, c), e) for (r, c), e in Dz.items() if c == 0]
        # (D_{gz} E_00 D_z^dag)[r, c] = D_{gz}[r,0] conj(D_z[c,0])
        Phi[rg[0]][rz[0]] = (Phi[rg[0]][rz[0]] + pow(F.om, (eg - ez) % 5, l)) % l
    if v is not None:
        Phi = mm(F, to_mat(F, D_exp(v)), Phi)
    return Phi


def check_D_law(F, samples=60, rng=None):
    rng = rng or random.Random(1)
    for _ in range(samples):
        z = rng.choice(ZS)
        w = rng.choice(ZS)
        lhs = mm(F, to_mat(F, D_exp(z)), to_mat(F, D_exp(w)))
        s = tuple((p + q) % 5 for p, q in zip(z, w))
        rhs = mscale(F, to_mat(F, D_exp(s)), pow(F.om, (3 * sform(z, w)) % 5, F.l))
        if lhs != rhs:
            return False
    return True


def mpow(F, A, k):
    R = ident(F)
    B = A
    while k:
        if k & 1:
            R = mm(F, R, B)
        B = mm(F, B, B)
        k >>= 1
    return R


def nth_roots(F, mu, n):
    l = F.l
    return [x for x in range(1, l) if pow(x, n, l) == mu % l]


def eigenprojectors(F, Phi, n, zeta_n):
    """Given Phi^n = mu I (checked), return the n spectral projectors of U = Phi/r."""
    l = F.l
    Pn = mpow(F, Phi, n)
    mu = Pn[0][0]
    assert all(Pn[i][j] == (mu if i == j else 0) for i in range(N) for j in range(N)), "Phi^n not scalar"
    assert mu != 0
    roots = nth_roots(F, mu, n)
    if not roots:
        return None, mu
    r = roots[0]
    U = mscale(F, Phi, F.inv(r))
    pows = [ident(F)]
    for _ in range(n - 1):
        pows.append(mm(F, pows[-1], U))
    ninv = F.inv(n)
    projs = []
    for k in range(n):
        Pk = [[0] * N for _ in range(N)]
        for j in range(n):
            c = pow(zeta_n, (-k * j) % n, l)
            Pk = madd(F, Pk, pows[j], c)
        projs.append(mscale(F, Pk, ninv))
    return projs, mu


def rref_rank(F, rows, ncols):
    l = F.l
    m = [r[:] for r in rows]
    rk = 0
    for c in range(ncols):
        piv = None
        for i in range(rk, len(m)):
            if m[i][c] % l:
                piv = i
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = F.inv(m[rk][c])
        m[rk] = [(x * inv) % l for x in m[rk]]
        prow = m[rk]
        for i in range(len(m)):
            if i != rk and m[i][c]:
                f = m[i][c]
                m[i] = [(x - f * y) % l for x, y in zip(m[i], prow)]
        rk += 1
        if rk == len(m):
            break
    return rk


def independent_cols(F, Pk, want):
    """greedily choose `want` columns of Pk independent mod l; returns indices."""
    chosen = []
    for j in range(N):
        cols = [[Pk[i][c] for i in range(N)] for c in chosen + [j]]
        if rref_rank(F, cols, N) == len(chosen) + 1:
            chosen.append(j)
            if len(chosen) == want:
                break
    return chosen


def monomials(m, k):
    return list(itertools.combinations_with_replacement(range(m), k))


def certify_eigenspace(F, Pk, degree_extra=0, nz_limit=None):
    """Return (dim, rank, ncols) for the linearised flatness system on the eigenspace im(Pk)."""
    l = F.l
    dim = sum(Pk[i][i] for i in range(N)) % l
    assert dim <= N
    if dim == 0:
        return 0, 0, 0
    cj = independent_cols(F, Pk, dim)
    assert len(cj) == dim
    Bm = [[Pk[i][c] for c in cj] for i in range(N)]                       # 25 x m
    PkT = [list(r) for r in zip(*Pk)]
    ri = independent_cols(F, PkT, dim)                                    # rows of Pk
    assert len(ri) == dim
    Cm = [Pk[i][:] for i in ri]                                           # m x 25
    m = dim
    CB = mm(F, Cm, Bm)                                                    # m x m, tr-form
    inv26 = F.inv(26)
    deg = 2 + degree_extra
    amon = monomials(m, deg)
    bmon = amon
    col_index = {(a, b): i for i, (a, b) in enumerate(itertools.product(amon, bmon))}
    ncols = len(col_index)
    rows = []
    zlist = [z for z in ZS if z != (0, 0, 0, 0)]
    if nz_limit:
        zlist = zlist[:nz_limit]
    mult = [((), ())] if degree_extra == 0 else list(itertools.product(monomials(m, degree_extra), monomials(m, degree_extra)))
    for z in zlist:
        Az = to_mat(F, A_exp(z))
        Azd = to_mat(F, A_exp(z), dagger=True)
        X = mm(F, mm(F, Cm, Az), Bm)          # bilinear form beta^T X alpha
        Y = mm(F, mm(F, Cm, Azd), Bm)
        # polynomial in (alpha, beta): sum_{i,j,k,t} X[j][i] Y[t][k] beta_j alpha_i beta_t alpha_k - inv26 CB.. CB..
        poly = {}
        for i in range(m):
            for j in range(m):
                for k in range(m):
                    for t in range(m):
                        c = (X[j][i] * Y[t][k] - inv26 * CB[j][i] * CB[t][k]) % l
                        if c:
                            key = (tuple(sorted((i, k))), tuple(sorted((j, t))))
                            poly[key] = (poly.get(key, 0) + c) % l
        for (ea, eb) in mult:
            row = [0] * ncols
            for (ka, kb), c in poly.items():
                key = (tuple(sorted(ka + ea)), tuple(sorted(kb + eb)))
                row[col_index[key]] = (row[col_index[key]] + c) % l
            if any(row):
                rows.append(row)
    rk = rref_rank(F, rows, ncols)
    return m, rk, ncols


def find_order(rng, target, tries=200000, extra=None):
    for _ in range(tries):
        g = random_symplectic(rng)
        if mat_order(g) == target and (extra is None or extra(g)):
            return g
    return None


def run_order13(out):
    rng = random.Random(20240613)
    g = find_order(rng, 13)
    assert g is not None and is_symplectic(g)
    out(f"g (order 13, symplectic) = {g}")
    gm1 = [[(g[i][j] - I4[i][j]) % 5 for j in range(4)] for i in range(4)]
    out(f"rank_F5(g - I) = {rank5(gm1)}  (4 => no nonzero fixed vector)")
    for l in [p for p in range(131, 200000, 130) if is_prime(p)]:
        F = Field(l)
        assert check_D_law(F)
        Phi = build_phi(F, g)
        # intertwining check D_{gw} Phi = Phi D_w for all w (exact mod l)
        basis = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
        ok = all(mm(F, to_mat(F, D_exp(matvec5(g, w))), Phi) == mm(F, Phi, to_mat(F, D_exp(w))) for w in basis + ZS[:: 7])
        projs, mu = eigenprojectors(F, Phi, 13, F.z13)
        if projs is None:
            out(f"l = {l}: mu = Phi^13 scalar = {mu} is not a 13th power mod l; next prime")
            continue
        out(f"l = {l}: omega -> {F.om}, zeta13 -> {F.z13}; D-law ok; intertwining ok on sampled w: {ok}; Phi^13 = {mu} I")
        # sanity: projectors are idempotent, orthogonal, sum to I
        S = [[0] * N for _ in range(N)]
        for Pk in projs:
            S = madd(F, S, Pk)
            assert mm(F, Pk, Pk) == Pk
        assert S == ident(F)
        dims = [sum(Pk[i][i] for i in range(N)) % l for Pk in projs]
        out(f"eigenspace dimensions (mod l, all < l so exact): {dims}")
        all_ok = True
        for k, Pk in enumerate(projs):
            for e in range(0, 4):
                m, rk, nc = certify_eigenspace(F, Pk, degree_extra=e)
                status = "FULL COLUMN RANK (no fiducial)" if rk == nc else "rank deficient (inconclusive at this degree)"
                out(f"  eigenspace k={k:2d}: dim {m}, multiplier bidegree ({e},{e}), monomial bidegree ({2+e},{2+e}): "
                    f"{nc} columns, rank {rk}  -> {status}")
                if rk == nc:
                    break
            all_ok &= (rk == nc)
        out(f"ORDER-13 CERTIFICATE at l={l}: {'ALL eigenspaces excluded' if all_ok else 'NOT complete'}")
        if all_ok:
            return all_ok, g, l
    return False, g, None


def coset_reps(g):
    """representatives of F_5^4 / im(g - I)."""
    gm1 = [[(g[i][j] - I4[i][j]) % 5 for j in range(4)] for i in range(4)]
    im = set()
    for z in ZS:
        im.add(matvec5(gm1, z))
    reps, seen = [], set()
    for v in ZS:
        if v in seen:
            continue
        reps.append(v)
        for w in im:
            seen.add(tuple((a + b) % 5 for a, b in zip(v, w)))
    return reps


def run_order5(out):
    """EXPLORATORY (exact mod l, but no exclusion is claimed): eigenspace dimensions of order-5 Clifford elements
    D_v U_g, g unipotent, v over F_5^4 / im(g - I)."""
    rng = random.Random(55)
    F = Field(131)
    reps = {}
    for g in (transvection((1, 0, 0, 0), 1), transvection((1, 0, 0, 0), 2)):
        reps[("transvection", g[0][2], g[0][3], g[1][2], g[1][3])] = g
    for _ in range(4000):
        g = random_symplectic(rng)
        if mat_order(g) != 5:
            continue
        gm1 = [[(g[i][j] - I4[i][j]) % 5 for j in range(4)] for i in range(4)]
        key = (rank5(gm1), rank5(matmul5(gm1, gm1)), rank5(matmul5(matmul5(gm1, gm1), gm1)))
        reps.setdefault(key, g)
    out("--- order-5 exploration (no claim) ---")
    for key, g in reps.items():
        assert is_symplectic(g) and mat_order(g) == 5
        base = build_phi(F, g)
        hist = {}
        cr = coset_reps(g)
        for v in cr:
            Phi = mm(F, to_mat(F, D_exp(v)), base) if any(v) else base
            projs, mu = eigenprojectors(F, Phi, 5, F.om)
            if projs is None:
                hist["(no 5th root mod l)"] = hist.get("(no 5th root mod l)", 0) + 1
                continue
            dims = tuple(sorted(sum(Pk[i][i] for i in range(N)) % F.l for Pk in projs))
            hist[dims] = hist.get(dims, 0) + 1
        out(f"type {key}: {len(cr)} lifts v in F_5^4/im(g-I); eigenspace-dimension multisets: {hist}")


def main():
    t0 = time.time()
    lines = []

    def out(s):
        print(s)
        sys.stdout.flush()
        lines.append(s)

    ok13, g, l = run_order13(out)
    out(f"elapsed {time.time() - t0:.1f}s")
    if "--no-order5" not in sys.argv:
        run_order5(out)
        out(f"elapsed {time.time() - t0:.1f}s")
    return ok13


if __name__ == "__main__":
    main()
