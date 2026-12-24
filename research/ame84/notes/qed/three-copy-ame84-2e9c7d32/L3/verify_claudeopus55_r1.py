"""L3: exact check that one rational assignment of the three free three-copy
moments of AME(8,4) makes every Appendix A block (Pandya, arXiv:2612.37243v1)
positive semidefinite, for the ordinary AND the transposed family at once.

Written independently of ../check_baseline.py:
  * letters are explicit elements of S_3 (tuples), the 72-element symmetry
    group on multiplicities is generated from tau*g*sigma and g -> g^{-1};
  * the representation pi and the entries A,B,C,D are derived from pi(r), pi(s)
    by multiplication (homomorphism checked exactly);
  * auxiliary contractions v_j^* M^{(x)m} v_k are expanded by brute-force
    enumeration of all pairs of bit strings (no closed-form counting);
  * letter polynomials are expanded with exact Z[omega] coefficients and every
    coefficient is checked to be real (no "take the real part" step);
  * PSD is certified by Sylvester's criterion for PSD (ALL principal minors
    >= 0, exact Fractions), not by Schur complements.
Controls (sections C1-C3) check the construction itself on explicit operators
and on explicit states.  Run:  python -B verify_claudeopus55_r1.py   (asserts on failure).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "ame15-3-v2-verification.zip"

# ---------------------------------------------------------------- Z[omega]
# a + b*omega, omega = exp(2 pi i/3), omega^2 = -1 - omega.


def zmul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


ZERO, ONE, OMEGA = (0, 0), (1, 0), (0, 1)
OMEGA2 = zmul(OMEGA, OMEGA)
assert OMEGA2 == (-1, -1) and zmul(OMEGA, OMEGA2) == ONE


def zconj(x):  # conj(a + b w) = a + b w^2 = (a - b) - b w
    return (x[0] - x[1], -x[1])


# ---------------------------------------------------------------- S_3 letters
def compose(p, q):  # (p o q)(i) = p(q(i)); copies are 0,1,2
    return tuple(p[q[i]] for i in range(3))


def inverse(p):
    out = [0, 0, 0]
    for i, pi in enumerate(p):
        out[pi] = i
    return tuple(out)


E = (0, 1, 2)
R = (1, 2, 0)          # 3-cycle
S = (1, 0, 2)          # swaps copies 0,1; fixes copy 2 ("copy three")
R2 = compose(R, R)
LETTERS = [E, R, R2, S, compose(R, S), compose(R2, S)]   # e r r2 s rs r2s
NAMES = ["e", "r", "r2", "s", "rs", "r2s"]
assert len(set(LETTERS)) == 6
IDX = {g: i for i, g in enumerate(LETTERS)}


def sign(p):
    return 1 if IDX[p] < 3 else -1


assert all(sign(compose(p, q)) == sign(p) * sign(q) for p in LETTERS for q in LETTERS)


def symmetry_group():
    """Index permutations of the 6 letters induced by g -> t g u and g -> g^-1."""
    gens = set()
    for t in LETTERS:
        for u in LETTERS:
            gens.add(tuple(IDX[compose(compose(t, g), u)] for g in LETTERS))
    gens.add(tuple(IDX[inverse(g)] for g in LETTERS))
    group = {tuple(range(6))}
    frontier = list(group)
    while frontier:
        new = []
        for x in frontier:
            for y in gens:
                z = tuple(y[x[i]] for i in range(6))
                if z not in group:
                    group.add(z)
                    new.append(z)
        frontier = new
    return sorted(group)


GROUP = symmetry_group()
assert len(GROUP) == 72
for p in GROUP:  # preserves or exchanges the even/odd triples
    images = {frozenset(p[i] for i in (0, 1, 2)), frozenset(p[i] for i in (3, 4, 5))}
    assert images == {frozenset((0, 1, 2)), frozenset((3, 4, 5))}


def act(p, mult):
    out = [0] * 6
    for i, c in enumerate(mult):
        out[p[i]] += c
    return tuple(out)


@lru_cache(maxsize=None)
def canon(mult):
    return min(act(p, mult) for p in GROUP)


def compositions(n, parts):
    if parts == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for rest in compositions(n - i, parts - 1):
            yield (i,) + rest


def lemma1_value(n, d, mult):
    """Lemma 1 (copy deletion) for ONE representative; None if it does not apply."""
    ne, nr, nr2, ns, nrs, nr2s = mult
    k = n - ne - ns          # parties whose letter moves copy three
    if k > n // 2:
        return None
    h = nr + nr2 + ns        # letters acting as the swap on copies 1,2 after deletion
    return Fraction(1, d ** (k + min(h, n - h)))


def orbit_table(n, d):
    orbits = defaultdict(list)
    for mult in compositions(n, 6):
        orbits[canon(mult)].append(mult)
    fixed, free = {}, []
    for key, members in orbits.items():
        vals = {lemma1_value(n, d, m) for m in members} - {None}
        assert len(vals) <= 1, (key, vals)   # all applicable deletions agree
        if vals:
            fixed[key] = vals.pop()
        else:
            free.append(key)
    return sorted(orbits), fixed, sorted(free)


# ------------------------------------------------- local forms (6 letters)
def pi_rep():
    """2-dim irrep: pi(r) = diag(w, w^2), pi(s) = sigma_x; extended multiplicatively."""
    def mm(X, Y):
        return tuple(tuple(zadd(zmul(X[i][0], Y[0][j]), zmul(X[i][1], Y[1][j]))
                           for j in range(2)) for i in range(2))
    I2 = ((ONE, ZERO), (ZERO, ONE))
    pr = ((OMEGA, ZERO), (ZERO, OMEGA2))
    ps = ((ZERO, ONE), (ONE, ZERO))
    rep = {E: I2, R: pr, R2: mm(pr, pr), S: ps}
    rep[LETTERS[4]] = mm(pr, ps)
    rep[LETTERS[5]] = mm(rep[R2], ps)
    for p in LETTERS:
        for q in LETTERS:
            assert rep[compose(p, q)] == mm(rep[p], rep[q])
    return rep


PI = pi_rep()


def ordinary_forms():
    """[X, Y, A, B, C, D] as coefficient lists over the letters, in Z[omega]."""
    X = [ONE] * 6
    Y = [(sign(g), 0) for g in LETTERS]
    A, B, C, D = ([PI[g][i][j] for g in LETTERS] for i, j in ((0, 0), (0, 1), (1, 0), (1, 1)))
    return [X, Y, A, B, C, D]


def transposed_forms(d):
    """Pandya Appendix A coefficient rows of X',Y',A',B',C',D' (before transposition)."""
    rows = [(d + 1, -1, -1, d + 1, -1, -1),
            (d - 1, 1, 1, 1 - d, -1, -1),
            (0, 1, 1, 0, 1, 1),
            (0, -1, 1, 0, 1, -1),
            (0, 1, -1, 0, 1, -1),
            (0, -1, -1, 0, 1, 1)]
    return [[(c, 0) for c in row] for row in rows]


# ------------------------------------------------- block polynomials
def contraction(m, vj, vk):
    """Brute force: sum_{x,y in {0,1}^m} vj(|x|) vk(|y|) prod_t M[x_t][y_t].
    Returns Counter over (#00,#01,#10,#11) = exponents of (A,B,C,D)."""
    out = Counter()
    strings = list(product((0, 1), repeat=m))
    for x in strings:
        cx = vj.get(sum(x), 0)
        if not cx:
            continue
        for y in strings:
            cy = vk.get(sum(y), 0)
            if not cy:
                continue
            cnt = [0, 0, 0, 0]
            for a, b in zip(x, y):
                cnt[2 * a + b] += 1
            out[tuple(cnt)] += cx * cy
    return out


def form_polynomial(a, b, c, m, vj, vk):
    """X^a Y^b (AD-BC)^c v_j^* M^{(x)m} v_k as Counter over exponents of (X,Y,A,B,C,D)."""
    out = Counter()
    con = contraction(m, vj, vk)
    for t in range(c + 1):   # (AD - BC)^c = sum_t C(c,t) (AD)^(c-t) (-BC)^t
        coef = comb(c, t) * (-1) ** t
        for (n00, n01, n10, n11), x in con.items():
            out[(a, b, n00 + c - t, n01 + t, n10 + t, n11 + c - t)] += coef * x
    return {k_: x for k_, x in out.items() if x}   # keep negative coefficients


def letter_expander(forms):
    @lru_cache(maxsize=None)
    def power(i, k):
        poly = {(0,) * 6: ONE}
        for _ in range(k):
            nxt = defaultdict(lambda: ZERO)
            for mon, x in poly.items():
                for j, cj in enumerate(forms[i]):
                    if cj != ZERO:
                        mm = list(mon)
                        mm[j] += 1
                        mm = tuple(mm)
                        nxt[mm] = zadd(nxt[mm], zmul(x, cj))
            poly = {m_: v for m_, v in nxt.items() if v != ZERO}
        return poly

    @lru_cache(maxsize=None)
    def monomial(exps):
        poly = {(0,) * 6: ONE}
        for i, k in enumerate(exps):
            if k:
                q = power(i, k)
                nxt = defaultdict(lambda: ZERO)
                for m1, x in poly.items():
                    for m2, y in q.items():
                        mm = tuple(u + v for u, v in zip(m1, m2))
                        nxt[mm] = zadd(nxt[mm], zmul(x, y))
                poly = {m_: v for m_, v in nxt.items() if v != ZERO}
        return poly

    def expand(formpoly, require_real=True):
        acc = defaultdict(lambda: ZERO)
        for exps, x in formpoly.items():
            for mon, y in monomial(exps).items():
                acc[mon] = zadd(acc[mon], zmul((x, 0), y))
        coll = defaultdict(lambda: ZERO)
        for mon, v in acc.items():
            if v != ZERO:
                if require_real:
                    assert v[1] == 0, "non-real letter coefficient"
                coll[canon(mon)] = zadd(coll[canon(mon)], v)
        return {k_: v for k_, v in coll.items() if v != ZERO}

    return expand


def block_spaces(n, partial):
    """Appendix A: yields (a,b,c,m, basis) with basis a list of dicts weight->coef."""
    for m in range(n + 1):
        for c in range((n - m) // 2 + 1):
            for b in range(n - m - 2 * c + 1):
                a = n - m - 2 * c - b
                eps = (-1) ** (b + c)
                if partial:
                    basis = [{j: 1} for j in range(m + 1) if (j - b - c) % 2 == 0]
                else:
                    basis = []
                    for j in range(m // 2 + 1):
                        if (m - 2 * j) % 3:
                            continue
                        v = Counter({j: 1})
                        v[m - j] += eps
                        v = {k_: x for k_, x in v.items() if x}
                        if v:
                            basis.append(v)
                if basis:
                    yield a, b, c, m, basis


def build_blocks(n, d, partial):
    expand = letter_expander(transposed_forms(d) if partial else ordinary_forms())
    blocks = []
    for a, b, c, m, basis in block_spaces(n, partial):
        polys = [[expand(form_polynomial(a, b, c, m, vj, vk)) for vk in basis] for vj in basis]
        for i in range(len(basis)):
            for j in range(len(basis)):
                assert polys[i][j] == polys[j][i]        # symmetric
        blocks.append(((a, b, c, m), basis, polys))
    return blocks


def evaluate(polys, F):
    """Entries sum_eta c(eta) F(eta); coefficients are real (checked) integers."""
    return [[sum(Fraction(v[0]) * F[k_] for k_, v in p.items()) for p in row] for row in polys]


# ------------------------------------------------- exact PSD certificate
def det(mat):
    a = [row[:] for row in mat]
    n = len(a)
    val = Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if a[r][i] != 0), None)
        if p is None:
            return Fraction(0)
        if p != i:
            a[i], a[p] = a[p], a[i]
            val = -val
        val *= a[i][i]
        for r in range(i + 1, n):
            f = a[r][i] / a[i][i]
            if f:
                for cidx in range(i, n):
                    a[r][cidx] -= f * a[i][cidx]
    return val


def rank(mat):
    a = [row[:] for row in mat]
    rk, rows, cols = 0, len(a), len(a[0]) if a else 0
    for cidx in range(cols):
        p = next((r for r in range(rk, rows) if a[r][cidx] != 0), None)
        if p is None:
            continue
        a[rk], a[p] = a[p], a[rk]
        for r in range(rows):
            if r != rk and a[r][cidx] != 0:
                f = a[r][cidx] / a[rk][cidx]
                a[r] = [x - f * y for x, y in zip(a[r], a[rk])]
        rk += 1
    return rk


def psd_by_principal_minors(mat):
    """Real symmetric G is PSD iff every principal minor is >= 0."""
    n = len(mat)
    worst = None
    for size in range(1, n + 1):
        for idx in combinations(range(n), size):
            mnr = det([[mat[i][j] for j in idx] for i in idx])
            if mnr < 0:
                return False, (idx, mnr)
            worst = mnr if worst is None or (mnr < worst) else worst
    return True, None


# ------------------------------------------------- the witness
WITNESS = {  # canonical counts in Pandya order (x,y,z,u,v,w) -> F = 4^8 * L
    (0, 0, 0, 2, 3, 3): Fraction(2822917476241547, 762939453125000),
    (0, 1, 1, 2, 2, 2): Fraction(376712317267753, 152587890625000),
    (1, 1, 1, 1, 2, 2): Fraction(823984012041813, 6103515625000000),
}


def check_witness_against_archive(free):
    scale, *vals = map(int, ZipFile(ARCHIVE).read("scan/c8_4.trial").split())
    arch = sorted(Fraction(v, scale) for v in vals)
    mine = sorted(WITNESS.values())
    assert arch == mine, (arch, mine)
    assert sorted(canon(k) for k in WITNESS) == sorted(free)


def nullspace(mat):
    """Exact basis of {x : mat x = 0} over Q."""
    a = [row[:] for row in mat]
    rows, cols = len(a), len(a[0])
    pivots, rk = [], 0
    for cidx in range(cols):
        p = next((r for r in range(rk, rows) if a[r][cidx] != 0), None)
        if p is None:
            continue
        a[rk], a[p] = a[p], a[rk]
        pv = a[rk][cidx]
        a[rk] = [x / pv for x in a[rk]]
        for r in range(rows):
            if r != rk and a[r][cidx] != 0:
                f = a[r][cidx]
                a[r] = [x - f * y for x, y in zip(a[r], a[rk])]
        pivots.append(cidx)
        rk += 1
    basis = []
    for fcol in (c_ for c_ in range(cols) if c_ not in pivots):
        x = [Fraction(0)] * cols
        x[fcol] = Fraction(1)
        for r, pc in enumerate(pivots):
            x[pc] = -a[r][fcol]
        basis.append(x)
    return basis


def check_open_neighbourhood(blocks_by_family, F, free):
    """For every block: ker G(F*) is annihilated by each free-coordinate coefficient
    matrix G_eta.  Then G(F) = G(F*) + sum_eta delta_eta G_eta vanishes on ker G(F*) and
    is a small perturbation of a positive definite form on its orthogonal complement,
    so all blocks stay PSD for all sufficiently small delta in R^3."""
    for blocks in blocks_by_family:
        for key, basis, polys in blocks:
            G = evaluate(polys, F)
            K = nullspace(G)
            for eta in free:
                Ge = [[Fraction(p.get(eta, (0, 0))[0]) for p in row] for row in polys]
                for x in K:
                    assert all(sum(g * xi for g, xi in zip(row, x)) == 0 for row in Ge), key
    print("  N: in every block ker G(F*) is annihilated by all three free-coordinate coefficient "
          "matrices (exact) => an open neighbourhood of F* in R^3 is feasible")


def main_84():
    n, d = 8, 4
    keys, fixed, free = orbit_table(n, d)
    print(f"(8,4): {len(keys)} orbits of multiplicity vectors, {len(fixed)} fixed by Lemma 1, "
          f"{len(free)} free")
    assert (len(keys), len(fixed), len(free)) == (57, 54, 3)
    for k_ in free:
        print("  free orbit (canonical, letters e r r2 s rs r2s):", k_)
    check_witness_against_archive(free)
    print("  witness values agree exactly with Pandya's archive scan/c8_4.trial")
    F = {k_: d ** n * v for k_, v in fixed.items()}
    for k_, v in WITNESS.items():
        F[canon(k_)] = v
    report = []
    families = []
    for partial in (False, True):
        blocks = build_blocks(n, d, partial)
        families.append(blocks)
        nb = dim = rk = 0
        usage = Counter()
        for (a, b, c, m), basis, polys in blocks:
            G = evaluate(polys, F)
            ok, bad = psd_by_principal_minors(G)
            assert ok, ((a, b, c, m), bad)
            r_ = rank(G)
            nb += 1
            dim += len(G)
            rk += r_
            for row in polys:
                for p in row:
                    for k_ in p:
                        if k_ in free:
                            usage[k_] += 1
            report.append((partial, (a, b, c, m), len(G), r_,
                           [[str(x) for x in row] for row in G], basis))
        fam = "transposed" if partial else "ordinary"
        print(f"  {fam}: {nb} blocks, total dimension {dim}, total rank {rk}; "
              f"ALL principal minors >= 0 (exact)")
        print(f"    free orbits occurring in {fam} entries:", dict(usage))
        if partial:
            assert (nb, dim, rk) == (83, 149, 82)
        else:
            assert (nb, dim, rk) == (51, 54, 54)
    check_open_neighbourhood(families, F, free)
    return F, fixed, free, report


# ------------------------------------------------- supplementary: full u-span, exact over Q(omega)
def qmul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def qsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qinv(x):
    a, b = x
    nrm = a * a - a * b + b * b           # N(a + b w) > 0 for x != 0
    c = (a - b, -b)                       # conjugate
    return (c[0] / nrm, c[1] / nrm)


def qdet(mat):
    a = [row[:] for row in mat]
    n = len(a)
    val = (Fraction(1), Fraction(0))
    for i in range(n):
        p = next((r for r in range(i, n) if a[r][i] != (0, 0)), None)
        if p is None:
            return (Fraction(0), Fraction(0))
        if p != i:
            a[i], a[p] = a[p], a[i]
            val = (-val[0], -val[1])
        val = qmul(val, a[i][i])
        inv = qinv(a[i][i])
        for r in range(i + 1, n):
            f = qmul(a[r][i], inv)
            if f != (0, 0):
                for cidx in range(i, n):
                    a[r][cidx] = qsub(a[r][cidx], qmul(f, a[i][cidx]))
    return val


def supplementary_full_span(F):
    """For every (a,b,c,m) and BOTH families, the Hermitian matrix on the full span of
    u_0..u_m (no parity / bit-flip / mod-3 restriction) is PSD at the witness: all
    principal minors are real and >= 0, exactly in Q(omega)."""
    n, d = 8, 4
    total = dims = 0
    for partial in (False, True):
        expand = letter_expander(transposed_forms(d) if partial else ordinary_forms())
        for m in range(n + 1):
            for c in range((n - m) // 2 + 1):
                for b in range(n - m - 2 * c + 1):
                    a = n - m - 2 * c - b
                    basis = [{j: 1} for j in range(m + 1)]
                    G = []
                    for vj in basis:
                        row = []
                        for vk in basis:
                            p = expand(form_polynomial(a, b, c, m, vj, vk), require_real=False)
                            row.append((sum(Fraction(v[0]) * F[k_] for k_, v in p.items()),
                                        sum(Fraction(v[1]) * F[k_] for k_, v in p.items())))
                        G.append(row)
                    N = len(G)
                    for i in range(N):
                        for j in range(N):
                            x, y = G[i][j], G[j][i]
                            assert (x[0] - x[1], -x[1]) == y     # Hermitian
                    for size in range(1, N + 1):
                        for idx in combinations(range(N), size):
                            mnr = qdet([[G[i][j] for j in idx] for i in idx])
                            assert mnr[1] == 0 and mnr[0] >= 0, ((partial, a, b, c, m), idx, mnr)
                    total += 1
                    dims += N
    print(f"S (supplementary): {total} full u-span Hermitian blocks (both families, total "
          f"dimension {dims}), all principal minors real and >= 0 (exact, Q(omega))")


# ================================================= CONTROLS
def perm_op(g, d):
    """Permutation operator on (C^d)^{(x)3}: copy i of the input goes to copy g(i)."""
    D3 = d ** 3
    P = [[0] * D3 for _ in range(D3)]
    for idx in product(range(d), repeat=3):
        out = [0, 0, 0]
        for i in range(3):
            out[g[i]] = idx[i]
        P[(out[0] * d + out[1]) * d + out[2]][(idx[0] * d + idx[1]) * d + idx[2]] = 1
    return P


def control_local_operators(d):
    """C1: X,Y,M >= 0 and X',Y',M'^Gamma >= 0 at one party, exactly (idempotency)."""
    D3 = d ** 3
    P = [perm_op(g, d) for g in LETTERS]
    for g, h in product(range(6), repeat=2):  # P is a homomorphism for 'compose'
        gh = IDX[compose(LETTERS[g], LETTERS[h])]
        prod_ = [[sum(P[g][i][k] * P[h][k][j] for k in range(D3) if P[g][i][k]) for j in range(D3)]
                 for i in range(D3)]
        assert prod_ == P[gh]

    def combo(coefs):  # sum coef_g P_g over Z[omega]
        out = [[ZERO] * D3 for _ in range(D3)]
        for cg, Pg in zip(coefs, P):
            if cg != ZERO:
                for i in range(D3):
                    for j in range(D3):
                        if Pg[i][j]:
                            out[i][j] = zadd(out[i][j], cg)
        return out

    def block(Am, Bm, Cm, Dm):
        top = [ra + rb for ra, rb in zip(Am, Bm)]
        bot = [rc + rd for rc, rd in zip(Cm, Dm)]
        return top + bot

    def matmul(X, Y):
        n_ = len(X)
        Yt = list(zip(*Y))
        out = []
        for i in range(n_):
            row = []
            nz = [(k, X[i][k]) for k in range(n_) if X[i][k] != ZERO]
            for j in range(n_):
                acc = ZERO
                for k, x in nz:
                    y = Yt[j][k]
                    if y != ZERO:
                        acc = zadd(acc, zmul(x, y))
                row.append(acc)
            out.append(row)
        return out

    def hermitian(X):
        return all(X[i][j] == zconj(X[j][i]) for i in range(len(X)) for j in range(len(X)))

    def scaled(X, s):
        return [[(s * x[0], s * x[1]) for x in row] for row in X]

    def ptrans3(X):  # transpose copy three (least significant digit) of every entry
        out = [[ZERO] * D3 for _ in range(D3)]
        for i in range(D3):
            for j in range(D3):
                i3, j3 = i % d, j % d
                out[i - i3 + j3][j - j3 + i3] = X[i][j]
        return out

    def ptrans3_block(Mb):
        h = D3
        parts = [[[row[c0:c0 + h] for row in Mb[r0:r0 + h]] for c0 in (0, h)] for r0 in (0, h)]
        t = [[ptrans3(parts[r][c]) for c in range(2)] for r in range(2)]
        return block(t[0][0], t[0][1], t[1][0], t[1][1])

    X, Y, A, B, C, Dm = (combo(f) for f in ordinary_forms())
    M = block(A, B, C, Dm)
    for Op, lam in ((X, 6), (Y, 6), (M, 6)):
        assert hermitian(Op) and matmul(Op, Op) == scaled(Op, lam)
    Xp, Yp, Ap, Bp, Cp, Dp = (combo(f) for f in transposed_forms(d))
    Mp = ptrans3_block(block(Ap, Bp, Cp, Dp))
    Xt, Yt_ = ptrans3(Xp), ptrans3(Yp)
    for Op, lam in ((Xt, 2 * (d + 1)), (Yt_, 2 * (d - 1)), (Mp, 4 * d)):
        assert hermitian(Op) and matmul(Op, Op) == scaled(Op, lam)
    print(f"C1 (d={d}): X^2=6X, Y^2=6Y, M^2=6M; (X')^G^2=2(d+1)(X')^G, (Y')^G^2=2(d-1)(Y')^G, "
          f"(M')^G^2=4d (M')^G; all Hermitian -> all PSD (exact)")


def state_moments(psi, n, d, conj_third=False):
    """Exact/numeric site-averaged three-copy moments of a state (numpy array)."""
    import numpy as np
    letters = "abcdefghijklmnopqrstuvwxyz"
    assert n <= 4
    acc = defaultdict(complex)
    cnt = Counter()
    for assign in product(range(6), repeat=n):
        # <psi^3| W |psi^3>, W at party p sends copy i to copy g(i):
        # ket copy i index at party p becomes bra copy g(i) index.
        bra = [[letters[3 * p + i] for p in range(n)] for i in range(3)]
        ket = [[None] * n for _ in range(3)]
        for p, gi in enumerate(assign):
            g = LETTERS[gi]
            for i in range(3):
                ket[i][p] = bra[g[i]][p]
        sub = ",".join("".join(x) for x in bra + ket)
        thirds = [psi, psi, psi]
        val = np.einsum(sub, *[np.conj(t) for t in thirds], *thirds)
        mult = tuple(Counter(assign)[i] for i in range(6))
        acc[mult] += val
        cnt[mult] += 1
    return {mult: acc[mult] / cnt[mult] for mult in acc}


def control_states():
    """C2/C3: the block construction is positive on real states (soundness of the code)."""
    import numpy as np
    n, d = 4, 3
    keys, fixed, free = orbit_table(n, d)
    # AME(4,3): uniform superposition of the [4,2,3] code [I|B], B=[[1,1],[1,2]] over F_3.
    psi = np.zeros((d,) * n)
    for x0, x1 in product(range(3), repeat=2):
        psi[x0, x1, (x0 + x1) % 3, (x0 + 2 * x1) % 3] = 1 / 3
    rng = np.random.default_rng(20261224)
    rand = rng.normal(size=(d,) * n) + 1j * rng.normal(size=(d,) * n)
    rand /= np.linalg.norm(rand)
    blocks = {pt: build_blocks(n, d, pt) for pt in (False, True)}
    for name, st in (("AME(4,3) code state", psi), ("random complex state", rand)):
        mom = state_moments(st, n, d)
        Fo = defaultdict(list)
        for mult, v in mom.items():
            Fo[canon(mult)].append(v.real)
        for k_, vs in Fo.items():   # Re-moment is constant on symmetry orbits
            assert max(vs) - min(vs) < 1e-12, (name, k_, vs)
        F = {k_: d ** n * vs[0] for k_, vs in Fo.items()}
        if name.startswith("AME"):
            for k_, v in fixed.items():
                assert abs(F[k_] - d ** n * float(v)) < 1e-12
            tag = "Lemma-1 values reproduced; "
        else:
            tag = ""
        worst = min(
            np.linalg.eigvalsh(np.array([[sum(cv[0] * F[k_] for k_, cv in p.items()) for p in row]
                                         for row in polys], dtype=float)).min()
            for pt in (False, True) for _, _, polys in blocks[pt])
        assert worst > -1e-9, (name, worst)
        print(f"C2/C3 (n=4,d=3) {name}: {tag}orbit-invariance of Re-moments checked; min eigenvalue over "
              f"{len(blocks[False])}+{len(blocks[True])} blocks = {worst:.3e} (numerical)")


if __name__ == "__main__":
    F, fixed, free, report = main_84()
    lines = ["# family(True=transposed), (a,b,c,m), dim, rank, exact G (strings, entries = 4^8 L), "
             "basis (weight->coef of u_j)"]
    for rec in report:
        lines.append(repr(rec))
    (HERE / "verify_claudeopus55_r1_blocks.txt").write_text("\n".join(lines) + "\n")
    supplementary_full_span(F)
    control_local_operators(4)
    control_states()
    print("ALL CHECKS PASSED")
