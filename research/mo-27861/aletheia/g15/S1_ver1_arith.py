"""Independent arithmetic and cocycle checks for S1 sections 4 and 5.

Does not import the generator's GAP screen. Enumerates the same inequalities
from the written proof and the central-extension cocycle of section 5.
"""

def gauss(n, k):
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(k):
        num *= (1 << (n - i)) - 1
        den *= (1 << (i + 1)) - 1
    return num // den


def section4():
    """Return survivors of q <= 10 under the written inequalities of section 4.

    A tuple is a survivor only if it satisfies (8) and is not forced into the
    contradictions written in the text. The function also records whether the
    omitted 'r=2 and n>=6 implies q>=11' step has exceptions.
    """
    omitted_exceptions = []
    rank_exceptions = []
    exposed_exceptions = []
    short_exceptions = []
    arithmetic_survivors = []
    checked = 0
    for q in range(1, 11):
        for r in range(2, 16):
            for d in range(3, 16):
                for t in range(2, d + 1):
                    for v in range(2, q + 1):
                        for n in range(r + 1, q + 1):
                            lower = v + n + r * (d - 1) - (d - t)
                            if lower > q:
                                continue
                            checked += 1
                            # (8) as written after the rewrite:
                            # q >= v + n + (r-1)*(d-1) + t - 1
                            rewritten = v + n + (r - 1) * (d - 1) + (t - 1)
                            if rewritten > q:
                                rank_exceptions.append((q, r, d, t, v, n, rewritten))
                                continue
                            if r >= 3 or (r == 2 and n >= 6):
                                omitted_exceptions.append((q, r, d, t, v, n, rewritten))
                                continue
                            # remaining written case: r=2, n<=5, then t<d forces n>=6
                            if t < d:
                                # a=1 uses +4 from the factor-8 shear; a>=2 uses log|M|>=4
                                if not (n >= 6):
                                    exposed_exceptions.append((q, n, t, d))
                                continue
                            if not (t == 3 and 3 <= n <= 4 and v <= 3 and q in (9, 10)):
                                short_exceptions.append((q, r, d, t, v, n))
                                continue
                            # W-factor exhaustion, independent of the screen's Cartesian filter
                            for w1 in range(1, n + 2):
                                for w2 in range(1, w1 + 1):
                                    for w3 in range(1, w2 + 1):
                                        bound9 = v + n + sum(
                                            1 + min(wj, n - 1) for wj in (w2, w3)
                                        )
                                        if bound9 > q:
                                            continue
                                        logW = w1 + w2 + w3
                                        if v == 2:
                                            # |I'|=2, w1<=n, log|W|=m-1 >= q+1-n
                                            if w1 <= n and logW >= q + 1 - n:
                                                arithmetic_survivors.append(
                                                    ("v2", q, n, v, (w1, w2, w3), logW)
                                                )
                                        else:
                                            # C_2^3: |I'|<=8, w1<=3; exp-4: |I'|<=4, w1<=4
                                            if w1 <= 3 and logW >= 9 - 3:
                                                arithmetic_survivors.append(
                                                    ("c23", q, n, (w1, w2, w3), logW)
                                                )
                                            if w1 <= 4 and logW >= 9 - 2:
                                                arithmetic_survivors.append(
                                                    ("exp4", q, n, (w1, w2, w3), logW)
                                                )
    return {
        "checked_after_8": checked,
        "omitted_exceptions": omitted_exceptions,
        "rank_exceptions": rank_exceptions,
        "exposed_exceptions": exposed_exceptions,
        "short_exceptions": short_exceptions,
        "arithmetic_survivors": arithmetic_survivors,
    }


def mul_mat(A, B):
    n = len(A)
    return [
        [sum(A[i][k] & B[k][j] for k in range(n)) & 1 for j in range(n)]
        for i in range(n)
    ]


def mat_pow(A, e):
    n = len(A)
    out = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    while e:
        if e & 1:
            out = mul_mat(out, A)
        A = mul_mat(A, A)
        e >>= 1
    return out


def rank_rows(rows):
    a = [row[:] for row in rows]
    if not a:
        return 0
    m = len(a)
    n = len(a[0])
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if a[i][col]:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        for i in range(m):
            if i != r and a[i][col]:
                a[i] = [x ^ y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def subspaces(dim, rank):
    """Yield the unique reduced basis of every rank-dimensional subspace of F2^dim."""
    if rank == 0:
        yield []
        return
    pivots = []

    def choose(start):
        if len(pivots) == rank:
            # Reduced bases: free entries only strictly right of the row pivot.
            widths = []
            for p in pivots:
                widths.append([j for j in range(p + 1, dim) if j not in pivots])
            nbits = sum(len(w) for w in widths)
            for mask in range(1 << nbits):
                basis = []
                bit = 0
                for row, p in enumerate(pivots):
                    vec = [0] * dim
                    vec[p] = 1
                    for f in widths[row]:
                        if (mask >> bit) & 1:
                            vec[f] = 1
                        bit += 1
                    basis.append(vec)
                yield basis
            return
        for p in range(start, dim - (rank - len(pivots)) + 1):
            pivots.append(p)
            yield from choose(p + 1)
            pivots.pop()

    yield from choose(0)


def inv5(M):
    A = [row[:] + [1 if i == j else 0 for j in range(5)] for i, row in enumerate(M)]
    for col in range(5):
        piv = next(i for i in range(col, 5) if A[i][col])
        A[col], A[piv] = A[piv], A[col]
        for i in range(5):
            if i != col and A[i][col]:
                A[i] = [x ^ y for x, y in zip(A[i], A[col])]
    return [row[5:] for row in A]


def dot(u, v):
    return [sum(u[k] & v[k][j] for k in range(len(v))) & 1 for j in range(len(v[0]))] if False else None


def apply(vec, mat):
    # row vector times matrix over F2
    n = len(mat)
    return [sum(vec[i] & mat[i][j] for i in range(n)) & 1 for j in range(n)]


def section5():
    counts = [0] * 6
    failures = []
    B = [[1 if i == j else 0 for j in range(7)] for i in range(7)]
    for r in range(6):
        for basis in subspaces(5, r):
            counts[r] += 1
            # L[j] = sum_k basis[k][j] * e_k, as in the written normal form
            L = []
            for j in range(5):
                v = [0] * 7
                for k in range(r):
                    if basis[k][j]:
                        v[k] ^= 1
                L.append(v)
            if r < 5:
                images = [row[:] for row in B]
                images[4] = B[5][:]
                images[5] = [B[4][j] ^ B[5][j] for j in range(7)]
                act = lambda u: u
                corr = lambda u: [0] * 7
                order = 3
            else:
                coef = [[L[j][k] for j in range(5)] for k in range(5)]
                # L[j] lives in coordinates 0..4; matrix with columns L[j]
                M = [[L[j][i] for j in range(5)] for i in range(5)]
                Minv = inv5(M)
                swapped = [L[1], L[0], L[2], L[4], L[3]]
                S = [[swapped[j][i] for j in range(5)] for i in range(5)]
                top = mul_mat(Minv, S)
                images = [row[:] for row in B]
                for i in range(5):
                    images[i] = top[i][:] + [0, 0]
                act = lambda u, _swap=(1, 0, 2): [u[_swap[0]], u[_swap[1]], u[_swap[2]]]
                corr = lambda u: [0, 0, 0, 0, 0, 0, u[0] & u[1]]
                order = 2
            if images == B or rank_rows(images) != 7 or images[6] != B[6]:
                failures.append(("action", r))
                continue
            if mat_pow(images, order) != B:
                failures.append(("order", r))
            for eps in (0, 1):
                def coc(u, v, eps=eps, L=L):
                    out = [0] * 7
                    def add(bit, vec):
                        if bit:
                            for i in range(7):
                                out[i] ^= vec[i]
                    z = B[6]
                    add(u[0] & v[0], [L[0][i] ^ (eps & z[i]) for i in range(7)])
                    add(u[1] & v[1], [L[1][i] ^ (eps & z[i]) for i in range(7)])
                    add(u[2] & v[2], L[2])
                    add(u[2] & v[0], L[3])
                    add(u[2] & v[1], L[4])
                    add(u[1] & v[0], z)
                    return out

                for a0 in range(8):
                    for b0 in range(8):
                        a = [(a0 >> i) & 1 for i in range(3)]
                        b = [(b0 >> i) & 1 for i in range(3)]
                        left = apply(coc(a, b), images)
                        cab = corr([a[i] ^ b[i] for i in range(3)])
                        for i in range(7):
                            left[i] ^= cab[i]
                        right = corr(a)
                        cb = corr(b)
                        cc = coc(act(a), act(b))
                        for i in range(7):
                            right[i] ^= cb[i] ^ cc[i]
                        if left != right:
                            failures.append((r, eps, a, b))
                            return counts, failures
    return counts, failures


def main():
    g = [gauss(5, k) for k in range(6)]
    print("gauss", g, "total", sum(g))
    s4 = section4()
    print("checked_after_8", s4["checked_after_8"])
    for key in (
        "omitted_exceptions",
        "rank_exceptions",
        "exposed_exceptions",
        "short_exceptions",
        "arithmetic_survivors",
    ):
        print(key, len(s4[key]))
        if s4[key][:3]:
            print(" sample", s4[key][:3])
    counts, failures = section5()
    print("cocycle_counts", counts, "failures", len(failures))
    if failures[:3]:
        print(" fail sample", failures[:3])
    # numerical table identities
    assert 6 * 8192 == 49152
    assert 72 * 256 == 18432
    assert 6 * (3 ** 8) == 39366
    assert (3 ** 8) * 8 == 52488
    assert 5 ** 8 > 18432
    assert 2 ** 11 * 4 == 8192
    print("table_ok")


if __name__ == "__main__":
    main()
