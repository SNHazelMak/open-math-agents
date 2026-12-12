"""Exact flat-face test for the characteristic-function SDP."""
from analysis.team_sdp_r6_c4 import PTS, E, keys, pairing, little_perms, np
from sympy import QQ, expand, ilcm, sqrt, Rational
from sympy.polys.matrices import DomainMatrix

ROOT = sqrt(5)
FIELD = QQ.algebraic_field(ROOT)


def cos4(i):
    return np.choose(i, [4, -1, -1, -1, -1]), np.choose(i, [0, 1, -1, -1, 1])


def orbit_columns(q, reps):
    ids = np.arange(len(reps))
    perms = list(little_perms(q, reps))
    while True:
        old = ids.copy()
        for perm in perms:
            np.minimum(ids, ids[perm], out=ids)
        if np.array_equal(ids, old):
            return np.unique(ids)


def exact_rows(reps0, reps1, i0, i1, m, flat):
    identity = np.eye(m, dtype=int)
    rows_a, rows_b, rhs = [], [], []

    def push(a, b, c):
        a, b = np.atleast_2d(a), np.atleast_2d(b)
        rows_a.extend(a)
        rows_b.extend(b)
        rhs.extend(np.full(len(a), c, dtype=int))

    push(identity[i0[0, 0]], np.zeros(m), 1)
    for q, reps, index in ((PTS[0], reps0, i0), (E, reps1, i1)):
        rel = (reps-3*q) % 5
        size = 2 - np.all(rel == 0, axis=1)
        a, b = cos4(3*pairing(reps, q) % 5)
        a, b = a*size, b*size
        a[0] -= 100
        selection = identity[index[orbit_columns(q, reps)]]
        push(a @ selection, b @ selection, 0)

        a, b = cos4(pairing(rel[:, None], rel[None, :]))
        a, b = a*size - 100*np.eye(len(reps), dtype=int), b*size
        for col in orbit_columns(q, reps):
            incidence = identity[index[:, col]]
            push(a @ incidence, b @ incidence, 0)
    if flat:
        for k in np.unique(i0):
            a, b = np.argwhere(i0 == k)[0]
            push(676*identity[k], np.zeros(m), 26**(int(a == 0) + int(b == 0)))
    return np.unique(np.column_stack((rows_a, rows_b, rhs)).astype(int), axis=0)


def rref(eq, m):
    a, b, rhs = eq[:, :m], eq[:, m:2*m], eq[:, 2*m]
    mat = [[FIELD([QQ(j), QQ(i)]) for i, j in zip(x, y)] + [FIELD.convert(z)]
           for x, y, z in zip(a.tolist(), b.tolist(), rhs.tolist())]
    rr, piv = DomainMatrix(mat, (len(mat), m+1), FIELD).rref()
    return rr.to_Matrix()[:len(piv), :], piv


def coefficients(x):
    terms = expand(x).as_coefficients_dict()
    return Rational(terms[1]), Rational(terms[ROOT])


def sign(a, b):
    if a*b >= 0:
        return (a+b > 0) - (a+b < 0)
    k = a*a - 5*b*b
    return int(1 if (k > 0) == (a > 0) else -1)


def verify_psd(y, reps, q, index):
    a, b = map(list, zip(*(coefficients(v) for v in y)))
    scale = ilcm(*(v.q for v in a+b))
    a, b = (np.array([int(v*scale) for v in x], dtype=object)[index] for x in (a, b))
    columns = orbit_columns(q, reps)
    for perm in little_perms(q, reps):
        assert np.array_equal(index, index[perm][:, perm])
    assert np.array_equal(index, index.T)
    # Use a deterministic sample to find a polynomial of -scale*M. Verify
    # annihilation exactly on full representative columns before trusting it.
    u = np.eye(len(a), dtype=object)[:, columns]
    v = np.zeros_like(u)
    powers = [(u, v)]
    diagonal = columns * len(columns) + np.arange(len(columns))
    sample = np.unique(np.r_[diagonal, np.random.default_rng(77).choice(u.size, size=80, replace=False)])
    opts = []

    def field_samples(s, t, multiplier):
        return [FIELD([QQ(multiplier*int(j)), QQ(multiplier*int(i))])
                for i, j in zip(s.flat[sample], t.flat[sample])]

    for _ in range(24):
        opts.append(field_samples(u, v, 1))
        u, v = -(a @ u + 5*(b @ v)), -(a @ v + b @ u)
        mat = list(map(list, zip(*opts, field_samples(u, v, -1))))
        rr, piv = DomainMatrix(mat, (len(sample), len(opts)+1), FIELD).rref()
        if piv == tuple(range(len(opts))):
            coef = list(rr.to_Matrix()[:len(opts), -1])
            ab = [coefficients(t) for t in coef]
            denom = ilcm(*(t.q for pair in ab for t in pair))
            lhs = denom*u
            rhs = denom*v
            for (c, d), (s, t) in zip(ab, powers):
                c, d = int(c*denom), int(d*denom)
                lhs = lhs + c*s + 5*d*t
                rhs = rhs + c*t + d*s
            if not np.any(lhs) and not np.any(rhs):
                signs = [sign(int(c*denom), int(d*denom)) for c,d in ab] + [1]
                print(f"charge={q.tolist()} columns={len(columns)} scale={scale} "
                      f"annihilator degree={len(coef)} ascending coefficient signs={signs}")
                assert min(signs) >= 0
                return
        powers.append((u, v))
    raise RuntimeError("No annihilator found")


def flat_moments():
    reps0, key0 = keys(PTS[0])
    reps1, key1 = keys(E)
    labels, ids = np.unique(np.stack((key0, key1)), return_inverse=True)
    i0, i1 = ids.reshape(2, *key0.shape)
    m = len(labels)
    eq = exact_rows(reps0, reps1, i0, i1, m, True)
    rr, piv = rref(eq, m)
    free = sorted(set(range(m)) - set(piv))
    print(f"exact affine rank={len(piv)}, flat affine consistent={m not in piv}, free variables={free}")
    if m not in piv:
        print(f"pivots: {piv}")
        print(f"rhs: {list(rr[:, m])}")
        print(f"free coefficients: {rr[:, free].tolist()}")
    assert m not in piv and free == [27, 28]
    y = [None] * m
    y[27], y[28] = Rational(1366, 10**7), Rational(502, 10**7)
    for i, p in enumerate(piv):
        y[p] = expand(rr[i, m] - sum(rr[i, j]*y[j] for j in free))
    a, b = (np.array(z, dtype=object) for z in zip(*(coefficients(v) for v in y)))
    ea, eb, er = eq[:, :m], eq[:, m:2*m], eq[:, 2*m]
    assert not np.any(ea @ a + 5*(eb @ b) - er)
    assert not np.any(ea @ b + eb @ a)
    assert (1 + 624*y[i0[1, 1]]) / 25 == Rational(1, 13)
    return labels, y, reps0, reps1, i0, i1


def run():
    labels, y, reps0, reps1, i0, i1 = flat_moments()
    print(f"exact candidate: {y}", flush=True)
    verify_psd(y, reps0, PTS[0], i0)
    verify_psd(y, reps1, E, i1)
    print("exact PSD feasible at 1/13")
    return labels, y


if __name__ == "__main__":
    run()
