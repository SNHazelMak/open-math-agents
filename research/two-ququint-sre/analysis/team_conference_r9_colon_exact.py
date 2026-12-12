"""Check the invariant degree-five colon over Q, without random projection."""

from collections import Counter
from itertools import product

from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

# Only the exact orbit geometry and N columns are reused, not the projected ranks.
from analysis.team_analytic_r9_colon44inv import B, GENS, P2, P3, S4, S5, ch_psi, np, sp


def generator_representatives():
    # Affine maps send (m,d,e) to (c*m,s*d+b*m/2,s*e+b*m/2).
    seen = set()
    for (m, d, e), poly in GENS:
        if (m, d, e) in seen:
            continue
        orbit = {((c*m) % 5, (s*d+3*b*m) % 5, (s*e+3*b*m) % 5)
                 for c, s, b in product(range(1, 5), range(1, 5), range(5))}
        assert not seen.intersection(orbit)
        seen.update(orbit)
        if poly:
            yield poly
    assert len(seen) == len(GENS)


def columns(sector, multiplier):
    result = set()
    total = 0
    for g in generator_representatives():
        a = np.array([[v for v in key if v < 25] for key in g])
        b = np.array([[v-25 for v in key if v >= 25] for key in g])
        c = np.array([int(v*26) for v in g.values()], dtype=np.int64)
        assert all(v*26 == int(v*26) for v in g.values())
        ca, cb = ch_psi(a[0]), ch_psi(b[0])
        for q, ix in multiplier.cls.items():
            need = (tuple(x+y-z for x, y, z in zip(q[0], ca[0], cb[0])),
                    *((x+y-z) % 5 for x, y, z in zip(q[1:], ca[1:], cb[1:])))
            iy = multiplier.cls.get(need)
            if iy is None:
                continue
            ma = np.repeat(ix, len(iy))
            mb = np.tile(iy, len(ix))
            n, t = len(ma), len(c)
            x = np.concatenate([np.repeat(multiplier.tup[ma], t, axis=0),
                                np.tile(a, (n, 1))], axis=1)
            y = np.concatenate([np.repeat(multiplier.tup[mb], t, axis=0),
                                np.tile(b, (n, 1))], axis=1)
            orbit = sector.orbit_of(x, y)
            m = sp.coo_matrix((np.tile(c, n), (np.repeat(np.arange(n), t), orbit)),
                              shape=(n, sector.norb)).tocsr()
            m.eliminate_zeros()
            for lo, hi in zip(m.indptr[:-1], m.indptr[1:]):
                if lo != hi:
                    result.add(tuple(zip(m.indices[lo:hi].tolist(), m.data[lo:hi].tolist())))
            total += n
    print(f"degree {sector.P.n}: generated {total} columns from orbit representatives; "
          f"{len(result)} distinct nonzero columns", flush=True)
    return [dict(column) for column in sorted(result)]


def rank(rows, dimension):
    matrix = DomainMatrix(dict(enumerate(rows)), (len(rows), dimension), ZZ)
    return len(matrix.rref_den()[2])


def main():
    a4 = columns(S4, P2)
    a5 = columns(S5, P3)
    n44 = [{int(i): int(column[i]) for i in np.flatnonzero(column)} for column in B.T]
    r4, r5, augmented = (rank(a4, S4.norb), rank(a5, S5.norb),
                         rank([*a5, *n44], S5.norb))
    colon = S4.norb - (augmented - r5)
    print(f"exact rational ranks: I44={r4}, I55={r5}, [I55|N*R44]={augmented}; "
          f"invariant colon={colon}, excess={colon-r4}", flush=True)
    assert (r4, r5, augmented, colon) == (15, 115, 167, 15)


if __name__ == "__main__":
    main()
