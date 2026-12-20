"""Construct an exact, real-linear Cayley gauge for the whole twisted flat slice.

Internally site zero is the least significant digit. A high-bit Hadamard at
every site replaces D by X on the high bit; coordinates for H are in THIS gauge.
An output Pauli from pauli_rows.py is in the ORIGINAL gauge. Hadamard swaps
its high-bit x,z masks (and changes an irrelevant sign for a zero equation).
"""
from itertools import product

import numpy as np
import sympy as sp


def frame(k, bits):
    b = 1 << bits
    n = b**k
    edge = b // 2
    def r(w):
        return (((w << bits) % n) | (w >> (bits*(k-1)))) ^ edge
    orbs = []
    seen = set()
    for w in range(n):
        if w in seen:
            continue
        orb = [w]
        v = r(w)
        while v != w:
            orb.append(v)
            v = r(v)
        assert len(orb) == 2*k
        orbs.append(orb)
        seen.update(orb)
    orbs = np.array(orbs, dtype=int)
    m, q = orbs.shape
    dest, phase = np.empty(n, int), np.empty(n, int)
    for a, t in product(range(m), range(q)):
        dest[orbs[a, t]] = orbs[a, (t+1) % q]
        phase[orbs[a, t]] = t % 4
    if (k, bits) == (4, 2):
        # A reversible map on each opposite pair, commuting with the pair's
        # twisted rotation. The output on (0,2) only depends on input (0,2).
        def s(u):
            return (((u << 2) & 15) | (u >> 2)) ^ 2
        f = list(range(16))
        a, b = 0, 1
        for _ in range(4):
            f[a], f[b] = b, a
            a, b = s(a), s(b)
        assert all(f[s(u)] == s(f[u]) for u in range(16))
        def part(w):
            return (w & 3) | ((w >> 2) & 12)
        def scatter(u):
            return (u & 3) | ((u & 12) << 2)
        e = {}
        for u in range(16):
            if u not in e:
                for t in range(4):
                    e[u] = t
                    u = s(u)
        assert all((e[s(u)]-e[u]) % 4 == 1 for u in range(16))
        for w in range(n):
            u, v = part(w), part(w >> 2)
            dest[w] = scatter(f[u]) | (scatter(f[v]) << 2)
            phase[w] = (e[u] + e[v]) % 4
    assert sorted(dest) == list(range(n))
    for w in range(n):
        assert dest[r(w)] == r(dest[w]) and (phase[r(w)] - phase[w]) % 4 == 1
    return orbs, dest, phase


def onsite(k, bits):
    b = 1 << bits
    n = b**k
    eye = np.eye(n, dtype=np.int16)
    yield eye, np.zeros_like(eye)
    # In the X gauge local Hermitian generators commute with X_high.
    for x, z in product(range(b), range(b // 2)):
        if not (x or z):
            continue
        re = np.zeros_like(eye)
        im = np.zeros_like(eye)
        for w, j in product(range(n), range(k)):
            u = w ^ (x << (bits*j))
            e = ((x & z).bit_count() + 2*(w & (z << (bits*j))).bit_count()) % 4
            (re if e % 2 == 0 else im)[u, w] += 1 if e < 2 else -1
        assert np.array_equal(re.T, re) and np.array_equal(im.T, -im)
        yield re, im


def rotate_phase(re, im, p):
    return (np.choose(p % 4, (re, -im, -re, im)),
            np.choose(p % 4, (im, re, -im, -re)))


def gauge(k, bits):
    orbs, dest, phase = frame(k, bits)
    m, q = orbs.shape
    coords = []
    for a, b, d in product(range(m), range(m), range(q)):
        v, vt = (a, b, d), (b, a, -d % q)
        if v <= vt:
            coords.append((a, b, d, 0, 1 if v == vt else 2))
            if v < vt:
                coords.append((a, b, d, 1, 2))
    assert len(coords) == m*m*q
    u, v, ds, imag, factor = np.array(coords).T
    rows = []
    def add(re, im):
        assert np.array_equal(re.T, re) and np.array_equal(im.T, -im)
        # Simultaneous cyclic shift leaves these matrices invariant.
        cur = np.arange(orbs.size)
        cur[orbs.ravel()] = np.roll(orbs, -1, axis=1).ravel()
        assert np.array_equal(re[np.ix_(cur, cur)], re) and np.array_equal(im[np.ix_(cur, cur)], im)
        i, j = orbs[u, 0], orbs[v, ds]
        rows.append(factor * np.where(imag, im[i, j], re[i, j]))
    for idx, (re, im) in enumerate(onsite(k, bits)):
        add(re, im)
        if idx:
            ij = np.ix_(dest, dest)
            add(*rotate_phase(re[ij], im[ij], phase[None, :] - phase[:, None]))
    mat = np.array(rows)
    # Only reduce independent candidate columns, checking the final full row
    # rank with an exact square determinant. Zero columns need no scan.
    sel = []
    for col in np.flatnonzero(mat.any(axis=0)):
        M = sp.Matrix(mat[:, sel+[int(col)]].tolist())
        if M.rank() > len(sel):
            sel.append(int(col))
            if len(sel) == len(rows):
                break
    piv = sp.Matrix(mat[:, sel].tolist())
    assert piv.rows == piv.cols and piv.det() != 0
    print("sites per half, bits per site:", k, bits, "; orbit grid:", m, "x", q)
    print("Hermitian coordinates, gauge rank, remaining:", len(coords), len(rows), len(coords)-len(rows))
    print("pivot columns:", sel, "; determinant:", piv.det(), "; nonzero gauge entries:", np.count_nonzero(mat))
    return orbs, dest, phase, coords, mat, sel


def hadamard_pauli(w):
    x, z = w & 65535, w >> 16
    swap = (x ^ z) & 0xAAAA
    return x ^ swap, z ^ swap


def row_value(matrix, packed):
    """Unnormalized exact physical Pauli quadratic form on a supplied matrix.

    `matrix` is a SymPy matrix in the Hadamard gauge, A rows B columns; e.g.
    the numerator U0 (I+iH) adj(I-iH) in the draft.
    Use for individual rows/points, not symbolic expansion over 8177 vars.
    """
    x, z = hadamard_pauli(packed)
    xa, xb, za, zb = x & 255, x >> 8, z & 255, z >> 8
    factor = (-1)**((x & z & 0xAAAA).bit_count() % 2)*sp.I**((x & z).bit_count() % 4)
    return factor * sum((-1)**(((u & za).bit_count()+(v & zb).bit_count()) % 2)
                        * matrix[u ^ xa, v ^ xb].conjugate()*a
                        for (u, v), a in matrix.todok().items())


def lift_linear(coords, gmat, sel, values):
    """Recover *all* Hermitian coordinates from values on the nonpivot columns."""
    keep = [i for i in range(len(coords)) if i not in sel]
    assert len(values) == len(keep)
    rhs = sp.zeros(len(sel), 1)
    ans = [sp.S.Zero]*len(coords)
    for i, t in zip(keep, values):
        ans[i] = t
        if t != 0:
            for h in np.flatnonzero(gmat[:, i]):
                rhs[h] -= int(gmat[h, i])*t
    pivvals = sp.Matrix(gmat[:, sel].tolist()).inv()*rhs
    for i, t in zip(sel, pivvals):
        ans[i] = t
    return ans


def hermitian(orbs, coords, values):
    q = orbs.shape[1]
    H = sp.MutableSparseMatrix(orbs.size, orbs.size, {})
    for (a, b, d, im, mult), v in zip(coords, values):
        if v == 0:
            continue
        t = sp.I*v if im else v
        for s in range(q):
            i, j = map(int, (orbs[a, s], orbs[b, (s+d) % q]))
            H[i, j] += t
            if mult == 2:
                H[j, i] += t.conjugate()
    return H


def reference(dest, phase):
    return sp.MutableSparseMatrix(len(dest), len(dest),
                                  {(int(v), j): sp.I**int(phase[j]) for j, v in enumerate(dest)})


def four_qubit_control():
    orbs, dest, phase, coords, mat, sel = gauge(2, 1)
    h, s = sp.symbols("h s", real=True)
    vals = lift_linear(coords, mat, sel, [h])
    H = hermitian(orbs, coords, vals)
    I = sp.eye(4)
    assert H**2 == h*h*I
    den = 1+h*h
    # V = (I+iH)(I-iH)^(-1); clear its strictly positive denominator.
    U = reference(dest, phase)*((1-h*h)*I+2*sp.I*H)
    assert (U*U.H-den**2*I).applyfunc(sp.expand).is_zero_matrix
    vec = {u | (v << 2): U[u, v] for u, v in product(range(4), repeat=2)}
    F = lambda p, a, b: (a & 1) | ((a >> 1) << p) | ((b & 1) << 1) | ((b >> 1) << (5-p))
    eq = []
    for p in (2, 3):
        # Cross physical cut: rows (0,p), columns (1,5-p).
        M = sp.Matrix(4, 4, lambda a, b: vec[F(p, a, b)])
        G = (M*M.H - den**2*I).applyfunc(sp.expand)
        pol = set()
        for z in G:
            for t in z.as_real_imag():
                if t != 0:
                    pol.add(sp.Poly(t, h, domain=sp.QQ).monic().as_expr())
        # Independently build every supported nonidentity Pauli correlation.
        ppol = set()
        for x0, z0, xp, zp in product(range(2), repeat=4):
            if not (x0 or z0 or xp or zp):
                continue
            x, z = x0 | xp << p, z0 | zp << p
            t = sp.expand(sp.I**(x & z).bit_count()
                          * sum((-1)**((j & z).bit_count() % 2)*vec[j ^ x].conjugate()*vec[j]
                                for j in range(16)))
            if t != 0:
                ppol.add(sp.Poly(t, h, domain=sp.QQ).monic().as_expr())
        assert sp.groebner(list(pol), h, domain=sp.QQ) == sp.groebner(list(ppol), h, domain=sp.QQ)
        print("control mixed cut 0"+str(p)+":", sorted(map(str, pol)))
        eq.extend(pol)
    gb = sp.groebner(eq + [s*den-1], s, h, domain=sp.QQ)
    print("control saturated exact rational Groebner basis:", gb.polys)
    assert list(gb) == [1]


def check_basis(matrix, tests):
    """Literal physical high-bit Hadamards and Pauli actions, all in integers."""
    w = np.arange(65536)
    count = np.array([j.bit_count() for j in range(65536)], dtype=np.int16)
    re, im = np.zeros(65536, np.int64), np.zeros(65536, np.int64)
    for (a, b), z in matrix.todok().items():
        re[a | b << 8], im[a | b << 8] = map(int, z.as_real_imag())
    # Omit 1/sqrt(2) on each of eight sites; forms then scale by 256.
    for bit in range(1, 16, 2):
        i = w[(w & (1 << bit)) == 0]
        j = i ^ (1 << bit)
        for arr in (re, im):
            arr[i], arr[j] = arr[i]+arr[j], arr[i]-arr[j]
    result = []
    for t in tests:
        x, z = t & 65535, t >> 16
        sgn = 1 - 2*(count[w & z] % 2)
        RR = int(sgn @ (re[w ^ x]*re + im[w ^ x]*im))
        II = int(sgn @ (re[w ^ x]*im - im[w ^ x]*re))
        val = sp.I**((x & z).bit_count() % 4)*(RR+sp.I*II)/256
        assert sp.expand(val-row_value(matrix, t)) == 0
        result.append(val)
    return result


def target():
    orbs, dest, phase, coords, mat, sel = gauge(4, 2)
    # Verify a nonzero Gaussian-rational instance of the compact chart,
    # the reconstructed gauge constraints, and the actual physical sector.
    keep = [i for i in range(len(coords)) if i not in sel]
    vals = [sp.S.Zero]*len(keep)
    # A nonpivot phase shared by a full orbit; unitary still not generally
    # flat on any of the mixed cuts.
    choice = next(i for i, j in enumerate(keep) if coords[j][2:] == (0, 0, 1))
    vals[choice] = sp.Rational(1, 3)
    full = lift_linear(coords, mat, sel, vals)
    occupied = [i for i, t in enumerate(full) if t]
    assert all(sum(int(row[i])*full[i] for i in occupied) == 0 for row in mat)
    H = hermitian(orbs, coords, full)
    assert H == H.H
    if H.is_diagonal():
        V = sp.diag(*[(1+sp.I*h)/(1-sp.I*h) for h in H.diagonal()])
    else:
        V = (sp.eye(256)+sp.I*H)*(sp.eye(256)-sp.I*H).inv()
    U = (reference(dest, phase)*V).applyfunc(sp.cancel)
    D = U.todok()
    assert len(D) == 256 and len({j for i, j in D}) == len({i for i, j in D}) == 256
    assert all(sp.cancel(a*a.conjugate()) == 1 for a in D.values())
    r = dict(zip(orbs.ravel(), np.roll(orbs, -1, axis=1).ravel()))
    assert all(sp.cancel(D[r[i], r[j]]-sp.I*a) == 0 for (i, j), a in D.items())
    print("exact target chart point: rational Gaussian monomial; unitary, RUR^(-1)=-i U, gauge checked")
    root = reference(dest, phase)
    assert check_basis(root, (0x01010000, 0x02010000, 0x02010200)) == [128, 0, 0]
    # Hadamard sends Y_high -> -Y_high; use a probe with nonzero expectation
    # so that a sign error cannot pass just because the physical form is zero.
    probe = sp.MutableSparseMatrix(256, 256, {(0, 0): 1, (2, 0): sp.I})
    assert check_basis(probe, (0x00020002,)) == [-2]
    print("original-basis Gaussian/Walsh check of row evaluator: 128, 0, 0; high-Y probe -2")
    # Physical cut 0127 contains alternate sites of A and B. The 256 reference
    # monomials project to 16 labels, each with a group of 16 input words.
    leg = lambda w: (w & 3) | ((w >> 2) & 12)
    buckets = {}
    for j in range(256):
        key = leg(int(dest[j])), leg(j)
        buckets.setdefault(key, []).append(j)
    assert len(buckets) == 16 and {len(s) for s in buckets.values()} == {16}
    print("0127 projection of reference graph: 16 labels of multiplicity 16")
    # Check rank one of the *whole* 0127 flattening in Gaussian integers,
    # not just the size of its support. Rank one iff every column is a
    # scalar multiple of the first nonzero column.
    tile = {}
    for j in range(256):
        i = int(dest[j])
        a = leg(i) | (leg(j) << 4)
        b = leg(i >> 2) | (leg(j >> 2) << 4)
        tile[a, b] = int(phase[j])
    a0, b0 = min(tile)
    rows = {a for a, b in tile}
    cols = {b for a, b in tile}
    assert len(rows) == len(cols) == 16 and len(tile) == 256
    assert all((tile[a, b]+tile[a0, b0]-tile[a, b0]-tile[a0, b]) % 4 == 0
               for a, b in product(rows, cols))
    print("Gaussian phases factor across 0127: exact Schmidt rank one")
    # Exact constants in the Jensen/projection bound of draft_1, section 4.
    r = sp.Rational(1, 2)
    mass = ((1-r)/(1+r))**2
    assert 256*mass-1 == sp.Rational(247, 9)
    print("norm^2 <= 128 certifies e_0127 >= 247/(9 sqrt(255)); AME requires norm^2 >= 3840/17")


if __name__ == "__main__":
    four_qubit_control()
    target()
