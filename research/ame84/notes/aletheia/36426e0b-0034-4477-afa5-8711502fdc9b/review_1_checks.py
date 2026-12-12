"""Referee checks: direct physical Gram matrices, independent of Pauli counts."""

import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import sys

import numpy as np
import sympy as sp


GENS = tuple((int(a, 16), int(b, 16), int(k)) for row in (
    "0000 319b 2;0000 9b31 2;1001 097e 2;0044 4730 2;000a 1c31 2;"
    "c003 00d9 3;a802 19f7 2;8403 0105 3;a202 1824 2;a104 5625 1;"
    "2080 4830 0;8020 0087 2;a014 08a6 3"
).split(";") for a, b, k in [row.split()])
SITES = tuple(range(8))
PI = (4, 3, 6, 7, 2, 1, 0, 5)
REFLECTION = (0, 3, 2, 1, 6, 7, 4, 5)
SHAPE = (4,) * 8
WORDS = np.arange(4**8)
CUTS = tuple(c for c in combinations(SITES, 4) if 0 in c)
REPS = (0x01, 0x05, 0x10, 0x14, 0x22, 0x26, 0x33, 0x37)
P0 = np.array([1, 1, 1j, 1j, -1j, 1, -1, 1j])
P1 = np.array([0, 1+1j, 0, 1+1j, -1-1j, 0, -1-1j, 0])
PHASES = (1, 1j, -1, -1j)
PARITY = np.array([(-1)**x.bit_count() for x in range(4**8)])


def chart(y):
    a, b, c, d = y
    return np.array([a, b, 1j*a, c, -c, d, -b, 1j*d])


def code_basis():
    basis = np.zeros((8, len(WORDS)), complex)
    for r, v in zip(REPS, basis):
        pending = [r]
        v[r] = 1
        for x in pending:
            for a, b, k in GENS:
                y = x ^ a
                w = v[x] * PARITY[x & b] * PHASES[-k % 4]
                if v[y] == 0:
                    v[y] = w
                    pending.append(y)
                assert v[y] == w
        assert len(pending) == 2048
    hits = np.count_nonzero(basis, axis=0)
    diag_admissible = (PARITY[WORDS & 0x319b] == -1) & (PARITY[WORDS & 0x9b31] == -1)
    assert np.array_equal(hits, diag_admissible)
    return basis


def twist_data():
    dest = sum(((WORDS >> (14 - 2*j)) & 3) << (14 - 2*p) for j, p in enumerate(PI))
    signs = 1 - 2 * (((dest >> 15) ^ (dest >> 13)) & 1)
    return dest, signs


def twist(v):
    dest, signs = twist_data()
    out = np.empty_like(v)
    out[..., dest] = v * signs
    return out


def archive_and_code():
    here = Path(__file__).resolve().parent
    team = here.parents[2] / "teams" / "55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0" / "symmetry"
    state_file = team / "verified_s1.npy"
    assert sha256(state_file.read_bytes()).hexdigest() == (
        "6880649225bf4b18169d462abe08c1e53883e286d2ea35cd931cfa74a1da698e"
    )
    archive = np.load(state_file).ravel()
    dest, signs = twist_data()
    used, permitted, census = set(), set(), Counter()
    for r in range(len(WORDS)):
        if r in used:
            continue
        x, sign, orbit = r, 1, []
        while x not in used:
            orbit.append(x)
            used.add(x)
            sign *= int(signs[x])
            x = int(dest[x])
        assert x == r
        n = len(orbit)
        census[n, sign] += 1
        if sign == (-1j)**n:
            permitted.update(orbit)
    assert census == {(1, 1): 8, (1, -1): 8, (2, 1): 56, (2, -1): 64,
                      (4, 1): 8128, (4, -1): 8192}
    assert set(np.flatnonzero(archive)) == permitted and len(permitted) == 32640
    assert len(np.unique(np.abs(archive).round(9))) == 8159
    residual = np.linalg.norm(twist(archive) + 1j*archive)
    assert residual < 2e-15
    print("Independent signed orbit census:", sorted(census.items()), "archive residual", residual)
    basis = code_basis()
    action = twist(basis)[:, REPS].T
    assert np.array_equal(twist(basis), action.T @ basis)
    assert np.array_equal(action @ action, -np.eye(8)) and action.trace() == 0
    J = np.column_stack([chart(y) for y in np.eye(4)])
    assert np.array_equal(J.conj().T @ J, 2*np.eye(4))
    assert np.array_equal(action @ J, -1j*J)
    assert np.array_equal(twist(P0 @ basis), -1j*(P0 @ basis))
    assert np.array_equal(twist(P1 @ basis), -1j*(P1 @ basis))
    print("Exact physical code support and dimension-four twisted intersection verified.")
    return basis


def flat(state, cut):
    return state.reshape(SHAPE).transpose(cut + tuple(j for j in SITES if j not in cut)).reshape(4**len(cut), -1)


def dot_integer(a, b):
    ar, ai = a.real.astype(np.int64), a.imag.astype(np.int64)
    br, bi = b.real.astype(np.int64), b.imag.astype(np.int64)
    assert (np.max(np.abs(ar)) <= 2**19 and np.max(np.abs(ai)) <= 2**19
            and np.max(np.abs(br)) <= 2**19 and np.max(np.abs(bi)) <= 2**19)
    assert np.array_equal(a, ar+1j*ai) and np.array_equal(b, br+1j*bi)
    return int(np.sum(ar*br + ai*bi))


def direct_line(basis):
    x, y = sp.symbols("x y")
    h = x*x+x+y*y
    tag = {}
    w0, w1 = P0 @ basis, P1 @ basis
    normalized_scale = 8*2048
    assert np.count_nonzero(w0) == 16384
    for c in (c for n in range(1, 5) for c in combinations(SITES, n)):
        a, b = flat(w0, c), flat(w1, c)
        d = len(a)
        eye = np.eye(d)
        cross = b @ a.conj().T
        r0 = d*(a @ a.conj().T) - normalized_scale*eye
        rx = d*(cross + cross.conj().T) - normalized_scale*eye
        ry = 1j*d*(cross - cross.conj().T)
        rq = d*(b @ b.conj().T) - normalized_scale*eye
        parts = [(1, r0), (x, rx), (y, ry), (x*x+y*y, rq)]
        num = sp.expand(sum(a*b*dot_integer(p, q) for (a, p), (b, q) in product(parts, repeat=2)))
        scale = d*normalized_scale**2
        if num == 0:
            tag[c] = "0"
        elif num == sp.expand(scale*(h*h+2*y*y)):
            assert not np.any(r0) and np.array_equal(rx, rq)
            assert np.array_equal(rx @ rx, normalized_scale**2*eye)
            tag[c] = "A"
        else:
            assert num == sp.expand(scale*sp.Rational(3, 4)*(1+4*y*y))
            assert not np.any(rx) and not np.any(rq)
            assert np.array_equal(r0 @ r0, normalized_scale*r0 + 3*normalized_scale**2//4*eye)
            tag[c] = "B"
    counts = {n: Counter(t for c, t in tag.items() if len(c) == n) for n in range(1, 5)}
    assert counts == {1: {"0": 8}, 2: {"0": 28}, 3: {"0": 48, "A": 4, "B": 4}, 4: {"A": 38, "B": 32}}
    assert Counter(tag[c] for c in CUTS) == {"A": 19, "B": 16}
    triples = {c for c, t in tag.items() if len(c) == 3 and t != "0"}
    points = [(0, 1), (1, 0), (0, 2), (2, 1), (1, 1), (1, 2), (2, 2), (2, 0)]
    assert triples == {c for c in combinations(SITES, 3)
                       if all(sum(points[j][k] for j in c) % 3 == 0 for k in (0, 1))}
    group = [p for p in permutations(SITES) if all(tuple(sorted(p[j] for j in c)) in triples for c in triples)]
    coloured = [p for p in group if all(t == tag[tuple(sorted(p[j] for j in c))] for c, t in tag.items())]
    assert len(group) == 48 and len(coloured) == 8
    assert PI in coloured and REFLECTION in coloured
    assert tuple(REFLECTION[PI[REFLECTION[j]]] for j in SITES) == tuple(np.argsort(PI))
    assert sp.Poly(4*x*x*(1+x)**2-3).is_irreducible
    plain = []
    for p in coloured:
        a, b = (w.reshape(SHAPE).transpose(np.argsort(p)).ravel() for w in (w0, w1))
        if np.array_equal(a, a[1]*w0) and np.array_equal(b, a[1]*w1+b[1]*w0) and not np.any(b[1]*w1):
            plain.append(p)
    assert plain == [SITES]
    print("Exact direct Gram identities, counts and residual spectra:", counts, "groups", len(group), len(coloured))
    return tag


def error_squared(w, c):
    m = flat(w, c)
    p = m @ m.conj().T
    norm = int(p.trace().real)
    residual = len(m)*p - norm*np.eye(len(m))
    return Fraction(dot_integer(residual, residual), len(m)*norm**2)


def restrictions(basis, tag):
    ys = [(0, -1+1j, -1-1j, 0), (2, -2+1j, 1-2j, -2), (2, -1, -1, -2j)]
    states = [chart(y) @ basis for y in ys]
    assert all(np.array_equal(twist(w), -1j*w) for w in states)
    rows = [tuple(error_squared(w, c) for w in states) for c in CUTS]
    assert Counter(rows) == {(0, Fraction(16, 81), Fraction(9, 25)): 16,
                             (0, Fraction(8, 27), 0): 16,
                             (1, Fraction(1, 81), Fraction(9, 25)): 3}
    assert {sum(v*m for v, m in zip(r, (135, 729, 200))) / 1064 for r in rows} == {Fraction(27, 133)}
    assert (21-Fraction(27, 133))**2 > 432
    for c in CUTS:
        assert error_squared((P0 if tag[c] == "A" else P1) @ basis, c) == 0
    for y in ys + [(2+1j, 1, -2-2j, -1j), (1-1j, -3j, 0, 4)]:
        a, b, c, d = y
        aa, bb, cc, dd = (int((z.conjugate()*z).real) for z in y)
        e, o = aa+dd, bb+cc
        n = e+o
        xa, xb = aa-dd, bb-cc
        X, Y = int(2*(a.conjugate()*d).real), int(2*(b.conjugate()*c).real)
        px = np.array([[0, 1], [1, 0]])
        py = np.array([[0, -1j], [1j, 0]])
        pz = np.diag([1, -1])
        S = int(np.vdot(y, (np.kron(np.eye(2), px)-np.kron(py, pz)) @ y).real)
        L = int(np.vdot(y, (np.kron(px, np.eye(2))-np.kron(pz, py)) @ y).real)
        w = chart(y) @ basis
        A, B, C = (error_squared(w, c) for c in ((0, 1, 2, 3), (0, 1, 2, 6), (0, 1, 2, 7)))
        assert n*n*(A+B) == 2*e*o + (X-Y)**2 + xa*xa + xb*xb + Fraction(S*S+L*L, 2)
        assert n*n*C == (e-o)**2 + 2*xa*xa + 2*xb*xb
    print("Exact full-twist flat-cut witnesses, ensemble barrier and encoded SOS controls verified.")


def block_check(basis, tag):
    from curvature import block, setup

    rng = np.random.default_rng(8027)
    ids = np.array([0, 1, 53, 8001, 8191])
    section, tables = setup()
    args = (section, tables, ids)
    u = (np.sqrt(1+2*np.sqrt(3))-1)/2
    v = P0 + u*P1
    state = (v @ basis) / (np.linalg.norm(v)*np.sqrt(2048))
    gs, groups = [], []
    for c in CUTS:
        m = flat(state, c)
        rho = m @ m.conj().T
        axes = c + tuple(j for j in SITES if j not in c)
        grad = 1024*((rho @ m).reshape(SHAPE).transpose(np.argsort(axes)).ravel()
                     - np.vdot(rho, rho).real*state)
        match = next((g for g in groups if np.linalg.norm(gs[g[0]]-grad) < 1e-11), None)
        if match is None:
            groups.append([len(gs)])
        else:
            match.append(len(gs))
        gs.append(grad)
    assert sorted((tag[CUTS[g[0]]], len(g)) for g in groups) == [
        ("A", 3), ("A", 8), ("A", 8), ("B", 8), ("B", 8)]
    assert all(tag[CUTS[i]] == tag[CUTS[g[0]]] for g in groups for i in g)
    weighted = sum((2/np.sqrt(3)-1 if tag[CUTS[g[0]]] == "A" else 2-np.sqrt(3))
                   * np.mean([gs[i] for i in g], axis=0) for g in groups)
    print("Independent physical KKT combination, numerical norm:", np.linalg.norm(weighted))
    assert np.linalg.norm(weighted) < 1e-11
    max_diff = 0
    for k in range(3):
        zs = rng.standard_normal((len(ids), 16))
        # Force the zero-syndrome component onto the real sphere tangent.
        vreal = np.r_[v.real, v.imag]
        zs[0] -= (zs[0] @ vreal) / (vreal @ vreal) * vreal
        if k == 0:
            zs[1:] = 0
        zs /= np.linalg.norm(zs)
        direction = np.zeros_like(state)
        for j, z in zip(ids, zs):
            p = int(section[j])
            a, b = p & 65535, p >> 16
            tmp = ((z[:8] + 1j*z[8:]) @ basis) / np.sqrt(2048)
            direction += (tmp * PARITY[WORDS & b])[WORDS ^ a] * PHASES[(a & b).bit_count() % 4]
        assert abs(np.vdot(direction, state).real) < 1e-13
        assert abs(np.vdot(direction, direction).real-1) < 1e-13
        for c in CUTS:
            m, n = flat(state, c), flat(direction, c)
            rho, r1 = m @ m.conj().T, n @ m.conj().T
            r1 += r1.conj().T
            r2 = 2*(n @ n.conj().T - rho)
            direct = 512*(np.vdot(r1, r1).real + np.vdot(rho, r2).real)
            computed = np.einsum("ji,jik,jk->", zs, block(c, *args), zs)
            max_diff = max(max_diff, abs(direct-computed))
    assert max_diff < 2e-10
    print("Numerical Gram Hessian vs predicted mixed-syndrome form, max difference:", max_diff)


def integer_check():
    from certify_curvature import certificate

    data = {}
    def capture(frame, event, _):
        if event == "return":
            data.update({k: frame.f_locals[k] for k in ("D", "R", "margin") if k in frame.f_locals})
        return capture

    def trace(frame, event, _):
        return capture if event == "call" and frame.f_code is certificate.__code__ else None

    sys.settrace(trace)
    try:
        certificate()
    finally:
        sys.settrace(None)
    minimum = None
    for d, r, margins in zip(data["D"], data["R"], data["margin"]):
        r = r.astype(object)
        s = r.T @ d.astype(object) @ r
        assert np.array_equal(s, s.T)
        for i, row in enumerate(s):
            m = row[i] - sum(abs(a) for j, a in enumerate(row) if j != i)
            assert m == margins[i] and m > 0
            minimum = m if minimum is None else min(minimum, m)
    assert len(data["D"]) == 8192
    print("All congruences independently verified with Python arbitrary-precision integers:", minimum)


if __name__ == "__main__":
    basis = archive_and_code()
    tag = direct_line(basis)
    restrictions(basis, tag)
    block_check(basis, tag)
    integer_check()
