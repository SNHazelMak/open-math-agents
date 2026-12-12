"""Check affine equations and reduced cones for Q(sqrt(5)) candidates."""
import argparse
import json
from math import isqrt
from pathlib import Path
from time import perf_counter

from analysis.team_sdp_r7_bases import prep
from analysis.team_sdp_r7_cones import BASE, SHEARS
from analysis.team_sdp_r7_gram import P, Q, np
from analysis.team_sdp_r7_orbits import Orbits
from analysis.team_sdp_r7_spectrum import evaluate, stencil
from analysis.team_sdp_r8_face import complements
from analysis.team_sdp_r8_galois import coordinates, similitude
from analysis.team_sdp_r8_sparse import sparse_rows, spectators


DYADIC = 2**60
ROOT_SCALE = 2**100
ENTRY_SCALE = 2**75
FACTOR_SCALE = 2**40


def ceiling(n, d):
    return -((-n)//d)


def roots():
    """Closed dyadic intervals for real and imaginary parts of each fifth root."""
    s = ROOT_SCALE
    r = isqrt(5*s*s)
    c1 = ((r-s)//4, ceiling(r+1-s, 4))
    c2 = ((-r-1-s)//4, ceiling(-r-s, 4))
    i1 = (isqrt((5*s+r)*s//8), isqrt((5*s+r+1)*s//8)+1)
    i2 = (isqrt((5*s-r-1)*s//8), isqrt((5*s-r)*s//8)+1)
    return [(s, s), c1, c2, c2, c1], [(0, 0), i1, i2, (-i2[1], -i2[0]), (-i1[1], -i1[0])]


def times_sqrt5(bounds):
    s = ROOT_SCALE
    r = isqrt(5*s*s)
    result = []
    for low, high in bounds:
        candidates = [low*r, low*(r+1), high*r, high*(r+1)]
        result.append((min(candidates)//s, ceiling(max(candidates), s)))
    return result


def centers(coef, bounds, denominator):
    lo = hi = 0
    for v, (l, h) in zip(coef, bounds):
        if v < 0:
            l, h = h, l
        lo += v*l
        hi += v*h
    denom = ROOT_SCALE * denominator * BASE
    lower = lo * ENTRY_SCALE // denom
    upper = ceiling(hi * ENTRY_SCALE, denom)
    assert upper-lower <= 2, "outward entry interval wider than two units"
    return (upper+lower)//2


def integer_matrix(s, aa, bb, denominator, k):
    n, i, j, ids, p, _ = s
    ex = (-SHEARS @ P[k, 1:]) % 5
    wt = np.array([26**3, 26**2, 26, 1], dtype=np.int64)
    coeff = []
    for y_int in (aa, bb):
        if y_int is bb and not np.any(bb):
            break
        x = y_int[ids] * wt[p]
        coeff.extend(x[:, ex == h].sum(axis=1) for h in range(5))
    coeff = np.stack(coeff, axis=1)
    real, imag = roots()
    if coeff.shape[1] == 10:
        real += times_sqrt5(real)
        imag += times_sqrt5(imag)
    a = np.empty((n, n), dtype=object)
    b = np.empty((n, n), dtype=object)
    a[i, j] = [centers(row, real, denominator) for row in coeff]
    b[i, j] = [centers(row, imag, denominator) for row in coeff]
    a[j, i] = a[i, j]
    b[j, i] = -b[i, j]
    assert max(abs(b.diagonal())) <= 1, "diagonal disagrees with Hermiticity"
    b[np.diag_indices(n)] = 0
    return a, b


def prove_pd(s, y, aa, bb, denominator, k):
    m = evaluate(s, y)
    a, b = integer_matrix(s, aa, bb, denominator, k)
    inv = np.linalg.inv(np.linalg.cholesky(m)).conj().T
    u = np.rint(inv.real*FACTOR_SCALE).astype(object)
    v = np.rint(inv.imag*FACTOR_SCALE).astype(object)
    u = np.vectorize(int, otypes=[object])(u)
    v = np.vectorize(int, otypes=[object])(v)
    c = a @ u - b @ v
    d = a @ v + b @ u
    e = u.T @ c + v.T @ d
    f = u.T @ d - v.T @ c
    scale = ENTRY_SCALE * FACTOR_SCALE**2
    e[np.diag_indices(len(m))] -= scale
    # The entry error is <= 2 units in each of real and imaginary part.
    cols = (abs(u)+abs(v)).sum(axis=0)
    row_error = 4 * max(cols) * sum(cols)
    defect = max((abs(e)+abs(f)).sum(axis=1)) + row_error
    assert 2*defect < scale, "interval congruence did not separate zero"
    # B*MB > I/2 implies nonsingular B and M > I/(2 ||B||_F^2).
    return scale, defect, FACTOR_SCALE**2, 2*((u*u).sum()+(v*v).sum())


def coefficients(candidate, orbit):
    p = Path(candidate)
    if p.suffix == ".npy":
        y = np.load(p)
        s = similitude(orbit, 2)
        y = (y+y[s[s]]) / 2
        ya, yb = (y+y[s]) / 2, (y-y[s]) / (2*np.sqrt(5.))
        a_ids, b_ids = coordinates(s, orbit.normal_id)
        aa = np.zeros(orbit.size, dtype=object)
        bb = np.zeros_like(aa)
        for i, (ix, _) in a_ids.items():
            aa[i] = round(float(ya[ix])*DYADIC)
        for i, (ix, sign) in b_ids.items():
            bb[i] = sign*round(float(yb[-ix])*DYADIC)
        return aa, bb, DYADIC
    data = json.loads(p.read_text(encoding="utf-8"))
    aa, bb = (np.array(data[key], dtype=object) for key in ("rational", "radical"))
    den = data["denominator"]
    assert type(den) is int and den > 0 and all(type(c) is int for c in (*aa, *bb))
    return aa, bb, den


def run(candidate):
    start = perf_counter()
    orbit = Orbits()
    aa, bb, denominator = coefficients(candidate, orbit)
    assert aa[0] == denominator and bb[0] == 0
    y = np.array([x / denominator for x in aa]) + np.sqrt(5.)*np.array([x / denominator for x in bb])
    data = prep()
    passed = 0
    for q in Q:
        for k, basis in complements(q, data):
            s = stencil(orbit, basis, k)
            try:
                den, num, lower_num, lower_den = prove_pd(s, y, aa, bb, denominator, k)
            except (AssertionError, np.linalg.LinAlgError) as error:
                print(f"charge={q} sector={k} no positive-margin certificate: "
                      f"{type(error).__name__}: {error}", flush=True)
                continue
            passed += 1
            print(f"charge={q} sector={k} exact congruence defect <= {num}/{den} "
                  f"and min eigenvalue > {lower_num}/{lower_den}", flush=True)
    print(f"exact positive-definite cones={passed}/15", flush=True)
    unique = set()
    for four in spectators():
        unique.update(sparse_rows(orbit, four))
    def residual(row):
        return (sum(c*aa[i]+5*d*bb[i] for i, c, d in row),
                sum(c*bb[i]+d*aa[i] for i, c, d in row))

    fail = 0
    first = None
    upper = 0
    for r in sorted(unique):
        a, b = residual(r)
        upper = max(upper, abs(a)+3*abs(b))
        if a or b:
            fail += 1
            if first is None:
                first = a, b
    print(f"exact affine failures={fail}/{len(unique)}; "
          f"max absolute normalized row residual <= {upper}/{denominator}", flush=True)
    if fail:
        a, b = first
        print(f"first failed exact row has numerator {a} + ({b}) sqrt(5); "
              f"denominator={denominator}", flush=True)
    if passed == 15 and not fail:
        print("Verified strictly feasible pinned degree-six witness.", flush=True)
    print(f"verification wall={perf_counter()-start:.3f}s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("candidate")
    run(parser.parse_args().candidate)
