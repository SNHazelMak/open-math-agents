"""Lift a modular pivot profile and independently replay the original rows."""
import argparse
import json
import os
from fractions import Fraction
from math import gcd, isqrt, lcm
from pathlib import Path
from subprocess import run as subprocess_run
from time import process_time

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"

from analysis.team_sdp_r7_affine import exact_blocks
from analysis.team_sdp_r7_gram import np
from analysis.team_sdp_r7_orbits import Orbits
from analysis.team_sdp_r8_galois import coordinates, similitude


PREFIX = r"analysis\team_sdp_r9"
SEED = r"analysis\team_sdp_r8_candidate.npy"


def matrix():
    source = np.memmap(PREFIX + "_rows.bin", dtype="<i4", mode="r")
    m, n, nnz = map(int, source[:3])
    assert len(source) == 4 + n + m + 2*nnz
    return (source[3:3+n], source[3+n:4+n+m],
            source[4+n+m:].reshape(nnz, 2))


def profile(p, strategy):
    data = np.fromfile(PREFIX + f"_p{p}_s{strategy}.bin", dtype="<i4")
    assert len(data) == 2 + 2*data[1]
    return int(data[0]), data[2:].reshape(-1, 2).tolist()


def seed_coordinates(labels, orbit):
    y = np.load(SEED)
    s = similitude(orbit, 2)
    y = (y+y[s[s]]) / 2
    ya, yb = (y+y[s]) / 2, (y-y[s]) / (2*np.sqrt(5.))
    a_ids, b_ids = coordinates(s, orbit.normal_id)
    seed = np.array([ya[i] if i >= 0 else yb[-i] for i in labels])
    return seed, a_ids, b_ids


def pack(x, seed):
    den = lcm(*(v.denominator for v in x))
    integers = [v.numerator*(den//v.denominator) for v in x]
    print(f"common denominator bits={den.bit_length()} "
          f"max coordinate change={max(abs(float(v)-s) for v, s in zip(x, seed)):.9g}",
          flush=True)
    return den, integers


def exact_rows(ptr, flat, integers):
    exact = np.array(integers, dtype=object)
    for lo in range(0, len(ptr)-1, 4096):
        hi = min(lo+4096, len(ptr)-1)
        q = flat[ptr[lo]:ptr[hi]]
        accum = np.add.reduceat(exact[q[:, 0]] * q[:, 1].astype(object), ptr[lo:hi]-ptr[lo])
        yield lo, accum


def replay(ptr, flat, integers):
    bad, first = 0, None
    for lo, accum in exact_rows(ptr, flat, integers):
        fails = np.flatnonzero(accum)
        if first is None and len(fails):
            first = int(lo+fails[0]), accum[fails[0]]
        bad += len(fails)
    print(f"exact rational row replay: failures={bad}/{len(ptr)-1}", flush=True)
    return first


def replay_original(orbit, aa, bb):
    from sympy import nextprime
    start = process_time()
    checked, modulus, p = 0, 1, 2**43
    weights = np.array([26**3, 26**2, 26, 1], dtype=np.int64)
    bound = 313*112*26**3*max(max(abs(aa)), max(abs(bb)))
    moduli = []
    while modulus <= bound:
        p = int(nextprime(p))
        assert p < 2**44 and gcd(modulus, p) == 1
        modulus *= p
        moduli.append((p, np.asarray(aa % p, dtype=np.int64),
                        np.asarray(bb % p, dtype=np.int64)))
    for q, b, ids, powers, a, c in exact_blocks(orbit):
        assert a.shape == c.shape and a.shape[1] <= 313
        assert abs(a).max() <= 102 and abs(c).max() <= 2
        a, c = a.astype(np.int64), c.astype(np.int64)
        w = weights[powers]
        for p, ar, br in moduli:
            x, y = ar[ids] * w % p, br[ids] * w % p
            real = (x @ a.T + 5 * (y @ c.T)) % p
            radical = (y @ a.T + x @ c.T) % p
            assert not (np.any(real) or np.any(radical)), (q, b, p)
        checked += ids.shape[0]*a.shape[0]
    print(f"exact original cosine row replay: failures=0/{checked}; "
          f"modulus bits={modulus.bit_length()} exceeds bound bits={bound.bit_length()}; "
          f"CPU={process_time()-start:.3f}s", flush=True)


def lift(args):
    labels, ptr, flat = matrix()
    end, pivots = profile(args.prime, args.strategy)
    print(f"using {len(pivots)} modular pivots from {end} processed rows; "
          f"free excluding normalization={len(labels)-len(pivots)-1}", flush=True)
    orbit = Orbits()
    d, ints, a_ids, b_ids = adic(args, labels, ptr, flat, pivots, orbit)
    x = dict(zip(map(int, labels), ints))
    aa = np.zeros(orbit.size, dtype=object)
    bb = np.zeros_like(aa)
    for i, (k, sign) in a_ids.items():
        aa[i] = sign*x[k]
    for i, (k, sign) in b_ids.items():
        bb[i] = sign*x[k]
    assert aa[0] == d and bb[0] == 0
    replay_original(orbit, aa, bb)
    Path(args.output).write_text(json.dumps(
        dict(denominator=d, rational=aa.tolist(), radical=bb.tolist())),
        encoding="utf-8")


def reconstruct(x, modulus, bound):
    u, v, a, b = modulus, x, 0, 1
    while v > bound:
        q, r = divmod(u, v)
        u, v, a, b = v, r, b, a-q*b
    if b < 0:
        v, b = -v, -b
    if 0 < b <= bound and gcd(v, b) == 1 and (v-b*x) % modulus == 0:
        return Fraction(v, b)
    return None


def numerical_refine(ptr, flat, fixed, scale, zero, iterations):
    from scipy.sparse import csr_matrix
    from scipy.sparse.linalg import lsqr
    t = process_time()
    cols = flat[:, 0].copy()
    data = flat[:, 1].astype(float)
    weights = np.sqrt(np.add.reduceat(data**2, ptr[:-1]))
    data /= np.repeat(weights, np.diff(ptr))
    data[cols == zero] = 0.
    op = csr_matrix((data, cols, ptr), shape=(len(ptr)-1, len(fixed)))
    for i in range(2):
        r = np.concatenate([np.array(v, dtype=float) for _, v in exact_rows(ptr, flat, fixed)])
        r /= weights*scale
        solution = lsqr(op, r, atol=1e-13, btol=1e-13, iter_lim=iterations)
        fixed = [a-round(float(b)*scale) for a, b in zip(fixed, solution[0])]
        fixed[zero] = scale
        print(f"numerical affine refinement {i+1}: initial max residual={max(abs(r)):.9g} "
              f"projected l2={solution[3]:.9g} iterations={solution[2]} "
              f"CPU={process_time()-t:.3f}s", flush=True)
    return fixed


def adic(args, labels, ptr, flat, pivots, orbit):
    seed, a_ids, b_ids = seed_coordinates(labels, orbit)
    scale = 2**args.bits
    fixed = [round(float(a)*scale) for a in seed]
    zero, = np.flatnonzero(labels == 0)
    fixed[zero] = scale
    assert all(j != zero for _, j in pivots), "normalization is a pivot"
    if args.refine:
        fixed = numerical_refine(ptr, flat, fixed, scale, zero, args.refine)
    p = args.prime
    pivot_path = PREFIX + f"_p{p}_s{args.strategy}.bin"
    free = Path(PREFIX + "_free.txt")
    result = Path(PREFIX + f"_adic_{p}.txt")
    result.unlink(missing_ok=True)
    free.write_text("\n".join(map(str, fixed)) + "\n", encoding="ascii")
    try:
        subprocess_run(["pwsh", "-NoProfile", "-File", PREFIX + "_eliminate.ps1",
                        "-Prime", str(p), "-Budget", str(args.budget),
                        "-ProfilePath", pivot_path, "-Digits", str(args.digits)], check=True)
        modulus, *residues = map(int, result.read_text(encoding="ascii").splitlines())
    finally:
        free.unlink(missing_ok=True)
        result.unlink(missing_ok=True)
    assert modulus == p**args.digits and len(residues) == len(labels)
    bound = isqrt((modulus-1)//2)
    proposed = [reconstruct(x, modulus, bound) for x in residues]
    count = sum(x is None for x in proposed)
    print(f"p-adic modulus bits={modulus.bit_length()} unreconstructed={count}/{len(labels)}",
          flush=True)
    assert count == 0
    x = [v/scale for v in proposed]
    assert x[zero] == 1
    d, ints = pack(x, seed)
    bad = replay(ptr, flat, ints)
    assert bad is None, f"first failed rational row and residual numerator: {bad}"
    return d, ints, a_ids, b_ids


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("mod", "rank", "adic"))
    parser.add_argument("--prime", type=int, default=1033)
    parser.add_argument("--strategy", type=int, default=3)
    parser.add_argument("--budget", type=int, default=360)
    parser.add_argument("--bits", type=int, default=85)
    parser.add_argument("--refine", type=int, default=60)
    parser.add_argument("--digits", type=int, default=192)
    parser.add_argument("--output", default=PREFIX + "_candidate.json")
    args = parser.parse_args()
    if args.mode == "rank":
        p = args.prime
        subprocess_run(["pwsh", "-NoProfile", "-File", PREFIX + "_eliminate.ps1",
                        "-Prime", str(p), "-Budget", str(args.budget),
                        "-Strategy", "4", "-ProfilePath",
                        PREFIX + f"_p{p}_s{args.strategy}.bin"], check=True)
    elif args.mode == "mod":
        subprocess_run(["pwsh", "-NoProfile", "-File", PREFIX + "_eliminate.ps1",
                        "-Prime", str(args.prime), "-Budget", str(args.budget),
                        "-Strategy", str(args.strategy)], check=True)
    else:
        lift(args)
