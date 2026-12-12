"""Clifford-invariant degree-four characteristic-function moment SDP."""
import os
import sys

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import permutations, product
from time import perf_counter

import cvxpy as cp
import numpy as np
from scipy.linalg import eigh

START = perf_counter()
PTS = np.array(list(product(range(5), repeat=4)))
INV = np.array([0, 1, 3, 2, 4])
E = PTS[125]


def coord(x):
    return (x % 5) @ np.array([125, 25, 5, 1])


def pairing(x, y):
    return (np.sum(x[..., 2:] * y[..., :2] - x[..., :2] * y[..., 2:], axis=-1)) % 5


def orbit(a, b, c):
    # Row space of the 4 x 3 column matrix, plus its alternating Gram.
    xyz = np.stack((a, b, c), axis=-1)
    rank = (xyz != 0).any(axis=(1, 2)).astype(int)
    first_row = xyz[np.arange(len(xyz)), (xyz != 0).any(axis=2).argmax(axis=1)]
    invariant = projective(first_row)
    for i, j in ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)):
        cross = np.cross(xyz[:, i], xyz[:, j]) % 5
        use = (rank == 1) & (cross != 0).any(axis=1)
        invariant[use] = projective(cross[use])
        rank[use] = 2
        if use.any():
            xx = xyz[use]
            has3 = ((xx * cross[use, None, :]).sum(axis=2) % 5 != 0).any(axis=1)
            rank[np.flatnonzero(use)[has3]] = 3
    invariant[rank == 3] = 0
    gram = pairing(a, b) * 25 + pairing(a, c) * 5 + pairing(b, c)
    return (rank * 125 + invariant) * 125 + gram


def projective(rows):
    first = rows[np.arange(len(rows)), (rows != 0).argmax(axis=1)]
    return ((rows * INV[first, None]) % 5) @ np.array([25, 5, 1])


def keys(q):
    reps = PTS[coord(PTS) <= coord(q - PTS)]
    n = len(reps)
    a, b = np.repeat(reps, n, axis=0), np.tile(reps, (n, 1))
    quad = (-a % 5, (a - q) % 5, b, (q - b) % 5)
    labels = np.full(n * n, 62500)
    for i, j, k, _ in permutations(range(4)):
        np.minimum(labels, orbit(quad[i], quad[j], quad[k]), out=labels)
    return reps, labels.reshape(n, n)


def little_perms(q, reps):
    n = len(reps)
    lookup = np.full(625, -1)
    lookup[coord(reps)] = np.arange(n)
    for v in PTS[(pairing(PTS, q) == 0) & (coord(PTS) != 0)]:
        image = (reps + pairing(reps, v)[:, None] * v) % 5
        perm = lookup[np.minimum(coord(image), coord(q - image))]
        assert (perm >= 0).all()
        yield perm


def blocks(q, reps, index, m):
    # An invariant matrix commutes with each little-group permutation.
    # Diagonalize a generic self-adjoint combination to split all such matrices.
    n = len(reps)
    h = np.zeros((n, n))
    rows = np.arange(n)
    rng = np.random.default_rng(2612)
    for perm in little_perms(q, reps):
        assert np.array_equal(index, index[perm][:, perm])
        weight = rng.normal()
        h[rows, perm] += weight
        h[perm, rows] += weight
    evals, u = eigh(h)
    cuts = np.flatnonzero(np.diff(evals) > 1e-8) + 1
    for sub in np.split(u, cuts, axis=1):
        k = sub.shape[1]
        coeff = np.empty((k, k, m))
        for i in range(k):
            for j in range(i + 1):
                coeff[i, j] = coeff[j, i] = np.bincount(
                    index.ravel(), weights=np.outer(sub[:, i], sub[:, j]).ravel(), minlength=m
                )
        yield coeff


def minor_rows(q, reps, index, m):
    n = len(reps)
    rel = (reps - 3*q) % 5
    unit = (2 - np.all(rel == 0, axis=1)) / 25
    op = np.cos(2*np.pi*pairing(rel[:, None], rel[None, :])/5) * unit
    assert np.max(np.abs(op @ op - np.eye(n))) < 1e-12
    op -= np.eye(n)
    orbit_ids = np.arange(n)
    perms = list(little_perms(q, reps))
    for _ in range(n):
        old = orbit_ids.copy()
        for perm in perms:
            np.minimum(orbit_ids, orbit_ids[perm], out=orbit_ids)
        if np.array_equal(old, orbit_ids):
            break
    # Other columns are obtained by a simultaneous little-group permutation.
    for b in np.unique(orbit_ids):
        incidence = np.eye(m)[index[:, b]]
        yield from op @ incidence


def run(use_minors, flat):
    reps0, key0 = keys(PTS[0])
    reps1, key1 = keys(E)
    labels, ids = np.unique(np.stack((key0, key1)), return_inverse=True)
    i0, i1 = ids.reshape(2, *key0.shape)
    m = len(labels)
    assert np.array_equal(i0, i0.T) and np.array_equal(i1, i1.T)
    print(f"orbit variables={m}; raw PSD orders={len(i0)},{len(i1)}", flush=True)
    eq, rhs = [], []
    eq.append(np.eye(1, m, i0[0, 0]).ravel())
    rhs.append(1)
    for q, reps, index in ((PTS[0], reps0, i0), (E, reps1, i1)):
        weights = (2 - np.all((2 * reps - q) % 5 == 0, axis=1)) * np.cos(
            2 * np.pi * (3 * pairing(reps, q) % 5) / 5
        )
        weights[0] -= 25
        eq.extend(np.array([np.bincount(row, weights=weights, minlength=m) for row in index]))
        rhs.extend(np.zeros(len(index)))
        if use_minors:
            rows = list(minor_rows(q, reps, index, m))
            eq.extend(rows)
            rhs.extend(np.zeros(len(rows)))
    if flat:
        flat_zero = np.r_[1., np.full(len(i0) - 1, 1 / 26)]
        for k in np.unique(i0):
            row, col = np.argwhere(i0 == k)[0]
            eq.append(np.eye(1, m, k).ravel())
            rhs.append(flat_zero[row] * flat_zero[col])
    # Exact Weyl scaling is in the equations; least-squares elimination is numerical.
    from scipy.linalg import null_space
    eq, rhs = np.array(eq), np.array(rhs)
    offset = np.linalg.lstsq(eq, rhs, rcond=1e-10)[0]
    print(f"least-squares inconsistency={np.max(np.abs(eq @ offset-rhs)):.8g}", flush=True)
    kernel = null_space(eq, rcond=1e-10)
    print(f"affine dimension={kernel.shape[1]}", flush=True)
    print("moment labels:", labels.tolist(), flush=True)
    if not kernel.shape[1] or np.max(np.abs(eq @ offset - rhs)) > 1e-9:
        print("offset:", offset.tolist())
        print("offset minima:", np.linalg.eigvalsh(offset[i0])[0], np.linalg.eigvalsh(offset[i1])[0])
        return
    x = cp.Variable(kernel.shape[1])
    moments = offset + kernel @ x
    constraints = []
    for q, reps, index in ((PTS[0], reps0, i0), (E, reps1, i1)):
        sizes = []
        for coeff in blocks(q, reps, index, m):
            k = len(coeff)
            sizes.append(k)
            flat = coeff.reshape(k*k, m)
            mats = flat @ kernel
            shift = flat @ offset
            # Prune only numerically zero blocks; rescale small matrices for SCS.
            scale = max(np.max(np.abs(mats)), np.max(np.abs(shift)))
            if scale > 1e-10:
                constraints.append(cp.reshape((mats @ x + shift) / scale, (k, k), order="C") >> 0)
        print(f"orders for {q}: {dict((k, sizes.count(k)) for k in sorted(set(sizes)))}", flush=True)
    print(f"active cones={len(constraints)}, preparation={perf_counter()-START:.3f}s", flush=True)
    problem = cp.Problem(cp.Minimize((1 + 624 * moments[i0[1, 1]]) / 25), constraints)
    t0 = perf_counter()
    problem.solve(solver="CLARABEL", tol_gap_abs=1e-11, tol_gap_rel=1e-11, tol_feas=1e-11)
    print(f"{problem.status}: {problem.value:.15f}; gap from 1/13={problem.value-1/13:.8g}; "
          f"solve wall={perf_counter()-t0:.3f}s solver={problem.solver_stats.solve_time:.3f}s")
    y = moments.value
    if y is not None:
        print("moments:", y.tolist())
        print(f"affine residual={np.max(np.abs(eq @ y-rhs)):.3g}, "
              f"full-block eigenvalue minima={eigh(y[i0], subset_by_index=(0,0), eigvals_only=True)[0]:.3g},"
              f"{eigh(y[i1], subset_by_index=(0,0), eigvals_only=True)[0]:.3g}")


if __name__ == "__main__":
    run("--minors" in sys.argv, "--flat" in sys.argv)
