"""Diagnostic 3 for r4s3: test random non-linear quasigroup-tree + PT-mutated index-d near-OAs on (4,4), (6,4), (8,4)."""
import itertools
import os
import sys
import time

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from engine.core import Problem
from strategies.r1s2 import _make, _lm_polish


def random_latin_square(d, rng):
    """Generate a random Latin square of order d via Jacobson-Matthews-style random base + isotopy + cycles."""
    # Start from cyclic or (for d=4) randomly either Z_4 or Z_2^2 addition table, then apply random isotopy
    if d == 4 and rng.random() < 0.5:
        L = np.array([[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]], dtype=np.int32)
    else:
        a = np.arange(d, dtype=np.int32)
        L = (a[:, None] + a[None, :]) % d
    # Random row/col/symbol permutations (isotopy)
    pr = rng.permutation(d)
    pc = rng.permutation(d)
    ps = rng.permutation(d)
    L = ps[L[pr][:, pc]]
    # Random 2x2 intercalate swaps to leave group tables when d >= 4
    for _ in range(d * d):
        r1, r2 = rng.choice(d, size=2, replace=False)
        c1, c2 = rng.choice(d, size=2, replace=False)
        if L[r1, c1] == L[r2, c2] and L[r1, c2] == L[r2, c1]:
            L[r1, c1], L[r1, c2] = L[r1, c2], L[r1, c1]
            L[r2, c1], L[r2, c2] = L[r2, c2], L[r2, c1]
    return L


def sample_nonlinear_quasigroup_table(problem, rng):
    """Build a random non-linear M = d^(k+1) table by composing random Latin squares (quasigroups)
    and optional non-linear slice permutations."""
    n, d, k, D = problem.n, problem.d, problem.k, problem.D
    n_fixed = min(k + 1, n)
    n_free = n - n_fixed
    M = d ** n_fixed
    base = np.array(np.unravel_index(np.arange(M, dtype=np.int32), (d,) * n_fixed)).T
    W = np.empty((M, n), dtype=np.int32)
    W[:, :n_fixed] = base
    for c in range(n_fixed, n):
        order = rng.permutation(n_fixed)
        acc = W[:, order[0]].copy()
        for j in range(1, n_fixed):
            L = random_latin_square(d, rng)
            acc = L[acc, W[:, order[j]]]
        W[:, c] = acc
    return W


def oa_and_sing(problem, W):
    n, d, k, D = problem.n, problem.d, problem.k, problem.D
    lam = len(W) // D
    pows = d ** np.arange(k - 1, -1, -1, dtype=np.int32)
    e_oa = 0
    for s in itertools.combinations(range(n), k):
        v = W[:, s] @ pows
        c = np.bincount(v, minlength=D)
        e_oa += int(np.sum((c - lam) ** 2))
    tot_sing = 0
    for S, Sc in problem.cuts:
        x = W[:, S] @ (d ** np.arange(len(S) - 1, -1, -1, dtype=np.int32))
        y = W[:, Sc] @ (d ** np.arange(len(Sc) - 1, -1, -1, dtype=np.int32))
        B = np.zeros((D, D), dtype=np.int32)
        B[x, y] = 1
        C = B @ B.T
        np.fill_diagonal(C, 0)
        tot_sing += int(np.sum(C == 1)) // 2
    return e_oa, tot_sing


def is_affine_over_z2_or_z4(W, d):
    """Quick non-linearity check: check whether W (mod Z_2^2 or Z_4) is closed under a+b-c for 200 random triples."""
    M = len(W)
    rng = np.random.default_rng(0)
    rows = {tuple(r) for r in W}
    # Check Z_d affine closure (a + b - c) mod d
    ok_zd = True
    for _ in range(200):
        i, j, l = rng.integers(0, M, size=3)
        t = tuple(((W[i] + W[j] - W[l]) % d).tolist())
        if t not in rows:
            ok_zd = False
            break
    # Check XOR (Z_2^m) affine closure if d is power of 2
    ok_xor = False
    if (d & (d - 1)) == 0:
        ok_xor = True
        for _ in range(200):
            i, j, l = rng.integers(0, M, size=3)
            t = tuple((W[i] ^ W[j] ^ W[l]).tolist())
            if t not in rows:
                ok_xor = False
                break
    return ok_zd, ok_xor


def sparse_phase_and_free(problem, W, rng, budget_s=2.0):
    """Optimize phases then free amplitudes on support W (handles any W, even non-OA)."""
    d, D = problem.d, problem.D
    N = len(W)
    ncut = len(problem.cuts)
    ii, jj, ee, cc, tt = [], [], [], [], []
    off = 0
    missing_per_cut = np.zeros(ncut, dtype=float)
    for ci, (S, Sc) in enumerate(problem.cuts):
        x = W[:, S] @ (d ** np.arange(len(S)))
        y = W[:, Sc] @ (d ** np.arange(len(Sc)))
        order = np.argsort(y, kind="stable")
        ys = y[order]
        brk = np.flatnonzero(np.diff(ys)) + 1
        starts = np.concatenate([[0], brk])
        sizes = np.diff(np.concatenate([starts, [len(ys)]]))
        gid = np.repeat(np.arange(len(starts)), sizes)
        s_el = sizes[gid]
        tot = int(s_el.sum())
        P_i = np.repeat(np.arange(len(ys)), s_el)
        base = np.repeat(np.cumsum(s_el) - s_el, s_el)
        P_j = np.repeat(starts[gid], s_el) + (np.arange(tot) - base)
        I, J = order[P_i], order[P_j]
        key = x[I] * D + x[J]
        uk, e = np.unique(key, return_inverse=True)
        missing = D - np.count_nonzero((uk // D) == (uk % D))
        missing_per_cut[ci] = float(missing)
        ii.append(I); jj.append(J); ee.append(e + off)
        cc.append(np.full(len(uk), ci)); tt.append(((uk // D) == (uk % D)).astype(float))
        off += len(uk)
    I, J, E = np.concatenate(ii), np.concatenate(jj), np.concatenate(ee)
    cut_of = np.concatenate(cc)
    T = np.concatenate(tt)
    ne = off

    def fg_a(a, p=1.0):
        prod = a[I] * np.conj(a[J])
        A = D * (np.bincount(E, prod.real, ne) + 1j * np.bincount(E, prod.imag, ne)) - T
        Fc = np.bincount(cut_of, A.real ** 2 + A.imag ** 2, ncut) + missing_per_cut
        if p == 1.0:
            f, Aw = float(Fc.sum()), A
        else:
            f = float(np.sum(Fc ** p))
            Aw = A * (p * Fc ** (p - 1))[cut_of]
        h = Aw[E] * a[J]
        g = np.bincount(I, h.real, N) + 1j * np.bincount(I, h.imag, N)
        return f, 4.0 * D * g

    r0 = 1.0 / np.sqrt(N)
    th0 = rng.uniform(0, 2 * np.pi, N)
    t0 = time.time()
    st = {"a": r0 * np.exp(1j * th0)}

    def fph(th):
        a = r0 * np.exp(1j * th)
        f, g = fg_a(a, 1.0)
        st["a"] = a
        return f, -np.imag(np.conj(g) * a)

    def cb(xk):
        if time.time() - t0 > budget_s * 0.5:
            raise StopIteration

    try:
        minimize(fph, th0, jac=True, method="L-BFGS-B", callback=cb, options={"maxiter": 600})
    except StopIteration:
        pass
    a = st["a"]

    def fc(x):
        ac = x[:N] + 1j * x[N:]
        f, g = fg_a(ac, 1.0)
        st["a"] = ac
        return f, np.concatenate([g.real, g.imag])

    def cb2(xk):
        if time.time() - t0 > budget_s:
            raise StopIteration

    try:
        minimize(fc, np.concatenate([a.real, a.imag]), jac=True, method="L-BFGS-B", callback=cb2, options={"maxiter": 600})
    except StopIteration:
        pass
    a = st["a"]
    psi = np.zeros(problem.shape, dtype=complex)
    psi[tuple(W.T)] = a
    psi /= np.linalg.norm(psi)
    return psi


def run_test(n, d, n_samples=200):
    prob = Problem(n, d)
    rng = np.random.default_rng(42)
    t0 = time.time()
    best_W, best_score = None, (10**9, 10**9)
    for _ in range(n_samples):
        W = sample_nonlinear_quasigroup_table(prob, rng)
        oa, sg = oa_and_sing(prob, W)
        sc = (oa + 2 * sg, oa)
        if sc < best_score:
            best_score = sc
            best_W = W
            if sc == (0, 0):
                break
    oa, sg = oa_and_sing(prob, best_W)
    zd, xor = is_affine_over_z2_or_z4(best_W, d)
    print(f"({n},{d}) best of {n_samples} quasigroup tables ({time.time()-t0:.2f}s): oa={oa}, sing={sg}, "
          f"Z_d-affine={zd}, XOR-affine={xor}")
    psi = sparse_phase_and_free(prob, best_W, rng, budget_s=2.0)
    e = prob.cut_errors(psi)
    print(f"   sparse phase+free: max_err={e.max():.6g} A4={2*np.sum(e**2):.4f}")
    if e.max() > 1e-9 and prob.D <= 64:
        N, to_c, to_r, fg, _, _ = _make(prob)
        t1 = time.time()
        st = {"x": to_r(psi)}
        def cb(xk):
            st["x"] = xk.copy()
            if time.time() - t1 > 2.0:
                raise StopIteration
        try:
            res = minimize(fg, to_r(psi), jac=True, method="L-BFGS-B", callback=cb, options={"maxiter": 400})
            xf = res.x
        except StopIteration:
            xf = st["x"]
        psi2 = to_c(xf)
        psi2 /= np.linalg.norm(psi2)
        e2 = prob.cut_errors(psi2)
        print(f"   full-space L-BFGS: max_err={e2.max():.6g} A4={2*np.sum(e2**2):.4f}")


if __name__ == "__main__":
    t_all = time.time()
    run_test(4, 4, 40)
    run_test(6, 4, 80)
    run_test(8, 4, 30)
    print(f"Total time: {time.time() - t_all:.2f}s")
