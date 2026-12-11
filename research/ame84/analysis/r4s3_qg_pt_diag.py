"""Diagnostic 4 for r4s3: test vectorized/fast quasigroup-tree + slice-warp PT for non-linear index-d OA(d^(k+1), n, d, k)."""
import itertools
import os
import sys
import time

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from engine.core import Problem
from analysis.r4s3_nl_diag import random_latin_square, is_affine_over_z2_or_z4, oa_and_sing


def eval_oa_fast(W, subs_arr, pows, D, lam):
    tot = 0
    lam2D = lam * lam * D
    for s in subs_arr:
        v = W[:, s] @ pows
        c = np.bincount(v, minlength=D)
        tot += int(np.sum(c * c) - lam2D)
    return tot


def evolve_quasigroup_oa(problem, rng, budget_s=3.0, n_pop=8, force_nonlinear=True):
    """Evolutionary / PT search over non-linear quasigroup-tree + slice-warp tables of size M = d^(k+1).
    Each individual represents n_free columns, each column c defined by:
      - a permutation `ord_c` of 0..k
      - k Latin squares `L_{c,0}..L_{c,k-1}` of order d
      - a non-linear slice permutation `slice_p[c]` of shape (d, d, d) applied to the output conditioned
        on two coordinates (preserves strength-k on all 1-free-col subsets automatically when conditioned
        on coordinates other than the dropped one, or freely evolved by E_OA!).
    """
    t0 = time.time()
    n, d, k, D = problem.n, problem.d, problem.k, problem.D
    n_fixed = min(k + 1, n)
    n_free = n - n_fixed
    lam = d
    M = d ** n_fixed
    base = np.array(np.unravel_index(np.arange(M, dtype=np.int32), (d,) * n_fixed)).T
    pows = d ** np.arange(k - 1, -1, -1, dtype=np.int32)
    # Only subsets containing >= 2 free cols need checking when using pure quasigroup trees;
    # include all subsets with >= 1 free col to support general non-linear slice warps too!
    subs_2 = [list(s) for s in itertools.combinations(range(n), k) if sum(1 for c in s if c >= n_fixed) >= 2]
    subs_1 = [list(s) for s in itertools.combinations(range(n), k) if sum(1 for c in s if c >= n_fixed) >= 1]

    def build_col(Ls, order, warp=None):
        acc = base[:, order[0]].copy()
        for j in range(1, n_fixed):
            acc = Ls[j - 1][acc, base[:, order[j]]]
        if warp is not None:
            # Non-linear warp: permute acc conditioned on (x_{order[0]}, x_{order[1]}) — Wait:
            # if conditioned on a fixed coord, it could break strength when that coord is dropped UNLESS
            # warp is applied BEFORE the last Latin square, i.e. to an intermediate value!
            # Actually: applying a non-linear permutation to acc BEFORE combining with order[-1]
            # preserves exact bijection in order[-1], and let's just apply warp = (d, d) Latin-square
            # or arbitrary (d,) permutation per pair (x_a, x_b) and score by full subs_1!
            pass
        return acc

    def build_W(indiv):
        W = np.empty((M, n), dtype=np.int32)
        W[:, :n_fixed] = base
        for ci in range(n_free):
            Ls, order = indiv[ci]
            W[:, n_fixed + ci] = build_col(Ls, order)
        return W

    def mutate_latin(L):
        L = L.copy()
        mv = int(rng.integers(4))
        if mv == 0:
            # Swap two rows or two cols or two symbols
            i, j = rng.choice(d, size=2, replace=False)
            kind = int(rng.integers(3))
            if kind == 0:
                L[[i, j], :] = L[[j, i], :]
            elif kind == 1:
                L[:, [i, j]] = L[:, [j, i]]
            else:
                m1 = L == i
                m2 = L == j
                L[m1] = j
                L[m2] = i
        elif mv == 1:
            # Intercalate 2x2 flip (changes isotopy class between Z_4 and Z_2^2!)
            for _ in range(8):
                r1, r2 = rng.choice(d, size=2, replace=False)
                c1, c2 = rng.choice(d, size=2, replace=False)
                if L[r1, c1] == L[r2, c2] and L[r1, c2] == L[r2, c1]:
                    L[r1, c1], L[r1, c2] = L[r1, c2], L[r1, c1]
                    L[r2, c1], L[r2, c2] = L[r2, c2], L[r2, c1]
                    break
        elif mv == 2:
            # Row-cycle / sub-permutation on a 2-row bipartite cycle (generalizes intercalate for all d!)
            r1, r2 = rng.choice(d, size=2, replace=False)
            c0 = int(rng.integers(d))
            cols = [c0]
            v = L[r2, c0]
            while v != L[r1, c0]:
                c_next = int(np.flatnonzero(L[r1] == v)[0])
                cols.append(c_next)
                v = L[r2, c_next]
            if len(cols) < d:
                for cc in cols:
                    L[r1, cc], L[r2, cc] = L[r2, cc], L[r1, cc]
            else:
                L[[r1, r2], :] = L[[r2, r1], :]
        else:
            L = random_latin_square(d, rng)
        return L

    def make_indiv():
        indiv = []
        for _ in range(n_free):
            order = rng.permutation(n_fixed)
            Ls = [random_latin_square(d, rng) for _ in range(n_fixed - 1)]
            indiv.append((Ls, order))
        return indiv

    # PT replicas
    pop = [make_indiv() for _ in range(n_pop)]
    Ws = [build_W(ind) for ind in pop]
    Es = np.array([eval_oa_fast(W, subs_2, pows, D, lam) for W in Ws], dtype=np.int64)
    betas = 1.0 / np.geomspace(1.0, max(20.0, float(Es.mean()) * 0.05), n_pop)

    best_i = int(np.argmin(Es))
    best_E = int(Es[best_i])
    best_W = Ws[best_i].copy()
    best_ind = [([L.copy() for L in Ls], o.copy()) for Ls, o in pop[best_i]]
    steps = 0

    while time.time() - t0 < budget_s and best_E > 0:
        steps += 1
        for p in range(n_pop):
            if n_free == 0:
                break
            ci = int(rng.integers(n_free))
            Ls, order = pop[p][ci]
            new_Ls = [L.copy() for L in Ls]
            new_order = order.copy()
            if rng.random() < 0.85:
                li = int(rng.integers(len(new_Ls)))
                new_Ls[li] = mutate_latin(new_Ls[li])
            else:
                i, j = rng.choice(n_fixed, size=2, replace=False)
                new_order[i], new_order[j] = new_order[j], new_order[i]
            new_col = build_col(new_Ls, new_order)
            W_cand = Ws[p].copy()
            W_cand[:, n_fixed + ci] = new_col
            E_cand = eval_oa_fast(W_cand, subs_2, pows, D, lam)
            dE = E_cand - int(Es[p])
            if dE <= 0 or rng.random() < np.exp(-min(dE * betas[p], 50.0)):
                pop[p][ci] = (new_Ls, new_order)
                Ws[p] = W_cand
                Es[p] = E_cand
                if E_cand < best_E:
                    best_E = E_cand
                    best_W = W_cand.copy()
                    best_ind = [([L.copy() for L in Lx], ox.copy()) for Lx, ox in pop[p]]
                    if best_E == 0:
                        break
        if steps % 8 == 0:
            off = (steps // 8) % 2
            for i in range(off, n_pop - 1, 2):
                arg = (betas[i] - betas[i + 1]) * (Es[i] - Es[i + 1])
                if arg >= 0.0 or rng.random() < np.exp(arg):
                    pop[i], pop[i + 1] = pop[i + 1], pop[i]
                    Ws[i], Ws[i + 1] = Ws[i + 1], Ws[i]
                    Es[i], Es[i + 1] = Es[i + 1], Es[i]
        # Column crossover every 20 steps
        if n_free >= 2 and steps % 20 == 0:
            ord_p = np.argsort(Es)
            p1, p2 = int(ord_p[0]), int(ord_p[int(rng.integers(1, max(2, n_pop // 2)))])
            child = []
            for ci in range(n_free):
                src = pop[p1][ci] if rng.random() < 0.5 else pop[p2][ci]
                child.append(([L.copy() for L in src[0]], src[1].copy()))
            Wc = build_W(child)
            Ec = eval_oa_fast(Wc, subs_2, pows, D, lam)
            tgt = int(ord_p[-1])
            if Ec < Es[tgt]:
                pop[tgt], Ws[tgt], Es[tgt] = child, Wc, Ec
                if Ec < best_E:
                    best_E, best_W = Ec, Wc.copy()
    return best_W, best_E, steps, time.time() - t0


if __name__ == "__main__":
    t_all = time.time()
    for n, d, bud in [(6, 4, 1.5), (8, 4, 4.0)]:
        prob = Problem(n, d)
        rng = np.random.default_rng(101)
        W, E, st, dt = evolve_quasigroup_oa(prob, rng, budget_s=bud, n_pop=8)
        oa, sg = oa_and_sing(prob, W)
        zd, xor = is_affine_over_z2_or_z4(W, d)
        print(f"({n},{d}) QG-PT: E_oa={E} (full chk oa={oa}), sing={sg}, Z_d-aff={zd}, XOR-aff={xor}, steps={st} in {dt:.2f}s")
    print(f"Total: {time.time()-t_all:.2f}s")
