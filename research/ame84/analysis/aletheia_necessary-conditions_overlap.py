"""Aletheia necessary-conditions, part 2: product-overlap ("heavy amplitude") bound and support bound.

Theorem 2 (draft_1.md).  For a state whose t-party marginals (t = floor(n/2)) are all maximally mixed and any
product vector phi = phi_1 (x) ... (x) phi_n, let N = sum_i |phi_i><phi_i| (acting on site i).  Then
|<phi|psi>|^2 <= E_psi[f(N)] for every polynomial f of degree <= t with f(k) >= 0 (k < n), f(n) >= 1, and
E_psi[C(N, j)] = C(n, j) d^{-j} for j <= t.  The best such bound is the LP value L(n, t, d) computed EXACTLY here
(basis enumeration over Fractions + exact dual polynomial certificate).
  (A) exact LP values / certificates: AME(8,4) (L = 7/2560), sub-marginals |K| = 5..8 of AME(8,4),
      3-uniform 7-ququart code states ((7,4,4))_4, and a table for small (n, d);
  (B) equality case |supp| = 512: integer agreement-count vectors of an unweighted index-2 OA(512,8,4,4) (consistency);
  (C) numerical sanity on explicit AME states (max product overlap <= L, support bound) for (4,3), (4,4), (5,2),
      (6,2), (6,4).
Run: py analysis\\aletheia_necessary-conditions_overlap.py  (output saved next to it as .out)
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction as Fr
from math import comb

import numpy as np

sys.path.insert(0, ".")


# ----------------------------------------------------------------------------- exact LP by basis enumeration
def solve_exact(A, b):
    """Solve square system A x = b over Q; return None if singular."""
    n = len(A)
    M = [list(map(Fr, row)) + [Fr(bi)] for row, bi in zip(A, b)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def point_lp(k, t, d):
    """max r_k  s.t.  sum_i C(i,j) r_i = C(k,j) d^-j  (j = 0..t),  r_i >= 0  (i = 0..k).  Exact."""
    rows = [[comb(i, j) for i in range(k + 1)] for j in range(t + 1)]
    rhs = [Fr(comb(k, j), d ** j) for j in range(t + 1)]
    best_val, cands = None, []
    for B in itertools.combinations(range(k + 1), t + 1):
        A = [[rows[j][i] for i in B] for j in range(t + 1)]
        x = solve_exact(A, rhs)
        if x is None or any(v < 0 for v in x):
            continue
        r = [Fr(0)] * (k + 1)
        for i, v in zip(B, x):
            r[i] = v
        if best_val is None or r[k] > best_val:
            best_val, cands = r[k], [(r, B)]
        elif r[k] == best_val:
            cands.append((r, B))
    # dual: y with sum_j y_j C(i,j) = [i == k] for i in B  -> polynomial f(i) = sum_j y_j C(i,j);
    # among optimal (possibly degenerate) bases pick one whose dual is feasible (exists by LP duality).
    for r, B in cands:
        AT = [[comb(i, j) for j in range(t + 1)] for i in B]
        y = solve_exact(AT, [Fr(int(i == k)) for i in B])
        if y is None:
            continue
        f = [sum(y[j] * comb(i, j) for j in range(t + 1)) for i in range(k + 1)]
        dual_ok = all(f[i] >= 0 for i in range(k)) and f[k] >= 1
        dual_val = sum(y[j] * rhs[j] for j in range(t + 1))
        if dual_ok and dual_val == r[k]:
            return r[k], r, y, f
    raise AssertionError(("no dual certificate", k, t, d))


def fmt(fr):
    return f"{fr} (= {float(fr):.6g})"


def part_A():
    print("(A) exact LP values L(k, t, d) = max_{product phi} <phi|rho_K|phi> bound, |K| = k, t-marginals I/d^t")
    L, r, y, f = point_lp(8, 4, 4)
    print(f"  AME(8,4): L = {fmt(L)};  d^-4 = 1/256 = {1/256:.6g};  ratio L*256 = {L * 256}")
    print(f"    primal optimum (agreement-count distribution) r_0..r_8 = {[str(v) for v in r]}")
    print(f"    dual polynomial f(N) = sum_j y_j C(N,j), y = {[str(v) for v in y]}")
    print(f"    f(0..8) = {[str(v) for v in f]}")
    # closed form check: f(N) = N(N-1)(N-3)(N-4)/1120
    assert all(f[N] == Fr(N * (N - 1) * (N - 3) * (N - 4), 1120) for N in range(9))
    Ef = sum(Fr(comb(8, j), 4 ** j) * y[j] for j in range(5))
    falling = [Fr(1)]
    for j in range(1, 5):
        falling.append(falling[-1] * (8 - j + 1) / 4)
    print(f"    closed form f(N) = N(N-1)(N-3)(N-4)/1120 verified; E[N^(2)], E[N^(3)], E[N^(4)] = "
          f"{falling[2]}, {falling[3]}, {falling[4]};  E f(N) = (E N^(4) - 2 E N^(3) + 2 E N^(2))/1120 = "
          f"{(falling[4] - 2 * falling[3] + 2 * falling[2]) / 1120} = {Ef}")
    assert (falling[4] - 2 * falling[3] + 2 * falling[2]) / 1120 == Ef == Fr(7, 2560)
    print("  Sub-marginals of AME(8,4) (rho_K, |K| = k; trivial bound 1/256 from any 4-subset):")
    out = {}
    for k in range(4, 9):
        Lk, rk, yk, fk = point_lp(k, 4, 4)
        out[k] = Lk
        print(f"    k={k}: L = {fmt(Lk)}  (x256 = {Lk * 256});  f(0..k) = {[str(v) for v in fk]}")
    print(f"  ((7,4,4))_4 code projector Pi = 4 rho_[7]:  <phi|Pi|phi> <= 4 L_7 = {fmt(4 * out[7])} "
          f"(trivial 4/256 = {Fr(4, 256)})")
    L73, *_ = point_lp(7, 3, 4)
    print(f"  any single 3-uniform 7-ququart state (each code state): L(7,3,4) = {fmt(L73)} (trivial 1/64)")
    # sharpness for mixed states: weight-symmetric classical distribution realising the LP optimum
    qw = [r[8 - w] / (comb(8, w) * 3 ** w) for w in range(9)]  # p(x) = qw[wt(x)]
    marg = [sum(comb(4, u) * 3 ** u * qw[wv + u] for u in range(5)) for wv in range(5)]
    tot = sum(comb(8, w) * 3 ** w * qw[w] for w in range(9))
    print(f"  mixed-state sharpness: p(x) = r_(8-wt x)/(C(8,wt x) 3^wt x) on Z_4^8 has total mass {tot}, "
          f"4-marginal P(X_T = v) by wt(v)=0..4: {[str(m) for m in marg]}, p(0) = {qw[0]}")
    assert tot == 1 and all(m == Fr(1, 256) for m in marg) and qw[0] == Fr(7, 2560)
    print("    => the diagonal state sum_x p(x)|x><x| has every 4-marginal = I/256 and <0..0|rho|0..0> = 7/2560:"
          " the bound is exact for mixed states")
    print("  Table for small AME(n,d) (t = floor(n/2)); 'rows>=' = ceil(d^-t / L) support points per flattening row:")
    for n, d in [(4, 2), (4, 3), (4, 4), (4, 6), (5, 2), (5, 3), (6, 2), (6, 3), (6, 4), (6, 5), (7, 2), (7, 3), (7, 4),
                 (8, 2), (8, 3), (8, 4), (8, 5), (8, 7), (9, 4), (10, 4)]:
        t = n // 2
        Ln, *_ = point_lp(n, t, d)
        rows = -(-Fr(1, d ** t) // Ln)
        print(f"    ({n},{d}): L = {str(Ln):>14} = {float(Ln):.6g}, L*d^t = {float(Ln * d ** t):.4f}, rows>= {rows}, "
              f"|supp| >= {rows * d ** t} (minimal support d^t = {d ** t})")
    return L


# ----------------------------------------------------------------------------- numerical sanity
def max_product_overlap(psi, restarts, rng, iters=200):
    n = psi.ndim
    best = 0.0
    for _ in range(restarts):
        phis = [rng.normal(size=s) + 1j * rng.normal(size=s) for s in psi.shape]
        phis = [p / np.linalg.norm(p) for p in phis]
        val = 0.0
        for _ in range(iters):
            for i in range(n):
                T = psi
                for j in reversed(range(n)):
                    if j != i:
                        T = np.tensordot(T, phis[j].conj(), axes=([j], [0]))
                v = T.conj()  # <phi|psi> = <phi_i| T ; maximise -> phi_i ∝ T
                phis[i] = T / np.linalg.norm(T)
            ov = psi
            for j in reversed(range(n)):
                ov = np.tensordot(ov, phis[j].conj(), axes=([j], [0]))
            new = abs(complex(ov)) ** 2
            if new - val < 1e-13:
                val = new
                break
            val = new
        best = max(best, val)
    return best


def max_err(psi):
    n, d = psi.ndim, psi.shape[0]
    m = n // 2
    w = 0.0
    for S in itertools.combinations(range(n), m):
        Sc = [i for i in range(n) if i not in S]
        M = psi.transpose(list(S) + Sc).reshape(d ** m, -1)
        w = max(w, np.abs(d ** m * M @ M.conj().T - np.eye(d ** m)).max())
    return w


def graph_state(adj, n):
    psi = np.zeros(2 ** n, complex)
    for x in range(2 ** n):
        bits = [(x >> (n - 1 - k)) & 1 for k in range(n)]
        psi[x] = (-1) ** sum(bits[a] * bits[b] for a, b in adj)
    return (psi / np.linalg.norm(psi)).reshape((2,) * n)


def states():
    F4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    s = {}
    p = np.zeros((3,) * 4, complex)
    for i in range(3):
        for j in range(3):
            p[i, j, (i + j) % 3, (i + 2 * j) % 3] = 1
    s["AME(4,3) OA"] = p / np.linalg.norm(p)
    p = np.zeros((4,) * 4, complex)
    for i in range(4):
        for j in range(4):
            p[i, j, i ^ j, i ^ F4[2][j]] = 1
    s["AME(4,4) OA"] = p / np.linalg.norm(p)
    s["AME(5,2) C5 graph"] = graph_state([(i, (i + 1) % 5) for i in range(5)], 5)
    adj62 = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4)]
    s["AME(6,2) graph"] = graph_state(adj62, 6)
    from analysis.lib import hexacode_state  # noqa: E402
    s["AME(6,4) hexacode"] = np.asarray(hexacode_state()[0], complex).reshape((4,) * 6)
    s["AME(6,4) hexacode"] /= np.linalg.norm(s["AME(6,4) hexacode"])
    return s, adj62


def part_C():
    print("\n(C) numerical sanity on explicit AME states: max product overlap (alternating maximisation) <= L")
    rng = np.random.default_rng(7)
    S, adj62 = states()
    for name, psi in S.items():
        n, d = psi.ndim, psi.shape[0]
        assert max_err(psi) < 1e-10, name
        L, *_ = point_lp(n, n // 2, d)
        mo = max_product_overlap(psi, restarts=60 if d ** n <= 1024 else 15, rng=rng)
        print(f"    {name:20s} max_err {max_err(psi):.1e}  best overlap found {mo:.6f}  L = {float(L):.6f}  "
              f"d^-t = {d ** -(n // 2):.6f}  {'OK' if mo <= float(L) + 1e-9 else 'VIOLATION'}")
        assert mo <= float(L) + 1e-9
    # support of the AME(6,2) graph state after Hadamards on every subset of qubits: bound says >= 16
    H = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
    psi = S["AME(6,2) graph"]
    sup = []
    for mask in range(64):
        p = psi
        for q in range(6):
            if (mask >> q) & 1:
                p = np.moveaxis(np.tensordot(H, p, axes=([1], [q])), 0, q)
        sup.append(int((np.abs(p) > 1e-9).sum()))
    print(f"    AME(6,2) graph state, Hadamard on all 64 qubit subsets: min |supp| = {min(sup)} "
          f"(Theorem-2-type bound for (6,2): >= 16; Bernal: > 8); support-size histogram {sorted(set(sup))}")
    assert min(sup) >= 16


def index2_pointwise():
    """Agreement counts n_k (k = 0..7, n_8 = 1) from a point of an unweighted OA(512,8,4,4): integer solutions of
    sum_k C(k,j) n_k = 2*4^(4-j)*C(8,j), j = 0..4.  Only a consistency check (gap 4 in draft_1.md)."""
    rhs = [2 * 4 ** (4 - j) * comb(8, j) - comb(8, j) for j in range(5)]
    sols = []
    for n7 in range(3):
        for n6 in range(5):
            for n5 in range(15):
                n4 = 70 - 35 * n7 - 15 * n6 - 5 * n5
                n3 = rhs[3] - (4 * n4 + 10 * n5 + 20 * n6 + 35 * n7)
                n2 = rhs[2] - (3 * n3 + 6 * n4 + 10 * n5 + 15 * n6 + 21 * n7)
                n1 = rhs[1] - (2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7)
                n0 = rhs[0] - (n1 + n2 + n3 + n4 + n5 + n6 + n7)
                v = (n0, n1, n2, n3, n4, n5, n6, n7)
                if min(v) >= 0:
                    sols.append(v)
    print(f"\n(B) equality case |supp| = 512 (unweighted index-2 OA): {len(sols)} nonnegative integer agreement-count "
          f"vectors (n_0..n_7); e.g. {sols[0]} (the r3 MacWilliams distribution 41,176,112,112,70)")
    return sols


if __name__ == "__main__":
    part_A()
    index2_pointwise()
    part_C()
    print("\nALL CHECKS PASSED")
