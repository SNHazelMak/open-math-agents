"""r6s3 (round 6, non-existence; extends r5s4): 3-copy Gram positivity in the cubic state-polynomial SDP.

Adds to r5s4's cubic state-polynomial SDP (T, W, P3, C3, MacWilliams, qubit shadow):
  (K30) 3-copy Gram matrix of { (P_u (x) P_v (x) P_{u+v}) |psi>^{(x)3} } >= 0
  (K21) conjugate 3-copy Gram matrix of { (P_u (x) P_v (x) P_{u+v}^T) (|psi> (x) |psi> (x) |psi*>) } >= 0

Both matrices, after twirling over Paulis x Sp(2m,2)^n x S_n x complex conjugation (killing odd omega_5),
lie in Sym^n(A_m), where the per-site *-algebra A_m has dimension 5 (m=1) or 6 (m=2), is non-commutative,
and admits an exact real Wedderburn *-isomorphism:
  A_1 ~= M_2(R) (+) R,        A_2 ~= M_2(R) (+) R (+) R,
with E_0..E_4 symmetric and E_5 skew-symmetric. Every Sym^n block det(B)^j Sym^{n1-2j}(B) prod L_i^{n_i}
projected onto even omega_5 is real symmetric of size <= n+1.

Facial reduction (eliminating Ae v = be via v = v0 + N w and projecting each PSD block onto its active
range subspace on the affine hull) removes identically-zero and fixed-nullspace blocks, restoring strict
feasibility / numerical stability so both Clarabel and SCS converge cleanly and agree.

Usage:
  py -u analysis/r6s3_sdp3.py selftest
  py -u analysis/r6s3_sdp3.py gate
  py -u analysis/r6s3_sdp3.py ablate n m
"""
from __future__ import annotations

import itertools
import json
import math
import pathlib
import sys
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from analysis.r5s4_sdp import (
    assemble,
    compositions,
    cubic_site_G,
    site_data,
    site_paulis,
    site_pair_type,
)


# ---------------------------------------------------------------- per-site 3-copy algebras
def site_gram3_matrices(m: int, kind: str = "K30"):
    """Explicit q^2 x q^2 per-site basis matrices E_0..E_5 for m qubits."""
    sd = site_data(m)
    P = site_paulis(m)
    q = sd["q"]
    D = 2 ** m
    phi = np.zeros((q, q), complex)
    for a in range(q):
        for b in range(q):
            phi[a, b] = np.trace(P[a] @ P[b] @ P[a ^ b]) / D
    E = [np.zeros((q * q, q * q), complex) for _ in range(6)]
    for u in range(q):
        for v in range(q):
            i1 = u * q + v
            for up in range(q):
                for vp in range(q):
                    i2 = up * q + vp
                    a, b = u ^ up, v ^ vp
                    t = site_pair_type(sd, a, b)
                    if kind == "K30":
                        f3 = phi[u ^ v, up ^ vp]
                    elif kind == "K21":
                        f3 = phi[up ^ vp, u ^ v]
                    else:
                        raise ValueError(kind)
                    E[t][i1, i2] = phi[u, up] * phi[v, vp] * f3 / phi[a, b]
    return E


def gram3_site_reps(m: int, kind: str = "K30"):
    """Exact real Wedderburn *-representations of the per-site 3-copy algebra A_m.
    Returns (B_mats[6 x (2,2)], L_vecs[K x 6])."""
    D = 2 ** m
    if kind == "K30":
        s3 = math.sqrt(3.0)
        B = [
            np.array([[1.0, 0.0], [0.0, 1.0]]),                               # E0
            np.array([[-1.0 - D, 0.0], [0.0, -1.0 + D]]),                     # E1
            np.array([[-1.0 + D / 2, s3 * D / 2], [s3 * D / 2, -1.0 - D / 2]]),   # E2
            np.array([[-1.0 + D / 2, -s3 * D / 2], [-s3 * D / 2, -1.0 - D / 2]]), # E3
            np.array([[-(D * D - 4) / 2, 0.0], [0.0, -(D * D - 4) / 2]]),     # E4
            np.array([[0.0, s3 * D * D / 2], [-s3 * D * D / 2, 0.0]]),        # E5 (skew)
        ]
        Ls = [[1.0, D - 1.0, D - 1.0, D - 1.0, (D - 1.0) * (D - 2.0), 0.0]]
        if m >= 2:
            Ls.append([1.0, -(D + 1.0), -(D + 1.0), -(D + 1.0), (D + 1.0) * (D + 2.0), 0.0])
        return B, Ls
    if kind == "K21":
        if m == 1:
            s3 = math.sqrt(3.0)
            B = [
                np.array([[1.0, 0.0], [0.0, 1.0]]),
                np.array([[0.0, s3], [s3, 2.0]]),
                np.array([[0.0, -s3], [-s3, 2.0]]),
                np.array([[-3.0, 0.0], [0.0, 1.0]]),
                np.array([[0.0, 0.0], [0.0, 0.0]]),
                np.array([[0.0, 2.0 * s3], [-2.0 * s3, 0.0]]),
            ]
            Ls = [[1.0, -1.0, -1.0, 1.0, 0.0, 0.0]]
            return B, Ls
        if m == 2:
            s15 = math.sqrt(15.0)
            B = [
                np.array([[1.0, 0.0], [0.0, 1.0]]),
                np.array([[5.0, 2.0 * s15], [2.0 * s15, 9.0]]),
                np.array([[5.0, -2.0 * s15], [-2.0 * s15, 9.0]]),
                np.array([[-5.0, 0.0], [0.0, 3.0]]),
                np.array([[-30.0, 0.0], [0.0, 18.0]]),
                np.array([[0.0, 8.0 * s15], [-8.0 * s15, 0.0]]),
            ]
            Ls = [
                [1.0, -1.0, -1.0, 3.0, -2.0, 0.0],
                [1.0, -1.0, -1.0, -5.0, 6.0, 0.0],
            ]
            return B, Ls
    raise ValueError(f"Unsupported (m={m}, kind={kind})")


# ---------------------------------------------------------------- fast vectorized Sym^n blocks
_MON_CACHE: dict[int, tuple] = {}


def _monomial_tables(n: int):
    if n not in _MON_CACHE:
        mons = [list(compositions(d, 6)) for d in range(n + 1)]
        midx = [{om: i for i, om in enumerate(ms)} for ms in mons]
        shift = []
        for d in range(n):
            sd_t = []
            for t in range(6):
                arr = np.empty(len(mons[d]), dtype=np.int64)
                for i, om in enumerate(mons[d]):
                    arr[i] = midx[d + 1][om[:t] + (om[t] + 1,) + om[t + 1:]]
                sd_t.append(arr)
            shift.append(sd_t)
        _MON_CACHE[n] = (mons, shift)
    return _MON_CACHE[n]


def build_symn_blocks(n: int, m: int, kind: str, all_oms=None, tau=None, nv: int | None = None):
    """Build Sym^n blocks of the per-site 3-copy algebra.
    If (all_oms, tau, nv) are given, returns list of ((comp, j), kind, C[sz, sz, nv]).
    Otherwise returns list of ((comp, j), sz, coef_dict[om -> mat])."""
    mons, shift = _monomial_tables(n)
    B, Ls_vecs = gram3_site_reps(m, kind)
    to_lin = lambda arr: [(t, float(v)) for t, v in enumerate(arr) if abs(v) > 1e-15]
    al = to_lin([B[t][0, 0] for t in range(6)])
    be = to_lin([B[t][0, 1] for t in range(6)])
    ga = to_lin([B[t][1, 0] for t in range(6)])
    de = to_lin([B[t][1, 1] for t in range(6)])
    Ls = [to_lin(lv) for lv in Ls_vecs]

    def mul_lin(vec, d, coefs):
        out = np.zeros(len(mons[d + 1]), dtype=float)
        for t, c in coefs:
            out[shift[d][t]] += c * vec
        return out

    def mul_det(vec, d):
        return mul_lin(mul_lin(vec, d, al), d + 1, de) - mul_lin(mul_lin(vec, d, be), d + 1, ga)

    project = (all_oms is not None and tau is not None and nv is not None)
    if project:
        P_om = np.zeros((len(mons[n]), nv), dtype=float)
        for i, om in enumerate(mons[n]):
            if om in all_oms and om[5] % 2 == 0:
                t = tau(om)
                if t is not None:
                    P_om[i, t[0]] = t[1]

    K = len(Ls)
    blocks = []
    for comp in compositions(n, K + 1):
        n1, rest = comp[0], comp[1:]
        d_cur = 0
        tail = np.array([1.0])
        for L, ni in zip(Ls, rest):
            for _ in range(ni):
                tail = mul_lin(tail, d_cur, L)
                d_cur += 1
        pre = tail
        d_pre = d_cur
        for j in range(n1 // 2 + 1):
            if j > 0:
                pre = mul_det(pre, d_pre)
                d_pre += 2
            k = n1 - 2 * j
            # A_pow[p] = (al + ga*t)^p * pre, shape (p+1, len(mons[d_pre+p]))
            A_pow = [pre[None, :]]
            for p in range(1, k + 1):
                prev = A_pow[-1]
                d_in = d_pre + p - 1
                nxt = np.zeros((p + 1, len(mons[d_in + 1])))
                for t, c in al:
                    nxt[:-1, shift[d_in][t]] += c * prev
                for t, c in ga:
                    nxt[1:, shift[d_in][t]] += c * prev
                A_pow.append(nxt)
            if project:
                C = np.zeros((k + 1, k + 1, nv))
                for b in range(k + 1):
                    cur = A_pow[k - b]
                    d_in = d_pre + k - b
                    for _ in range(b):
                        nxt = np.zeros((cur.shape[0] + 1, len(mons[d_in + 1])))
                        for t, c in be:
                            nxt[:-1, shift[d_in][t]] += c * cur
                        for t, c in de:
                            nxt[1:, shift[d_in][t]] += c * cur
                        cur = nxt
                        d_in += 1
                    proj = cur @ P_om  # (k+1, nv)
                    for a_idx in range(k + 1):
                        fac = math.sqrt(math.comb(k, b) / math.comb(k, a_idx))
                        C[a_idx, b, :] = proj[a_idx] * fac
                asym = float(np.abs(C - C.transpose(1, 0, 2)).max())
                assert asym <= 1e-8 * max(1.0, float(np.abs(C).max())), f"Asym {asym} on {kind} {(comp, j)}"
                C = 0.5 * (C + C.transpose(1, 0, 2))
                if np.abs(C).max() > 1e-13:
                    blocks.append(((comp, j), kind, C))
            else:
                coef = {}
                for b in range(k + 1):
                    cur = A_pow[k - b]
                    d_in = d_pre + k - b
                    for _ in range(b):
                        nxt = np.zeros((cur.shape[0] + 1, len(mons[d_in + 1])))
                        for t, c in be:
                            nxt[:-1, shift[d_in][t]] += c * cur
                        for t, c in de:
                            nxt[1:, shift[d_in][t]] += c * cur
                        cur = nxt
                        d_in += 1
                    for a_idx in range(k + 1):
                        fac = math.sqrt(math.comb(k, b) / math.comb(k, a_idx))
                        row = cur[a_idx] * fac
                        nz = np.flatnonzero(np.abs(row) > 1e-12)
                        for idx_m in nz:
                            om = mons[n][idx_m]
                            coef.setdefault(om, np.zeros((k + 1, k + 1)))[a_idx, b] += row[idx_m]
                blocks.append(((comp, j), k + 1, coef))
    return blocks


# ---------------------------------------------------------------- exact monomial C3 & rational hull
def exact_C3_matrix(P):
    """Exact cubic MacWilliams (C3) linear constraints via monomial expansion of
    prod_t (sum_pi p_pi Gs[pi, t])^{o_t}, avoiding random-point Vandermonde sampling."""
    n, sd, nv = P["n"], P["sd"], P["nv"]
    all_oms, tau = P["all_oms"], P["tau"]
    perms, Gs = cubic_site_G(sd)
    assert np.max(np.abs(Gs.imag)) < 1e-13
    Gr = Gs.real
    mons, shift = _monomial_tables(n)
    comp = {pi: i for i, pi in enumerate(perms)}
    midx_n = {om: i for i, om in enumerate(mons[n])}
    nmon = len(mons[n])
    lin_t = [[(pi, Gr[pi, t]) for pi in range(6) if abs(Gr[pi, t]) > 1e-14] for t in range(6)]

    def mul_lin(vec, d, coefs):
        out = np.zeros(len(mons[d + 1]), float)
        for pi, c in coefs:
            out[shift[d][pi]] += c * vec
        return out

    poly_cache = {(0, 0, 0, 0, 0, 0): np.array([1.0])}

    def get_poly(o):
        if o in poly_cache:
            return poly_cache[o]
        for t in range(6):
            if o[t] > 0:
                prev = o[:t] + (o[t] - 1,) + o[t + 1:]
                p = mul_lin(get_poly(prev), sum(prev), lin_t[t])
                poly_cache[o] = p
                return p

    M_poly = np.zeros((nmon, nv), float)
    for o in sorted(all_oms):
        if o[5] % 2 == 0:
            t = tau(o)
            if t is not None:
                mult = math.factorial(n) / math.prod(math.factorial(x) for x in o)
                M_poly[:, t[0]] += mult * t[1] * get_poly(o)

    rows = []
    for sg in ((1, 0, 2), (1, 2, 0)):
        perm_idx = [comp[tuple(sg[pi[t]] for t in range(3))] for pi in perms]
        inv_map = np.empty(nmon, dtype=np.int64)
        for idx_a, alpha in enumerate(mons[n]):
            beta = [0] * 6
            for i in range(6):
                beta[perm_idx[i]] = alpha[i]
            inv_map[midx_n[tuple(beta)]] = idx_a
        rows.append(M_poly - M_poly[inv_map])
    return np.vstack(rows)


def exact_rational_hull(n: int, m: int):
    """Exact Fraction RREF of MacWilliams + P3 + C3 on the AME affine hull (A_1..A_k=0, y(w<=k)=0).
    Returns dict with keep_cols, nc, rank, nw, inconsistent, u0_q, Nu_q, free_cols, n_rows, P."""
    from fractions import Fraction
    import scipy.linalg
    from analysis.r5s4_sdp import cubic_site_G, krawtchouk, omega_size

    P = assemble(n, m, mode="lam", use_C3=False)
    sd, nv, k, N, q, Osz = P["sd"], P["nv"], P["k"], m * n, P["sd"]["q"], P["Osz"]
    perms, Gs_f = cubic_site_G(sd)
    denom = (2 ** m) ** 3
    Gs_q = [[Fraction(int(round(Gs_f[ip, t].real * denom)), denom) for t in range(6)] for ip in range(6)]
    for ip in range(6):
        for t in range(6):
            assert abs(float(Gs_q[ip][t]) - Gs_f[ip, t].real) < 1e-14

    keep_cols = [0] + list(range(k + 1, nv))
    col_map = {c: i for i, c in enumerate(keep_cols)}
    nc = len(keep_cols)

    rows = []
    r = [Fraction(0)] * nc
    r[0] = Fraction(1)
    rows.append((r, Fraction(1)))
    for b in range(n + 1):
        r = [Fraction(0)] * nc
        for a in range(n + 1):
            if a in col_map:
                val = Fraction(krawtchouk(n, q, b, a) * Osz[a])
                if a == b:
                    val -= Fraction((2 ** N) * Osz[b])
                r[col_map[a]] = val
        rows.append((r, Fraction(0)))
    for a in range(k + 1, n + 1):
        r = [Fraction(0)] * nc
        for o in P["all_oms"]:
            if n - o[0] - o[2] != a or o[5] % 2:
                continue
            t = P["tau"](o)
            if t is None or t[0] not in col_map:
                continue
            r[col_map[t[0]]] += Fraction(omega_size(o, n, sd))
        r[col_map[a]] -= Fraction((2 ** N) * Osz[a])
        rows.append((r, Fraction(0)))

    mons, shift = _monomial_tables(n)
    comp = {pi: i for i, pi in enumerate(perms)}
    midx_n = {om: i for i, om in enumerate(mons[n])}
    nmon = len(mons[n])
    lin_t = [[(pi, Gs_q[pi][t]) for pi in range(6) if Gs_q[pi][t] != 0] for t in range(6)]

    def mul_lin(vec, d, coefs):
        out = [Fraction(0)] * len(mons[d + 1])
        for pi, c in coefs:
            sh = shift[d][pi]
            for idx_v, val in enumerate(vec):
                if val != 0:
                    out[sh[idx_v]] += c * val
        return out

    poly_cache = {(0, 0, 0, 0, 0, 0): [Fraction(1)]}

    def get_poly(o):
        if o in poly_cache:
            return poly_cache[o]
        for t in range(6):
            if o[t] > 0:
                prev = o[:t] + (o[t] - 1,) + o[t + 1:]
                p = mul_lin(get_poly(prev), sum(prev), lin_t[t])
                poly_cache[o] = p
                return p

    M_poly = [[Fraction(0)] * nc for _ in range(nmon)]
    for o in sorted(P["all_oms"]):
        if o[5] % 2 == 0:
            t = P["tau"](o)
            if t is not None and t[0] in col_map:
                ci = col_map[t[0]]
                mult = Fraction(math.factorial(n) // math.prod(math.factorial(x) for x in o))
                p = get_poly(o)
                for im in range(nmon):
                    if p[im] != 0:
                        M_poly[im][ci] += mult * p[im]

    for sg in ((1, 0, 2), (1, 2, 0)):
        perm_idx = [comp[tuple(sg[pi[t]] for t in range(3))] for pi in perms]
        inv_map = [0] * nmon
        for idx_a, alpha in enumerate(mons[n]):
            beta = [0] * 6
            for i in range(6):
                beta[perm_idx[i]] = alpha[i]
            inv_map[midx_n[tuple(beta)]] = idx_a
        for im in range(nmon):
            diff = [M_poly[im][c] - M_poly[inv_map[im]][c] for c in range(nc)]
            if any(x != 0 for x in diff):
                rows.append((diff, Fraction(0)))

    # Select pivot rows via float QR (for speed on large n) then exact RREF and check ALL rows
    if len(rows) > nc + 10:
        A_fl = np.array([[float(x) for x in r] for r, _ in rows])
        rn = np.abs(A_fl).max(1)
        rn[rn == 0] = 1.0
        A_fl /= rn[:, None]
        _, _, piv_r = scipy.linalg.qr(A_fl.T, pivoting=True)
        # Always include row 0 (z_0 = 1) plus top nc+8 linearly independent rows
        chosen = [0] + [int(i) for i in piv_r[: nc + 8] if int(i) != 0]
        sel_rows = [rows[i] for i in chosen]
    else:
        sel_rows = rows

    M = [r + [b] for r, b in sel_rows]
    nrows = len(M)
    piv_cols = []
    row_i = 0
    for col in range(nc):
        piv = None
        for r_idx in range(row_i, nrows):
            if M[r_idx][col] != 0:
                piv = r_idx
                break
        if piv is None:
            continue
        M[row_i], M[piv] = M[piv], M[row_i]
        pv = M[row_i][col]
        M[row_i] = [x / pv for x in M[row_i]]
        for r_idx in range(nrows):
            if r_idx != row_i and M[r_idx][col] != 0:
                fac = M[r_idx][col]
                M[r_idx] = [M[r_idx][j] - fac * M[row_i][j] for j in range(nc + 1)]
        piv_cols.append(col)
        row_i += 1
    inconsistent = any(M[r_idx][nc] != 0 for r_idx in range(row_i, nrows))
    free_cols = [c for c in range(nc) if c not in piv_cols]
    u0_q, Nu_q = None, None
    if not inconsistent:
        u0_q = [Fraction(0)] * nc
        for r_idx, pc in enumerate(piv_cols):
            u0_q[pc] = M[r_idx][nc]
        Nu_q = []
        for fc in free_cols:
            vec = [Fraction(0)] * nc
            vec[fc] = Fraction(1)
            for r_idx, pc in enumerate(piv_cols):
                vec[pc] = -M[r_idx][fc]
            Nu_q.append(vec)
        # Verify EVERY row in the full exact system!
        for r, b in rows:
            if sum(a * x for a, x in zip(r, u0_q)) != b:
                inconsistent = True
                break
            if any(sum(a * x for a, x in zip(r, vq)) != 0 for vq in Nu_q):
                # Rare: a non-selected row wasn't in the span of sel_rows; re-run full RREF
                raise RuntimeError("Selected rows did not span full system; increase selection.")
    return dict(
        P=P,
        keep_cols=keep_cols,
        nc=nc,
        rank=len(piv_cols),
        nw=len(free_cols),
        inconsistent=inconsistent,
        u0_q=u0_q,
        Nu_q=Nu_q,
        free_cols=free_cols,
        n_rows=len(rows),
        rows=rows,
    )


# ---------------------------------------------------------------- exact facial-reduced solver
def build_reduced_sdp(
    P,
    extra_blocks=(),
    use_exact_C3: bool = True,
    eq_tol: float = 1e-11,
    blk_tol: float = 1e-8,
):
    """Eliminate linear equalities Ae v = be in natural (z, y) coordinates (v = v0 + N w)
    and project every PSD block onto its exact active range subspace on the affine hull."""
    psd_all = list(P["psd"]) + list(extra_blocks)
    Ae0, be0 = P["eq"]
    G, h = P["ineq"]
    nv, k, n = P["nv"], P["k"], P["n"]
    mode_lam = (P["kf"] > 0)

    keep_cols = ([0] + list(range(k + 1, nv))) if mode_lam else list(range(nv))
    nat_full = np.ones(nv)
    for a in range(n + 1):
        nat_full[a] = P["Osz"][a]
    nat = nat_full[keep_cols]

    Ae_sub = Ae0[:, keep_cols]
    nz_r = np.abs(Ae_sub).max(1) > 1e-15
    Ae_list = [Ae_sub[nz_r]]
    be_list = [be0[nz_r]]
    c3_rk = 0
    if use_exact_C3:
        R = exact_C3_matrix(P)[:, keep_cols]
        rn = np.abs(R).max(1)
        R = R[rn > 1e-13]
        if R.shape[0] > 0:
            Rn = R * nat[None, :]
            cn = np.abs(Rn).max(0)
            cn[cn == 0] = 1.0
            _, S_, Vt = np.linalg.svd(Rn / cn, full_matrices=False)
            c3_rk = int((S_ > S_[0] * eq_tol).sum()) if S_.size else 0
            if c3_rk > 0:
                Ae_list.append((Vt[:c3_rk] * cn) / nat[None, :])
                be_list.append(np.zeros(c3_rk))

    Ae = np.vstack(Ae_list)
    be = np.concatenate(be_list)
    Ae_u = Ae * nat[None, :]
    rs = np.abs(Ae_u).max(1)
    rs[rs == 0] = 1.0
    A2 = Ae_u / rs[:, None]
    b2 = be / rs

    U, s, Vt = np.linalg.svd(A2, full_matrices=True)
    rk = int((s > s[0] * eq_tol).sum()) if s.size else 0
    u0_sub = Vt[:rk].T @ ((U[:, :rk].T @ b2) / s[:rk]) if rk > 0 else np.zeros(len(keep_cols))
    eq_v0_err = float(np.max(np.abs(A2 @ u0_sub - b2))) if len(b2) > 0 else 0.0
    Nu_sub = Vt[rk:].T
    nw = Nu_sub.shape[1]

    if mode_lam and nw > 0:
        y_start = n + 1 - k
        y_scale = float(np.max(np.abs(u0_sub[y_start:]))) if y_start < len(u0_sub) else 1.0
        if y_scale > 1e-20:
            Nu_sub = Nu_sub * y_scale

    v0 = np.zeros(nv)
    v0[keep_cols] = u0_sub * nat
    N = np.zeros((nv, nw))
    if nw > 0:
        N[keep_cols, :] = Nu_sub * nat[:, None]

    v_mag = np.abs(v0) + (np.abs(N).sum(1) if nw > 0 else 0.0)
    red_psd = []
    n_dropped = 0
    n_reduced = 0
    min_kept_ratio = 1.0
    max_drop_ratio = 0.0
    for lab, kd, C in psd_all:
        sz = C.shape[0]
        C0 = np.tensordot(C, v0, axes=([2], [0]))
        CN = np.tensordot(C, N, axes=([2], [0])) if nw > 0 else np.zeros((sz, sz, 0))
        C0 = 0.5 * (C0 + C0.T)
        CN = 0.5 * (CN + CN.transpose(1, 0, 2)) if nw > 0 else CN
        sc_raw = float(np.tensordot(np.abs(C), v_mag, axes=([2], [0])).max())
        ref_blk = float(np.abs(C * nat_full[None, None, :]).max())
        if sc_raw < 1e-12 * max(1.0, ref_blk):
            n_dropped += 1
            continue
        C0s = C0 / sc_raw
        CNs = CN / sc_raw
        slices = []
        n0 = float(np.linalg.norm(C0s, "fro"))
        if n0 > blk_tol:
            slices.append(C0s / n0)
            min_kept_ratio = min(min_kept_ratio, n0)
        else:
            max_drop_ratio = max(max_drop_ratio, n0)
        for j in range(nw):
            nj = float(np.linalg.norm(CNs[:, :, j], "fro"))
            if nj > blk_tol:
                slices.append(CNs[:, :, j] / nj)
                min_kept_ratio = min(min_kept_ratio, nj)
            else:
                max_drop_ratio = max(max_drop_ratio, nj)
        if not slices:
            n_dropped += 1
            continue
        _, sv, Vt_b = np.linalg.svd(np.vstack(slices), full_matrices=False)
        rb = int((sv > sv[0] * blk_tol).sum())
        if rb < sz:
            n_reduced += 1
        Q = Vt_b[:rb].T
        R0 = Q.T @ C0s @ Q
        RN = np.einsum("ia,ijk,jb->abk", Q, CNs, Q) if nw > 0 else np.zeros((rb, rb, 0))
        bnorm = max(float(np.abs(R0).max()), float(np.abs(RN).max()) if nw > 0 else 0.0, 1e-12)
        R0 = 0.5 * (R0 + R0.T) / bnorm
        RN = 0.5 * (RN + RN.transpose(1, 0, 2)) / bnorm if nw > 0 else RN
        red_psd.append((lab, kd, rb, R0, RN))

    if G.shape[0] > 0 and nw > 0:
        Gw = G @ N
        hw = h - G @ v0
        gref = (np.abs(G) @ np.abs(N)).max(1)
        gn = np.abs(Gw).max(1)
        keep = gn > 1e-10 * np.maximum(gref, 1.0)
        const_viol = (
            float(np.max(hw[~keep] / np.maximum(np.abs(h[~keep]) + np.abs(G[~keep]) @ np.abs(v0), 1.0)))
            if np.any(~keep)
            else -1.0
        )
        Gw = Gw[keep] / gn[keep, None]
        hw = hw[keep] / gn[keep]
    else:
        Gw = np.zeros((0, nw))
        hw = np.zeros(0)
        const_viol = float(np.max(h - G @ v0)) if G.shape[0] > 0 else -1.0

    # Rebuild full Ae_full on all nv cols for solution residual audit
    Ae_full = np.zeros((Ae.shape[0], nv))
    Ae_full[:, keep_cols] = Ae
    return dict(
        P=P,
        psd_all=psd_all,
        Ae_full=Ae_full,
        be_full=be,
        v0=v0,
        N=N,
        nw=nw,
        eq_rank=rk,
        c3_rank=c3_rk,
        eq_v0_err=eq_v0_err,
        cond_A=float(s[0] / s[rk - 1]) if rk > 0 else 0.0,
        red_psd=red_psd,
        n_dropped=n_dropped,
        n_reduced=n_reduced,
        min_kept_ratio=min_kept_ratio,
        max_drop_ratio=max_drop_ratio,
        Gw=Gw,
        hw=hw,
        const_viol=const_viol,
        c0=float(v0[1 : k + 1].sum()),
        cw=N[1 : k + 1, :].sum(axis=0) if nw > 0 else np.zeros(0),
    )


def solve_reduced(red, solver: str = "CLARABEL", mode: str = "minA", verbose: bool = False):
    """Solve the facial-reduced SDP.
    mode='minA': minimize sum_{a=1..k} A_a s.t. blocks >= 0.
    mode='lam':  on the AME affine hull (A_1..A_k = 0), maximize strict margin lam s.t. reduced blocks >= lam I."""
    import cvxpy as cp
    import scipy.sparse as sp

    P = red["P"]
    nw = red["nw"]
    k = P["k"]
    v0, N = red["v0"], red["N"]

    if red["eq_v0_err"] > 1e-6:
        return dict(
            n=P["n"],
            m=P["m"],
            k=k,
            mode=mode,
            solver=solver,
            status="linearly_infeasible",
            obj=None,
            lam=None,
            nw=nw,
            eq_v0_err=red["eq_v0_err"],
            nblk_raw=len(red["psd_all"]),
            nblk_red=len(red["red_psd"]),
            solve_s=0.0,
            A=None,
        )

    if nw == 0:
        min_eig = min(float(np.linalg.eigvalsh(R0).min()) for _, _, _, R0, _ in red["red_psd"])
        v_sol = v0
        min_blk_eig_by_kind = {}
        for _, kd, C in red["psd_all"]:
            X = np.tensordot(C, v_sol, axes=([2], [0]))
            X = 0.5 * (X + X.T)
            e = float(np.linalg.eigvalsh(X).min())
            sc_x = max(1e-12, float(np.tensordot(np.abs(C), np.abs(v_sol), axes=([2], [0])).max()))
            rel = e / sc_x
            if kd not in min_blk_eig_by_kind or rel < min_blk_eig_by_kind[kd]:
                min_blk_eig_by_kind[kd] = rel
        return dict(
            n=P["n"],
            m=P["m"],
            k=k,
            mode=mode,
            solver=solver,
            status="determined_feasible" if min_eig >= -1e-7 else "determined_infeasible",
            obj=min_eig if mode == "lam" else float(v0[1 : k + 1].sum()),
            lam=min_eig if mode == "lam" else 0.0,
            nw=0,
            eq_v0_err=red["eq_v0_err"],
            nblk_raw=len(red["psd_all"]),
            nblk_red=len(red["red_psd"]),
            min_blk_rel_eig=min_blk_eig_by_kind,
            solve_s=0.0,
            A=[float(x) for x in v0[: P["n"] + 1]],
        )

    w = cp.Variable(nw)
    lam = cp.Variable()
    cons = []
    if len(red["hw"]) > 0:
        cons.append(red["Gw"] @ w >= red["hw"])
    for lab, kd, rb, R0, RN in red["red_psd"]:
        if rb == 1:
            expr = R0[0, 0] + RN[0, 0, :] @ w
            cons.append(expr >= lam if mode == "lam" else expr >= 0)
        else:
            M = sp.csr_matrix(RN.reshape(rb * rb, nw))
            X = R0 + cp.reshape(M @ w, (rb, rb), order="C")
            cons.append(0.5 * (X + X.T) >> (lam * np.eye(rb) if mode == "lam" else 0))

    obj_sc = 1.0
    if mode == "lam":
        cons.append(lam <= 1.0)
        prob = cp.Problem(cp.Maximize(lam), cons)
    else:
        cons.append(lam == 0)
        obj_sc = max(1.0, float(np.abs(red["cw"]).max()))
        prob = cp.Problem(cp.Minimize((red["c0"] + red["cw"] @ w) / obj_sc), cons)

    t0 = time.time()
    try:
        kw = dict(eps=1e-9, max_iters=50000) if solver == "SCS" else {}
        prob.solve(solver=solver, verbose=verbose, **kw)
    except Exception as e:
        return dict(n=P["n"], m=P["m"], k=k, solver=solver, mode=mode, status="error:" + str(e)[:80])
    dt = time.time() - t0
    obj_val = None if prob.value is None else float(prob.value * obj_sc)

    v_sol = None if w.value is None else (v0 + N @ w.value)
    eq_max_rel = None
    ineq_min = None
    min_blk_eig_by_kind = {}
    A = None
    if v_sol is not None:
        Ae, be = red["Ae_full"], red["be_full"]
        G, h = P["ineq"]
        den = np.abs(Ae) @ np.abs(v_sol) + np.abs(be) + 1e-12
        eq_max_rel = float(np.max(np.abs(Ae @ v_sol - be) / den))
        ineq_min = float(np.min(G @ v_sol - h)) if len(h) > 0 else 0.0
        for _, kd, C in red["psd_all"]:
            X = np.tensordot(C, v_sol, axes=([2], [0]))
            X = 0.5 * (X + X.T)
            e = float(np.linalg.eigvalsh(X).min())
            sc_x = max(1e-12, float(np.tensordot(np.abs(C), np.abs(v_sol), axes=([2], [0])).max()))
            rel = e / sc_x
            if kd not in min_blk_eig_by_kind or rel < min_blk_eig_by_kind[kd]:
                min_blk_eig_by_kind[kd] = rel
        A = [float(x) for x in v_sol[: P["n"] + 1]]

    return dict(
        n=P["n"],
        m=P["m"],
        k=k,
        mode=mode,
        solver=solver,
        status=prob.status,
        obj=obj_val,
        lam=None if lam.value is None else float(lam.value),
        nw=nw,
        nblk_raw=len(red["psd_all"]),
        nblk_red=len(red["red_psd"]),
        n_dropped=red["n_dropped"],
        n_reduced=red["n_reduced"],
        eq_v0_err=red["eq_v0_err"],
        eq_max_rel=eq_max_rel,
        ineq_min=ineq_min,
        min_blk_rel_eig=min_blk_eig_by_kind,
        solve_s=round(dt, 2),
        A=A,
    )


# ---------------------------------------------------------------- self-tests
def explicit_check(n: int, m: int, kind: str = "K30", seed: int = 0) -> bool:
    E = site_gram3_matrices(m, kind)
    q = 4 ** m
    rng = np.random.default_rng(seed)
    vals = {}
    M = np.zeros((q ** (2 * n), q ** (2 * n)), complex)
    for seq in itertools.product(range(6), repeat=n):
        cnt = [0] * 6
        for t in seq:
            cnt[t] += 1
        om = tuple(cnt)
        if om[5] % 2 != 0:
            continue
        if m == 1 and om[4] > 0:
            continue
        if om not in vals:
            vals[om] = rng.normal()
        term = np.array([[1.0]], complex)
        for t in seq:
            term = np.kron(term, E[t])
        M += vals[om] * term
    assert np.linalg.norm(M - M.conj().T) < 1e-10, "Explicit matrix not Hermitian"
    ev = np.sort(np.linalg.eigvalsh(M))
    blocks = build_symn_blocks(n, m, kind)
    bev = []
    max_asym = 0.0
    for _, sz, coef in blocks:
        Bmat = np.zeros((sz, sz))
        for om, C in coef.items():
            if om in vals:
                Bmat += vals[om] * C
        max_asym = max(max_asym, float(np.linalg.norm(Bmat - Bmat.T)))
        bev.extend(np.linalg.eigvalsh(0.5 * (Bmat + Bmat.T)))
    evs = np.array(sorted(set(np.round(ev, 5))))
    bevs = np.array(sorted(set(np.round(bev, 5))))
    ok = len(evs) == len(bevs) and np.allclose(evs, bevs, atol=1e-4)
    print(
        f"explicit {kind} n={n} m={m}: dim={M.shape[0]} max_asym={max_asym:.2e} "
        f"eig_explicit={len(evs)} eig_blocks={len(bevs)} match={ok}",
        flush=True,
    )
    return ok


def fast_pauli_expectations(psi: np.ndarray, n: int, m: int) -> np.ndarray:
    D = 2 ** m
    Ps = np.array(site_paulis(m))
    T = np.outer(psi.conj(), psi).reshape((D,) * n + (D,) * n)
    cur = T.reshape(1, D, D ** (n - 1), D, D ** (n - 1)) if n > 1 else T.reshape(1, D, 1, D, 1)
    for i in range(n):
        rem = D ** (n - 1 - i)
        cur = cur.reshape(-1, D, rem, D, rem)
        cur = np.einsum("xaybz,pab->xpyz", cur, Ps)
        if i < n - 1:
            cur = cur.reshape(-1, D, rem // D, D, rem // D)
    return cur.reshape(-1).real


def soundness_check(n: int, m: int, seed: int = 0) -> bool:
    P = assemble(n, m, mode="minA")
    sd = P["sd"]
    N = m * n
    q = 4 ** m
    D = 2 ** m
    Ps = site_paulis(m)
    phi = np.zeros((q, q), complex)
    ptype = np.zeros((q, q), int)
    for a in range(q):
        for b in range(q):
            phi[a, b] = np.trace(Ps[a] @ Ps[b] @ Ps[a ^ b]) / D
            ptype[a, b] = site_pair_type(sd, a, b)

    rng = np.random.default_rng(seed)
    psi = rng.normal(size=2 ** N) + 1j * rng.normal(size=2 ** N)
    psi /= np.linalg.norm(psi)
    x = fast_pauli_expectations(psi, n, m)
    Q = q ** n
    idx = np.arange(Q, dtype=np.int64)
    digits = np.zeros((Q, n), dtype=np.int64)
    tmp = idx.copy()
    for i in range(n - 1, -1, -1):
        digits[:, i] = tmp % q
        tmp //= q
    wt = (digits != 0).sum(axis=1)
    acc, cnt = {}, {}
    for ui in range(Q):
        ud = digits[ui]
        wd = ud[None, :] ^ digits
        wi = np.zeros(Q, dtype=np.int64)
        for i in range(n):
            wi = wi * q + wd[:, i]
        ph = np.ones(Q, dtype=complex)
        tcnt = np.zeros((Q, 6), dtype=np.int64)
        for i in range(n):
            tp = ptype[ud[i], digits[:, i]]
            ph *= phi[ud[i], digits[:, i]]
            tcnt[np.arange(Q), tp] += 1
        even_mask = (tcnt[:, 5] % 2) == 0
        vals = ph[even_mask].real * x[ui] * x[even_mask] * x[wi[even_mask]]
        tcnt_e = tcnt[even_mask]
        base = n + 1
        codes = np.zeros(len(vals), dtype=np.int64)
        for t in range(6):
            codes = codes * base + tcnt_e[:, t]
        uniq, inv = np.unique(codes, return_inverse=True)
        for c, s_, cn in zip(uniq, np.bincount(inv, weights=vals), np.bincount(inv)):
            om = []
            cc = int(c)
            for _ in range(6):
                om.append(cc % base)
                cc //= base
            om = tuple(reversed(om))
            acc[om] = acc.get(om, 0.0) + float(s_)
            cnt[om] = cnt.get(om, 0) + int(cn)

    vvec = np.zeros(P["nv"])
    for a in range(n + 1):
        vvec[a] = float((x[wt == a] ** 2).sum())
    for o, s_ in acc.items():
        t = P["tau"](o)
        if t is not None and t[0] > n:
            vvec[t[0]] = s_ / cnt[o]

    ok_all = True
    for kd in ("K30", "K21"):
        blks = build_symn_blocks(n, m, kd, P["all_oms"], P["tau"], P["nv"])
        mineig = min(float(np.linalg.eigvalsh(np.tensordot(C, vvec, axes=([2], [0]))).min()) for _, _, C in blks)
        maxeig = max(float(np.linalg.eigvalsh(np.tensordot(C, vvec, axes=([2], [0]))).max()) for _, _, C in blks)
        ok = mineig >= -1e-12 * max(1.0, maxeig)
        ok_all = ok_all and ok
        print(f"soundness {kd} n={n} m={m} seed={seed}: min_eig={mineig:.3e} max_eig={maxeig:.3e} ok={ok}", flush=True)
    return ok_all


def algebra_iso_check(m: int, kind: str = "K30") -> bool:
    """Verify exact *-algebra isomorphism between E_0..E_5 on C^{q^2} and B (+) diag(Ls),
    including E_5 skew-Hermitian and strictly positive irrep multiplicities."""
    E = site_gram3_matrices(m, kind)
    B, Ls = gram3_site_reps(m, kind)
    active = [0, 1, 2, 3, 5] if m == 1 else [0, 1, 2, 3, 4, 5]
    K = len(Ls)
    R = []
    for t in range(6):
        M = np.zeros((2 + K, 2 + K))
        M[:2, :2] = B[t]
        for i in range(K):
            M[2 + i, 2 + i] = Ls[i][t]
        R.append(M)
    Emat = np.column_stack([E[t].ravel() for t in active])
    Rmat = np.column_stack([R[t].ravel() for t in active])
    rkE = int((np.linalg.svd(Emat, compute_uv=False) > 1e-9).sum())
    rkR = int((np.linalg.svd(Rmat, compute_uv=False) > 1e-9).sum())
    max_sc_err = 0.0
    max_star_err = 0.0
    for i in active:
        sgn = -1.0 if i == 5 else 1.0
        max_star_err = max(
            max_star_err,
            float(np.linalg.norm(E[i].conj().T - sgn * E[i])),
            float(np.linalg.norm(R[i].T - sgn * R[i])),
        )
        for j in active:
            prodE = (E[i] @ E[j]).ravel()
            cE, *_ = np.linalg.lstsq(Emat, prodE, rcond=None)
            prodR = (R[i] @ R[j]).ravel()
            cR, *_ = np.linalg.lstsq(Rmat, prodR, rcond=None)
            max_sc_err = max(
                max_sc_err,
                float(np.linalg.norm(Emat @ cE - prodE)),
                float(np.linalg.norm(Rmat @ cR - prodR)),
                float(np.linalg.norm(cE - cR)),
            )
    rng = np.random.default_rng(42)
    c = rng.normal(size=6)
    M_E = sum((1j * c[t] if t == 5 else c[t]) * E[t] for t in active)
    M_R = sum((1j * c[t] if t == 5 else c[t]) * R[t] for t in active)
    uE = np.unique(np.round(np.linalg.eigvalsh(M_E), 5), return_counts=True)
    uR = np.unique(np.round(np.linalg.eigvalsh(M_R), 5), return_counts=True)
    ok = (
        rkE == len(active) == rkR
        and max_star_err < 1e-11
        and max_sc_err < 1e-10
        and len(uE[0]) == len(uR[0])
        and np.allclose(uE[0], uR[0], atol=1e-4)
        and all(cnt > 0 for cnt in uE[1])
    )
    print(
        f"alg-iso {kind} m={m}: dim={rkE}/{rkR} star_err={max_star_err:.2e} "
        f"sc_err={max_sc_err:.2e} mults={uE[1].tolist()} ok={ok}",
        flush=True,
    )
    return ok


def selftest():
    ok = True
    for kd in ("K30", "K21"):
        for m in (1, 2):
            ok = algebra_iso_check(m, kd) and ok
        for (n, m) in [(1, 1), (2, 1), (1, 2)]:
            ok = explicit_check(n, m, kd) and ok
    for (n, m) in [(2, 1), (3, 1), (4, 1), (5, 1), (2, 2)]:
        ok = soundness_check(n, m, seed=0) and ok
        ok = soundness_check(n, m, seed=1) and ok
    print("SELFTEST ALL OK:", ok, flush=True)
    return ok


def run_gate():
    cases = [
        (4, 1, False),
        (7, 1, False),
        (8, 1, False),
        (5, 1, True),
        (6, 1, True),
        (4, 2, True),
        (5, 2, True),
        (6, 2, True),
        (8, 2, None),
    ]
    out = []
    for n, m, exists in cases:
        t0 = time.time()
        P_min = assemble(n, m, mode="minA", use_C3=False)
        b_k30_min = build_symn_blocks(n, m, "K30", P_min["all_oms"], P_min["tau"], P_min["nv"])
        b_k21_min = build_symn_blocks(n, m, "K21", P_min["all_oms"], P_min["tau"], P_min["nv"])
        tb = time.time() - t0
        print(f"\n=== Case AME({n},{2**m}) [n={n}, m={m}, exists={exists}] build={tb:.2f}s ===", flush=True)
        for label, extra in [
            ("r5s4", ()),
            ("r5s4+K30", b_k30_min),
            ("r5s4+K30+K21", b_k30_min + b_k21_min),
        ]:
            red = build_reduced_sdp(P_min, extra, use_exact_C3=True)
            for solver in ("CLARABEL", "SCS"):
                r = solve_reduced(red, solver=solver, mode="minA")
                r["level"] = label
                r["exists"] = exists
                r["build_s"] = round(tb, 2)
                summary = {k: v for k, v in r.items() if k not in ("A", "min_blk_rel_eig")}
                summary["min_eig"] = {
                    kk: float(f"{vv:.1e}") for kk, vv in (r.get("min_blk_rel_eig") or {}).items()
                }
                print(json.dumps(summary), flush=True)
                out.append(r)

        # Also run lam-mode (strict interiority on the exact AME affine hull A_1..A_k=0, y(w<=k)=0)
        if (n, m) in [(7, 1), (5, 1), (6, 1), (4, 2), (5, 2), (6, 2), (8, 2)]:
            P_lam = assemble(n, m, mode="lam", use_C3=False)
            b_k30_lam = build_symn_blocks(n, m, "K30", P_lam["all_oms"], P_lam["tau"], P_lam["nv"])
            b_k21_lam = build_symn_blocks(n, m, "K21", P_lam["all_oms"], P_lam["tau"], P_lam["nv"])
            for label, extra in [
                ("r5s4", ()),
                ("r5s4+K30", b_k30_lam),
                ("r5s4+K30+K21", b_k30_lam + b_k21_lam),
            ]:
                red_l = build_reduced_sdp(P_lam, extra, use_exact_C3=True)
                for solver in ("CLARABEL", "SCS"):
                    rl = solve_reduced(red_l, solver=solver, mode="lam")
                    rl["level"] = label + "_lam"
                    rl["exists"] = exists
                    summary = {k: v for k, v in rl.items() if k not in ("A", "min_blk_rel_eig")}
                    summary["min_eig"] = {
                        kk: float(f"{vv:.1e}") for kk, vv in (rl.get("min_blk_rel_eig") or {}).items()
                    }
                    print("  LAM:", json.dumps(summary), flush=True)
                    out.append(rl)

    out_path = ROOT / "certify" / "r6s3_sdp3_gate.json"
    out_path.parent.mkdir(exist_ok=True)
    out_path.write_text(json.dumps(out, indent=1), encoding="utf-8")
    print(f"\nSaved gate results to {out_path}", flush=True)


def _eval_symn_mp(n: int, m: int, kind: str, v_mp, P):
    """Evaluate ALL Sym^n blocks of kind in ('T', 'W', 'K30', 'K21') at a 50-digit mpmath vector v_mp.
    Returns (n_blocks, worst_min_eig_rel, min_positive_eig_rel, worst_block_info)."""
    import mpmath as mp

    sd = P["sd"]
    mons, shift = _monomial_tables(n)
    all_oms, tau, Osz = P["all_oms"], P["tau"], P["Osz"]

    if kind in ("T", "W"):
        r = mp.mpf(sd["r"])
        sr = mp.sqrt(r)
        c4, c5 = mp.mpf(sd["c4"]), mp.mpf(sd["c5"])
        B = [
            [[mp.mpf(1), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]],
            [[mp.mpf(0), sr], [mp.mpf(0), mp.mpf(0)]],
            [[mp.mpf(0), mp.mpf(0)], [sr, mp.mpf(0)]],
            [[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(1)]],
            [[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), c4]],
            [[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), c5]],
        ]
        # Exact eigenvalues of anticommutation graph for m=2 (q=16): c5=8, nontrivial eigs of A5 are +-2 -> comps (1, 1, -2) and (1, -3, 2)
        if m == 2:
            Ls_vecs = [[mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(1), mp.mpf(1), mp.mpf(-2)],
                       [mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(1), mp.mpf(-3), mp.mpf(2)]]
        else:
            Ls_vecs = [[mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(1), mp.mpf(0), mp.mpf(-1)]]
    elif kind == "K30":
        D = mp.mpf(2 ** m)
        s3 = mp.sqrt(3)
        B = [
            [[mp.mpf(1), mp.mpf(0)], [mp.mpf(0), mp.mpf(1)]],
            [[-1 - D, mp.mpf(0)], [mp.mpf(0), -1 + D]],
            [[-1 + D / 2, s3 * D / 2], [s3 * D / 2, -1 - D / 2]],
            [[-1 + D / 2, -s3 * D / 2], [-s3 * D / 2, -1 - D / 2]],
            [[-(D * D - 4) / 2, mp.mpf(0)], [mp.mpf(0), -(D * D - 4) / 2]],
            [[mp.mpf(0), s3 * D * D / 2], [-s3 * D * D / 2, mp.mpf(0)]],
        ]
        Ls_vecs = [[mp.mpf(1), D - 1, D - 1, D - 1, (D - 1) * (D - 2), mp.mpf(0)]]
        if m >= 2:
            Ls_vecs.append([mp.mpf(1), -(D + 1), -(D + 1), -(D + 1), (D + 1) * (D + 2), mp.mpf(0)])
    elif kind == "K21":
        assert m == 2
        s15 = mp.sqrt(15)
        B = [
            [[mp.mpf(1), mp.mpf(0)], [mp.mpf(0), mp.mpf(1)]],
            [[mp.mpf(5), 2 * s15], [2 * s15, mp.mpf(9)]],
            [[mp.mpf(5), -2 * s15], [-2 * s15, mp.mpf(9)]],
            [[mp.mpf(-5), mp.mpf(0)], [mp.mpf(0), mp.mpf(3)]],
            [[mp.mpf(-30), mp.mpf(0)], [mp.mpf(0), mp.mpf(18)]],
            [[mp.mpf(0), 8 * s15], [-8 * s15, mp.mpf(0)]],
        ]
        Ls_vecs = [
            [mp.mpf(1), mp.mpf(-1), mp.mpf(-1), mp.mpf(3), mp.mpf(-2), mp.mpf(0)],
            [mp.mpf(1), mp.mpf(-1), mp.mpf(-1), mp.mpf(-5), mp.mpf(6), mp.mpf(0)],
        ]
    else:
        raise ValueError(kind)

    # Precompute scalar value val_om[i] for each monomial om in mons[n]
    val_om = [mp.mpf(0)] * len(mons[n])
    for i, om in enumerate(mons[n]):
        if om not in all_oms:
            continue
        if kind == "W":
            wwt = n - om[0] - om[3]
            sgn = -1 if (om[5] % 2) else 1
            val_om[i] = mp.mpf(sgn) * v_mp[wwt] / mp.mpf(Osz[wwt])
        else:
            if om[5] % 2:
                continue
            t = tau(om)
            if t is not None:
                val_om[i] = v_mp[t[0]] / mp.mpf(Osz[t[0]]) if t[0] <= n else v_mp[t[0]]

    # Build sparse list of nonzero entries of val_om for fast dot products
    nz_om = [(i, val_om[i]) for i in range(len(val_om)) if val_om[i] != 0]

    to_lin = lambda arr: [(t, v) for t, v in enumerate(arr) if v != 0]
    al = to_lin([B[t][0][0] for t in range(6)])
    be = to_lin([B[t][0][1] for t in range(6)])
    ga = to_lin([B[t][1][0] for t in range(6)])
    de = to_lin([B[t][1][1] for t in range(6)])
    Ls = [to_lin(lv) for lv in Ls_vecs]

    def mul_lin(vec, d, coefs):
        out = [mp.mpf(0)] * len(mons[d + 1])
        for t, c in coefs:
            sh = shift[d][t]
            for idx_v, vv in enumerate(vec):
                if vv != 0:
                    out[sh[idx_v]] += c * vv
        return out

    def mul_det(vec, d):
        a1 = mul_lin(mul_lin(vec, d, al), d + 1, de)
        a2 = mul_lin(mul_lin(vec, d, be), d + 1, ga)
        return [x - y for x, y in zip(a1, a2)]

    triv = ((n,) + (0,) * len(Ls), 0)
    worst_rel = mp.mpf("1e100")
    min_pos_rel = mp.mpf("1e100")
    worst_info = None
    n_blk = 0

    for comp in compositions(n, len(Ls) + 1):
        n1, rest = comp[0], comp[1:]
        d_cur = 0
        tail = [mp.mpf(1)]
        for L, ni in zip(Ls, rest):
            for _ in range(ni):
                tail = mul_lin(tail, d_cur, L)
                d_cur += 1
        pre = tail
        d_pre = d_cur
        for j in range(n1 // 2 + 1):
            if j > 0:
                pre = mul_det(pre, d_pre)
                d_pre += 2
            k = n1 - 2 * j
            A_pow = [[pre]]
            for p in range(1, k + 1):
                prev = A_pow[-1]
                d_in = d_pre + p - 1
                nxt = [[mp.mpf(0)] * len(mons[d_in + 1]) for _ in range(p + 1)]
                for r_i, row_v in enumerate(prev):
                    for t, c in al:
                        sh = shift[d_in][t]
                        for idx_v, vv in enumerate(row_v):
                            if vv != 0:
                                nxt[r_i][sh[idx_v]] += c * vv
                    for t, c in ga:
                        sh = shift[d_in][t]
                        for idx_v, vv in enumerate(row_v):
                            if vv != 0:
                                nxt[r_i + 1][sh[idx_v]] += c * vv
                A_pow.append(nxt)
            sz = k + 1
            X = mp.matrix(sz, sz)
            for b in range(sz):
                cur = A_pow[k - b]
                d_in = d_pre + k - b
                for _ in range(b):
                    nxt = [[mp.mpf(0)] * len(mons[d_in + 1]) for _ in range(len(cur) + 1)]
                    for r_i, row_v in enumerate(cur):
                        for t, c in be:
                            sh = shift[d_in][t]
                            for idx_v, vv in enumerate(row_v):
                                if vv != 0:
                                    nxt[r_i][sh[idx_v]] += c * vv
                        for t, c in de:
                            sh = shift[d_in][t]
                            for idx_v, vv in enumerate(row_v):
                                if vv != 0:
                                    nxt[r_i + 1][sh[idx_v]] += c * vv
                    cur = nxt
                    d_in += 1
                for a_idx in range(sz):
                    fac = mp.sqrt(mp.mpf(math.comb(k, b)) / mp.mpf(math.comb(k, a_idx)))
                    row_v = cur[a_idx]
                    s_val = mp.fsum(row_v[im] * vm for im, vm in nz_om if row_v[im] != 0)
                    X[a_idx, b] = s_val * fac
            if kind == "T" and (comp, j) == triv:
                Xb = mp.matrix(sz + 1, sz + 1)
                Xb[0, 0] = v_mp[0]
                for a in range(n + 1):
                    Xb[0, 1 + a] = Xb[1 + a, 0] = v_mp[a] / mp.sqrt(mp.mpf(Osz[a]))
                for r_i in range(sz):
                    for c_i in range(sz):
                        Xb[1 + r_i, 1 + c_i] = X[r_i, c_i]
                X = Xb
                sz = sz + 1
            # Symmetrize (exact blocks are already symmetric to ~50 digits)
            Xs = mp.matrix(sz, sz)
            mx = mp.mpf(0)
            for r_i in range(sz):
                for c_i in range(sz):
                    v_ij = (X[r_i, c_i] + X[c_i, r_i]) / 2
                    Xs[r_i, c_i] = v_ij
                    if abs(v_ij) > mx:
                        mx = abs(v_ij)
            n_blk += 1
            if mx < mp.mpf("1e-45"):
                continue
            eigs = mp.eigsy(Xs, eigvals_only=True)
            emin = min(eigs)
            rel = emin / mx
            if rel < worst_rel:
                worst_rel = rel
                worst_info = (comp, j, sz, float(rel))
            for e in eigs:
                if e > mp.mpf("1e-35") * mx:
                    rp = e / mx
                    if rp < min_pos_rel:
                        min_pos_rel = rp
    return n_blk, float(worst_rel), float(min_pos_rel), worst_info


def certify_84():
    """Exact rational (Fraction) affine hull + 3D volume comparison + 50-digit mpmath PSD proof
    that AME(8,4) is strictly feasible under r5s4 + K30 + K21, plus exact rational proof that
    AME(7,2) is linearly inconsistent under MacWilliams + P3 + C3 + AME_zeros."""
    from fractions import Fraction
    import cvxpy as cp
    import mpmath as mp

    t0 = time.time()
    print("=== Step 1: Exact Fraction consistency check of AME(7,2) and positives ===", flush=True)
    exact_checks = {}
    for (n, m, exists) in [(7, 1, False), (5, 1, True), (6, 1, True), (4, 2, True), (5, 2, True), (6, 2, True)]:
        h = exact_rational_hull(n, m)
        exact_checks[f"AME({n},{2**m})"] = dict(
            exists=exists, nc=h["nc"], rank=h["rank"], nw=h["nw"], inconsistent=h["inconsistent"], n_rows=h["n_rows"]
        )
        print(f"  AME({n},{2**m}): nc={h['nc']} rank={h['rank']} nw={h['nw']} inconsistent={h['inconsistent']}", flush=True)

    print("\n=== Step 2: Exact Fraction 3D affine hull for AME(8,4) ===", flush=True)
    h84 = exact_rational_hull(8, 2)
    assert not h84["inconsistent"] and h84["nw"] == 3
    P = h84["P"]
    nv, Osz = P["nv"], P["Osz"]
    keep_cols, u0_q, Nu_q, free_cols = h84["keep_cols"], h84["u0_q"], h84["Nu_q"], h84["free_cols"]
    free_names = [P["ycls"][keep_cols[fc] - 9] for fc in free_cols]
    print(f"  AME(8,4) exact hull: nc={h84['nc']}, rank={h84['rank']}, nw=3, {h84['n_rows']} exact equations verified!", flush=True)
    print(f"  Free triangle variables: {free_names}", flush=True)

    nat_full = np.ones(nv)
    for a in range(9):
        nat_full[a] = Osz[a]
    nat = nat_full[keep_cols]
    f_sc = 1e-9
    v0_f = np.zeros(nv)
    v0_f[keep_cols] = np.array([float(x) for x in u0_q]) * nat
    N_fs = np.zeros((nv, 3))
    for j in range(3):
        N_fs[keep_cols, j] = np.array([float(x) for x in Nu_q[j]]) * nat * f_sc

    b30 = build_symn_blocks(8, 2, "K30", P["all_oms"], P["tau"], nv)
    b21 = build_symn_blocks(8, 2, "K21", P["all_oms"], P["tau"], nv)

    print("\n=== Step 3: 3D feasible spectrahedron geometry (r5s4 vs +K30 vs +K30+K21) ===", flush=True)
    v_mag = np.abs(v0_f) + np.abs(N_fs).sum(1)
    geom = {}
    w_star_full = None
    rng_mc = np.random.default_rng(2026)

    def make_red(psd_list):
        red = []
        for lab, kd, C in psd_list:
            C0 = np.tensordot(C, v0_f, axes=([2], [0]))
            CN = np.tensordot(C, N_fs, axes=([2], [0]))
            C0 = 0.5 * (C0 + C0.T)
            CN = 0.5 * (CN + CN.transpose(1, 0, 2))
            sc_raw = float(np.tensordot(np.abs(C), v_mag, axes=([2], [0])).max())
            if sc_raw < 1e-30:
                continue
            C0s, CNs = C0 / sc_raw, CN / sc_raw
            slices = []
            if np.linalg.norm(C0s, "fro") > 1e-8:
                slices.append(C0s / np.linalg.norm(C0s, "fro"))
            for j in range(3):
                nj = float(np.linalg.norm(CNs[:, :, j], "fro"))
                if nj > 1e-8:
                    slices.append(CNs[:, :, j] / nj)
            if not slices:
                continue
            _, sv, Vt_b = np.linalg.svd(np.vstack(slices), full_matrices=False)
            rb = int((sv > sv[0] * 1e-8).sum())
            Q = Vt_b[:rb].T
            R0 = Q.T @ C0s @ Q
            RN = np.einsum("ia,ijk,jb->abk", Q, CNs, Q)
            bn = max(float(np.abs(R0).max()), float(np.abs(RN).max()), 1e-12)
            red.append((lab, kd, rb, 0.5 * (R0 + R0.T) / bn, 0.5 * (RN + RN.transpose(1, 0, 2)) / bn))
        return red

    for cfg_name, extra in [("r5s4", []), ("r5s4+K30", b30), ("r5s4+K30+K21", b30 + b21)]:
        psd_all = list(P["psd"]) + extra
        red = make_red(psd_all)
        w = cp.Variable(3)
        lam = cp.Variable()
        cons = [lam <= 1.0]
        for lab, kd, rb, R0, RN in red:
            if rb == 1:
                cons.append(R0[0, 0] + RN[0, 0, :] @ w >= lam)
            else:
                X = R0 + sum(RN[:, :, j] * w[j] for j in range(3))
                cons.append(0.5 * (X + X.T) >> lam * np.eye(rb))
        prob = cp.Problem(cp.Maximize(lam), cons)
        res_slv = {}
        for slv in ("CLARABEL", "SCS"):
            kw = dict(eps=1e-9, max_iters=50000) if slv == "SCS" else {}
            prob.solve(solver=slv, **kw)
            res_slv[slv] = dict(status=prob.status, lam=float(lam.value), w=[float(x) for x in w.value])
            if slv == "CLARABEL" and cfg_name == "r5s4+K30+K21":
                w_star_full = w.value.copy()
        bbox = []
        for j in range(3):
            lh = []
            for sgn in (1.0, -1.0):
                wj = cp.Variable(3)
                c2 = []
                for lab, kd, rb, R0, RN in red:
                    if rb == 1:
                        c2.append(R0[0, 0] + RN[0, 0, :] @ wj >= 0)
                    else:
                        X = R0 + sum(RN[:, :, i] * wj[i] for i in range(3))
                        c2.append(0.5 * (X + X.T) >> 0)
                p2 = cp.Problem(cp.Minimize(sgn * wj[j]), c2)
                p2.solve(solver="CLARABEL")
                lh.append(float(sgn * p2.value))
            bbox.append(lh)
        # Monte Carlo 3D volume estimate in the r5s4 bbox (20,000 pts)
        if cfg_name == "r5s4":
            ref_bbox = bbox
            pts = np.column_stack([rng_mc.uniform(ref_bbox[j][0], ref_bbox[j][1], size=20000) for j in range(3)])
            box_vol = math.prod(ref_bbox[j][1] - ref_bbox[j][0] for j in range(3))
        feas = np.ones(len(pts), dtype=bool)
        for lab, kd, rb, R0, RN in red:
            idx = np.flatnonzero(feas)
            if len(idx) == 0:
                break
            if rb == 1:
                vals = R0[0, 0] + pts[idx] @ RN[0, 0, :]
                feas[idx] = vals >= -1e-9
            else:
                Xs = R0[None, :, :] + np.einsum("nj,abj->nab", pts[idx], RN)
                evs = np.linalg.eigvalsh(Xs)[:, 0]
                feas[idx] = evs >= -1e-9
        vol = float(feas.mean() * box_vol)
        geom[cfg_name] = dict(
            nblk_red=len(red),
            solvers=res_slv,
            bbox_1e9=[[round(a, 5), round(b, 5)] for a, b in bbox],
            mc_vol_1e27=round(vol, 5),
            mc_hits=int(feas.sum()),
        )
        print(
            f"  {cfg_name:14s}: lam_CLARABEL={res_slv['CLARABEL']['lam']:+.8e}, "
            f"lam_SCS={res_slv['SCS']['lam']:+.8e}, vol={vol:.4f}e-27 (hits={feas.sum()}/20000), "
            f"bbox={geom[cfg_name]['bbox_1e9']}",
            flush=True,
        )

    print("\n=== Step 4: 50-digit mpmath exact PSD verification at rational interior point ===", flush=True)
    t_q = [Fraction(int(round(w_star_full[j] * 1000)), 10 ** 12) for j in range(3)]
    u_star_q = [u0_q[i] + sum(t_q[j] * Nu_q[j][i] for j in range(3)) for i in range(h84["nc"])]
    for r, b in h84["rows"]:
        assert sum(a * x for a, x in zip(r, u_star_q)) == b
    print(f"  Rational free coords t_q = {[str(x) for x in t_q]} (ALL {h84['n_rows']} exact equations = 0 in Q)", flush=True)

    mp.mp.dps = 50
    v_mp = [mp.mpf(0)] * nv
    for i, c in enumerate(keep_cols):
        fq = u_star_q[i] * (Osz[c] if c <= 8 else 1)
        v_mp[c] = mp.mpf(fq.numerator) / mp.mpf(fq.denominator)

    mp_check = {}
    for kd in ("T", "W", "K30", "K21"):
        t1 = time.time()
        nb, wrel, mpos, winfo = _eval_symn_mp(8, 2, kd, v_mp, P)
        mp_check[kd] = dict(
            n_blocks=nb,
            worst_rel_eig=wrel,
            min_active_pos_rel_eig=mpos,
            worst_block=str(winfo),
            check_s=round(time.time() - t1, 2),
        )
        print(
            f"  mpmath(50dps) {kd:3s} ({nb:2d} blks, {time.time()-t1:.1f}s): "
            f"worst_rel_eig={wrel:.2e}, min_active_pos_rel_eig={mpos:.3e}",
            flush=True,
        )
        assert wrel >= -1e-42, f"mpmath PSD check failed on {kd}: {wrel}"

    cert = dict(
        exact_rational_hull_checks=exact_checks,
        ame84_exact_hull=dict(
            nc=h84["nc"],
            rank=h84["rank"],
            nw=h84["nw"],
            n_exact_equations=h84["n_rows"],
            free_triangle_orbits=[list(x) for x in free_names],
            rational_interior_t=[str(x) for x in t_q],
            A_exact=[int(u_star_q[keep_cols.index(a)] * Osz[a]) if a in keep_cols else 0 for a in range(9)],
        ),
        ame84_3d_spectrahedron=geom,
        ame84_mpmath_50dps_psd_proof=mp_check,
        total_s=round(time.time() - t0, 2),
    )
    out_path = ROOT / "certify" / "r6s3_ame84_feasible_cert.json"
    out_path.parent.mkdir(exist_ok=True)
    out_path.write_text(json.dumps(cert, indent=1), encoding="utf-8")
    print(f"\nSaved exact feasibility certificate to {out_path} (total {time.time()-t0:.1f}s)", flush=True)


def run_ablate(n: int, m: int):
    t0 = time.time()
    P_full = assemble(n, m, mode="minA", use_C3=False)
    b_k30 = build_symn_blocks(n, m, "K30", P_full["all_oms"], P_full["tau"], P_full["nv"])
    b_k21 = build_symn_blocks(n, m, "K21", P_full["all_oms"], P_full["tau"], P_full["nv"])
    print(f"=== Ablate AME({n},{2**m}) build={time.time()-t0:.2f}s ===", flush=True)
    configs = [
        ("LP (MacW+shadow)", False, False, False, False, ()),
        ("LP+P3", False, False, True, False, ()),
        ("LP+P3+C3", False, False, True, True, ()),
        ("LP+K30 (no P3,C3,T,W)", False, False, False, False, b_k30),
        ("LP+K21 (no P3,C3,T,W)", False, False, False, False, b_k21),
        ("LP+K30+K21 (no P3,C3)", False, False, False, False, b_k30 + b_k21),
        ("LP+P3+C3+K30", False, False, True, True, b_k30),
        ("LP+P3+C3+K21", False, False, True, True, b_k21),
        ("LP+P3+T (r5s4 core)", True, False, True, False, ()),
        ("r5s4 (T+W+P3+C3)", True, True, True, True, ()),
        ("r5s4+K30", True, True, True, True, b_k30),
        ("r5s4+K30+K21", True, True, True, True, b_k30 + b_k21),
    ]
    for name, uT, uW, uP3, uC3, extra in configs:
        P = assemble(n, m, mode="minA", use_T=uT, use_W=uW, use_P3=uP3, use_C3=False)
        red = build_reduced_sdp(P, extra, use_exact_C3=uC3)
        res = {}
        for solver in ("CLARABEL", "SCS"):
            r = solve_reduced(red, solver=solver, mode="minA")
            res[solver] = (r.get("status"), None if r.get("obj") is None else round(r["obj"], 6), r.get("solve_s"))
        print(f"  {name:24s} (nw={red['nw']:2d}, blk={len(red['red_psd']):3d}): {res}", flush=True)


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "selftest"
    if cmd == "selftest":
        selftest()
    elif cmd == "gate":
        run_gate()
    elif cmd == "certify_84":
        certify_84()
    elif cmd == "ablate":
        run_ablate(int(sys.argv[2]), int(sys.argv[3]))
    else:
        raise SystemExit(f"Unknown command: {cmd}")
