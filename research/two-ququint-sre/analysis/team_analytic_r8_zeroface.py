"""Team analytic r8: exact zero-face witness for the DPS(4)+PPT(2|2) relaxation of V_{l0}.

V_h = sum_{z in l0perp\\0} R_z^2 with R_z = |c(z)|^2 - t|psi|^4, a bidegree-(2,2) form, i.e. a linear
combination of the PPT row monomials psi^a psibar^b.  Hence L(V_h) = sum_z coef_z^T M22 conj(coef_z) and, for a
feasible (M22 >= 0) functional, L(V_h) = 0  <=>  M22 coef_z = 0 for every z.
This script
 1. builds these linear equations EXACTLY (integer coefficients in the basis 1, w, w^2, w^3 of Z[w], after
    multiplying by 26) for all rows of the representative PPT blocks and all 124 labels z
    (sufficient by invariance of L and closure of {R_z} under the symmetry group);
 2. solves them exactly over Q together with L(|psi|^8) = 1;
 3. takes the floating-point interior solution of the SDP, projects it onto that exact affine space, rounds the
    free parameters to rationals and verifies EXACTLY (fractions, LDL^T with zero-pivot checks) that every
    representative block (Y and PPT) is PSD and that obj.y = 0.
If 3 succeeds, the relaxation value is exactly 0 (rigorous dead end)."""
import os, sys, time, itertools
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
here = os.path.dirname(__file__)
t0 = time.time()
d = np.load(os.path.join(here, "team_analytic_r8_sdpdata.npz"))
canon, obj, N4, kinds, sizes, vidx = d["canon"], d["obj"], d["N4"], d["kinds"], d["sizes"], d["vidx"]
ystar = np.load(os.path.join(here, "team_analytic_r8_dual.npz"))["y"]
nv = len(canon); B = 390625
offs = np.concatenate([[0], np.cumsum(sizes ** 2)])
blocks = [(str(kinds[i]), int(sizes[i]), vidx[offs[i]:offs[i + 1]]) for i in range(len(sizes))]

# ---- rebuild raw -> canonical lookup (same canonicalisation as the build script) ----
K = np.arange(25) // 5; X = np.arange(25) % 5
G = np.array([((c * K + e) % 5) * 5 + (s * X + b * K + a) % 5 for c in range(1, 5) for s in range(1, 5)
              for b in range(5) for e in range(5) for a in range(5)])
def enc4(A): return ((A[:, 0] * 25 + A[:, 1]) * 25 + A[:, 2]) * 25 + A[:, 3]
def canon_codes_slow(I, J):
    best = np.full(len(I), np.iinfo(np.int64).max)
    for g in G:
        ci = enc4(np.sort(g[I], 1)).astype(np.int64); cj = enc4(np.sort(g[J], 1)).astype(np.int64)
        best = np.minimum(best, np.minimum(ci * B + cj, cj * B + ci))
    return best
def chi_arr(A):
    m = np.stack([(K[A] == k).sum(1) for k in range(5)], 1)
    return np.concatenate([m, (X[A].sum(1) % 5)[:, None], ((X[A] ** 2).sum(1) % 5)[:, None],
                           ((K[A] * X[A]).sum(1) % 5)[:, None]], 1)

# raw lookup table over all character-balanced (I,J) (as in the build script)
M4 = np.array(list(itertools.combinations_with_replacement(range(25), 4)))
ch4 = chi_arr(M4)
_, blk4 = np.unique(ch4, axis=0, return_inverse=True); blk4 = blk4.ravel()
o4 = np.argsort(blk4, kind="stable"); s4 = np.searchsorted(blk4[o4], np.arange(blk4.max() + 2))
RI, RJ = [], []
for bI in range(blk4.max() + 1):
    rows = o4[s4[bI]:s4[bI + 1]]; ii, jj = np.meshgrid(rows, rows, indexing="ij"); RI.append(ii.ravel()); RJ.append(jj.ravel())
RI = np.concatenate(RI); RJ = np.concatenate(RJ)
rawcode = enc4(M4)[RI].astype(np.int64) * B + enc4(M4)[RJ]
rawcanon = canon_codes_slow(M4[RI], M4[RJ])
srt = np.argsort(rawcode); rawsorted = rawcode[srt]; canonsorted = rawcanon[srt]
assert set(np.unique(rawcanon)) == set(canon.tolist())
def canon_codes(I, J):
    codes = enc4(I).astype(np.int64) * B + enc4(J)
    pos = np.searchsorted(rawsorted, codes); pos = np.minimum(pos, len(rawsorted) - 1)
    assert (rawsorted[pos] == codes).all()
    return canonsorted[pos]
print("lookup table built t=%.1fs" % (time.time() - t0), flush=True)

# ---- representative PPT block rows: recover (a,b) monomials from the block variable pattern ----
# rebuild the PPT row list exactly as in the build script
M2 = np.array(list(itertools.combinations_with_replacement(range(25), 2)))
pa, pb = np.meshgrid(np.arange(len(M2)), np.arange(len(M2)), indexing="ij"); pa = pa.ravel(); pb = pb.ravel()
ca = chi_arr(M2[pa]); cb = chi_arr(M2[pb])
dch = np.concatenate([ca[:, :5] - cb[:, :5], (ca[:, 5:] - cb[:, 5:]) % 5], 1)
_, blk22 = np.unique(dch, axis=0, return_inverse=True); blk22 = blk22.ravel()
nb22 = blk22.max() + 1
order22 = np.argsort(blk22, kind="stable"); st22 = np.searchsorted(blk22[order22], np.arange(nb22 + 1))
# identify which full blocks are the reps by matching their variable pattern (sizes + pattern)
M4 = np.array(list(itertools.combinations_with_replacement(range(25), 4)))
def block_vars(rows):
    ii, jj = np.meshgrid(rows, rows, indexing="ij"); ii = ii.ravel(); jj = jj.ravel()
    I = np.concatenate([M2[pa[ii]], M2[pb[jj]]], 1); J = np.concatenate([M2[pb[ii]], M2[pa[jj]]], 1)
    return canon_codes(np.sort(I, 1), np.sort(J, 1))
rep_rows = []
ppt_reps = [(n, vi) for (k, n, vi) in blocks if k == "G"]
# the build script took reps = minimal block label in each orbit; recompute orbits cheaply by matching
# canonical patterns of each candidate block with the same size, in label order.
cands = {}
for bl in range(nb22):
    n = st22[bl + 1] - st22[bl]
    cands.setdefault(n, []).append(bl)
for (n, vi) in ppt_reps:
    target = np.sort(canon[vi])
    found = None
    for bl in cands[n]:
        rows = order22[st22[bl]:st22[bl + 1]]
        if (np.sort(block_vars(rows)) == target).all():
            found = rows; break
    assert found is not None
    rep_rows.append(found)
rows_all = np.concatenate(rep_rows)
print("representative PPT rows:", len(rows_all), " t=%.1fs" % (time.time() - t0), flush=True)

# ---- R_z coefficients, exact: 26*R_z = 26*sum w^{v.(x-x')} psi(x)psi(x'+u) psibar(x+u)psibar(x') - N^2 ----
def pt(k, y): return (k % 5) * 5 + (y % 5)
labels = [(u2, v1, v2) for u2 in range(5) for v1 in range(5) for v2 in range(5) if (u2, v1, v2) != (0, 0, 0)]
code2 = lambda A: A[:, 0] * 25 + A[:, 1]
row_of = np.full(625 * 625, -1)
row_of[code2(M2)[pa] * 625 + code2(M2)[pb]] = np.arange(len(pa))
xs, xps = [a.ravel() for a in np.meshgrid(np.arange(25), np.arange(25), indexing="ij")]
ii_, jj_ = xs, xps  # for N^2 = sum_{i,j} psi_i psi_j psibar_i psibar_j
Nrows = row_of[code2(np.sort(np.stack([ii_, jj_], 1), 1)) * 625 + code2(np.sort(np.stack([ii_, jj_], 1), 1))]
eqs = set()
nvars = nv
for (u2, v1, v2) in labels:
    k1, y1 = xs // 5, xs % 5; k2, y2 = xps // 5, xps % 5
    ph = (v1 * (k1 - k2) + v2 * (y1 - y2)) % 5
    a = np.sort(np.stack([xs, pt(k2, y2 + u2)], 1), 1); b = np.sort(np.stack([pt(k1, y1 + u2), xps], 1), 1)
    r = row_of[code2(a) * 625 + code2(b)]
    # coefficient dict: row -> integer vector over w^0..w^4
    coef = {}
    for rr, p in zip(r, ph):
        coef.setdefault(rr, np.zeros(5, np.int64))[p] += 26
    for rr in Nrows:
        coef.setdefault(rr, np.zeros(5, np.int64))[0] -= 1
    crow = np.array(list(coef.keys())); cval = np.array(list(coef.values()))
    cval = cval[:, :4] - cval[:, 4:5]  # w^4 = -1-w-w^2-w^3
    keep = np.abs(cval).sum(1) > 0; crow = crow[keep]; cval = cval[keep]
    # equation for each representative row r: sum_{r'} M22[r,r'] coef_{r'} = 0
    R = np.repeat(rows_all, len(crow)); C = np.tile(crow, len(rows_all)); Wv = np.tile(cval, (len(rows_all), 1))
    I = np.sort(np.concatenate([M2[pa[R]], M2[pb[C]]], 1), 1); J = np.sort(np.concatenate([M2[pb[R]], M2[pa[C]]], 1), 1)
    ok = (chi_arr(I) == chi_arr(J)).all(1)
    R, I, J, Wv = R[ok], I[ok], J[ok], Wv[ok]
    vc = canon_codes(I, J)
    vi = np.searchsorted(canon, vc); assert (canon[vi] == vc).all()
    ur, rpos = np.unique(R, return_inverse=True)
    flat = rpos.ravel() * nvars + vi
    for comp in range(4):
        E = np.bincount(flat, weights=Wv[:, comp].astype(float), minlength=len(ur) * nvars).reshape(len(ur), nvars)
        assert np.allclose(E, np.round(E)); E = np.round(E).astype(np.int64)
        for e in E[np.any(E != 0, 1)]:
            g = np.gcd.reduce(np.abs(e[e != 0])); e = e // g
            if e[np.nonzero(e)[0][0]] < 0: e = -e
            eqs.add(tuple(e.tolist()))
    print("label", (u2, v1, v2), "distinct equations so far", len(eqs), " t=%.1fs" % (time.time() - t0), flush=True) if (u2, v1, v2)[1:] == (0, 0) or len(eqs) < 0 else None
Emat = sp.Matrix(sorted(eqs))
print("distinct integer equations:", Emat.shape, " t=%.1fs" % (time.time() - t0), flush=True)
rk = Emat.rank()
print("rank of zero-face equations:", rk, " of", nv, flush=True)
ns = Emat.nullspace()
print("nullspace dimension:", len(ns), flush=True)
Nmat = sp.Matrix.hstack(*ns)  # nv x k
N4q = sp.Matrix([[sp.Rational(int(round(x))) for x in N4]])
assert np.allclose(N4, np.round(N4))
# objective in exact rationals: obj = F4 - N4 - 2t(N2F2 - N4) + 124 t^2 N4 recomputed from its float with t=1/26
assert np.allclose(obj * 676, np.round(obj * 676), atol=1e-6)
objq = sp.Matrix([[sp.Rational(int(round(x * 676)), 676) for x in obj]])
print("obj restricted to the face (must vanish identically):", list(objq * Nmat), flush=True)

# ---- rational point near the interior solution ----
Nf = np.array(Nmat, dtype=float)
coef_ls, *_ = np.linalg.lstsq(Nf, ystar * 491400, rcond=None)
print("distance of SDP solution from the exact face span:", np.linalg.norm(Nf @ coef_ls - ystar * 491400), flush=True)
cq = [sp.Rational(round(c * 10 ** 6), 10 ** 6) for c in coef_ls]
yq = Nmat * sp.Matrix(cq)
s = (N4q * yq)[0]
yq = yq / s
print("exact normalisation L(N^4) =", (N4q * yq)[0], "  exact objective L(V) =", sp.simplify((objq * yq)[0]), flush=True)

def ldl_psd(Mq):
    """exact PSD test with symmetric Gaussian elimination; zero pivot requires zero row."""
    A = [row[:] for row in Mq]; n = len(A); rank = 0; minpiv = None
    for k in range(n):
        p = A[k][k]
        if p < 0: return False, rank, minpiv
        if p == 0:
            if any(A[k][j] != 0 for j in range(k + 1, n)): return False, rank, minpiv
            continue
        rank += 1; minpiv = p if minpiv is None else min(minpiv, p)
        for i in range(k + 1, n):
            if A[i][k] != 0:
                f = A[i][k] / p
                Ai = A[i]; Ak = A[k]
                for j in range(k + 1, n):
                    Ai[j] -= f * Ak[j]
    return True, rank, minpiv

yfr = [Fr(int(sp.fraction(x)[0]), int(sp.fraction(x)[1])) for x in yq]
allok = True
for bi, (k, n, vi) in enumerate(blocks):
    Mq = [[yfr[vi[i * n + j]] for j in range(n)] for i in range(n)]
    ok, rank, mp = ldl_psd(Mq)
    allok &= ok
    print(f"block {bi} ({k}, n={n}): exact PSD {ok}, rank {rank}, min nonzero pivot {float(mp) if mp else 0:.3e}", flush=True)
print("ALL BLOCKS EXACTLY PSD:", allok, "  total time %.1fs" % (time.time() - t0))
with open(os.path.join(here, "team_analytic_r8_zeroface_witness.txt"), "w") as f:
    for v in range(nv):
        f.write(f"{canon[v]} {yq[v]}\n")




