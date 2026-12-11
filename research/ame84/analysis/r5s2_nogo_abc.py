"""r5s2 (round 5): saved exact checks for r4s1's no-gos (a)-(c) and the exhaustive family-(c) enumeration.

Setting.  Each site carries an abelian group G_i of order 4: Z4 ("Z4 site", z of them) or Z2^2.  For a subgroup
X <= prod G_i: X[2] = elements of order <= 2, 2X = {2x}.  Site weight wt(x) = #{i : x_i != 0}.

Lemma 0 (injectivity).  If every nonzero x in X has wt(x) >= 5 on 8 sites, then for every 4-set T the
restriction X -> prod_{i in T} G_i is injective (x|_T = 0 => wt(x) <= 4 => x = 0).  Hence
  |X[2]| <= |prod_{i in T} G_i[2]| = 2^(z_T + 2(4 - z_T)) = 2^(8 - z_T)   for every 4-set T,
and 2X is (isomorphic to) a BINARY linear code of length z (2x lives in {0,2} on Z4 sites, 0 on Z2^2 sites)
with minimum distance >= 5 and dimension a = #Z4 factors of X (X = Z4^a x Z2^c).
Lemma 1 (computed below, exhaustive): max dim of a binary [z, a, >=5] code is 0 (z<=4), 1 (z=5,6,7), 2 (z=8).

(a) Mixed Z4/Z2^2 stabilizer AME(8,4).  S <= prod P_i (P_i = G_i x G_i^ = Z4^2 or Z2^4), |S| = 4^8 = 2^16, every
nonzero element of site weight >= 5.  Lemma 0: S -> prod_T P_i is injective and |prod_T P_i| = 2^16 = |S|, so
it is a BIJECTION and |S[2]| = prod_T |P_i[2]| = 2^(2 z_T + 4(4 - z_T)) for EVERY 4-set T.  For 1 <= z <= 7 the
4-sets T realise at least two values of z_T, contradiction (table printed below).  z = 0 is F4/Z2^2-additive
(Ball-Moreno-Simoens), z = 8 is the Z4 case (reduces to binary [[8,0,5]]_2, Rains).  [This replaces r4s1's
longer argument; same conclusion.]
(b) Index-2 group-code support D (|D| = 512, strength 4) for any per-site types: A = D^perp, |A| = 2^7,
d(A) >= 5 (Delsarte).  A = Z4^a x Z2^c, 2a + c = 7: need a+c <= 8 - min(z,4) and a binary [z,a,5] code.
Exhaustive over (z, a) below: only z <= 1 with a = 0 (A elementary) survives, i.e. A is an additive
(8, 2^7, 5)_4 code (for z = 1 with a rank-<=1 site).  The enumeration below (same exhaustive engine as
strategies/r5s2.py) finds NONE, independently of the literature (Blokhuis-Brouwer 2004 / Bierbrauer et al.).
(c) Union support C = A u (A+t), A a group code (|A| = 256), 2t not in A: D = A + <t> = C u (C + 2t) is a
strength-4 index-4 group code, B = D^perp has |B| = 2^6, d(B) >= 5, and C = phi^-1{0,1} for phi: D -> D/A = Z4.
B = Z4^a x Z2^c, 2a + c = 6: the table below leaves only z <= 2 with a = 0 (z = 8: a = 2 forces |B[2]| = 16 and
B[2] a binary [8,4,>=5] code, impossible by Lemma 1).  z = 0 has no order-4 characters.  So B is an elementary
additive (8, 2^6, 5)_4 code with z in {1,2} sites of rank <= 1.  Enumeration: NONE exists, so family (c) is
empty before any character / phase stage.  Cross-checks: positive control z = 0 (first 2000 codes, distances verified
by brute force over all codewords), an independent shortening/extension route (no additive (7, 2^6, 5)_4; the
additive (7, 2^5, 5)_4 codes exist but all have covering radius <= 3, so none extends to z = 1), z = 2 via the partial
spread bound in PG(3,2) (max 5 pairwise-complementary lines), and a brute-force vs DFS comparison on n = 4.
Run:  py analysis\\r5s2_nogo_abc.py      (about 30-60 s, 1 thread)
"""
import importlib.util
import itertools
import pathlib
import sys
import time

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("r5s2", ROOT / "strategies" / "r5s2.py")
S5 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S5)
t0 = time.time()
sys.stdout.reconfigure(line_buffering=True)
Z4, Z22 = (4,), (2, 2)


def subspaces_rref(nbits, dim):
    """All dim-dimensional subspaces of F_2^nbits as RREF generator matrices."""
    for piv in itertools.combinations(range(nbits), dim):
        free = [(i, j) for i in range(dim) for j in range(nbits) if j > piv[i] and j not in piv]
        for vals in itertools.product((0, 1), repeat=len(free)):
            G = np.zeros((dim, nbits), dtype=np.int64)
            for i in range(dim):
                G[i, piv[i]] = 1
            for (i, j), v in zip(free, vals):
                G[i, j] = v
            yield G


def all_words(G):
    m = G.shape[0]
    U = np.array(list(itertools.product((0, 1), repeat=m)), dtype=np.int64)
    return (U @ G) % 2


# ---------------------------------------------------------------- Lemma 1: binary [z, a, >=5]
maxdim = {}
for z in range(1, 9):
    best = 0
    for a in range(1, z + 1):
        if any(all_words(G)[1:].sum(1).min() >= 5 for G in subspaces_rref(z, a)):
            best = a
        else:
            break
    maxdim[z] = best
print("[lemma1] max dim of binary [z,a,>=5]:", maxdim)
assert maxdim == {1: 0, 2: 0, 3: 0, 4: 0, 5: 1, 6: 1, 7: 1, 8: 2}

# ---------------------------------------------------------------- (a) 2-torsion table for stabilizers
print("[a] log2 |prod_T P_i[2]| over 4-sets T (must be constant for a stabilizer AME(8,4)):")
for z in range(9):
    vals = sorted({2 * zt + 4 * (4 - zt) for zt in
                   {sum(1 for i in T if i < z) for T in itertools.combinations(range(8), 4)}})
    verdict = "possible only if excluded elsewhere" if len(vals) == 1 else "IMPOSSIBLE (non-constant)"
    print(f"   z={z}: values {vals} -> {verdict}")
    assert (len(vals) == 1) == (z in (0, 8))


# ---------------------------------------------------------------- (b),(c) group-structure tables
def surviving(log_size):
    out = []
    for z in range(9):
        for a in range(log_size // 2 + 1):
            c = log_size - 2 * a
            if a + c > 8 - min(z, 4):
                continue
            if a > maxdim.get(z, 0):
                continue
            if z == 8 and a + c > maxdim[8]:      # all of B[2] is a binary code of length 8, distance >= 5
                continue
            out.append((z, a, c))
    return out


sb = surviving(7)
sc = surviving(6)
print("[b] surviving (z, a, c) for |A| = 2^7:", sb)
print("[c] surviving (z, a, c) for |B| = 2^6:", sc)
assert all(a == 0 and z <= 1 for z, a, c in sb)
assert all(a == 0 and z <= 2 for z, a, c in sc)


# ---------------------------------------------------------------- exhaustive enumeration engine (strategies/r5s2.py)
def run_family(types, m, dmin, verify=False, order=True, budget=600, max_codes=None):
    st = dict(nodes=0, frames=0, timed_out=False)
    SP = S5.Space(2, m, max(len(t) for t in types))
    frames = S5.frame_reps(2, m, types, dmin)
    codes = []
    for ch in S5.enum_codes(SP, m, types, dmin, frames, time.time() + budget, st, order=order):
        codes.append(ch)
        if max_codes and len(codes) >= max_codes:
            break
    assert not st["timed_out"]
    bad = 0
    if verify:
        for ch in codes:
            Gm = S5.code_generator_matrix(SP, m, types, ch)
            W = all_words(Gm)
            offs = np.cumsum([0] + [len(t) for t in types])
            sw = np.zeros(W.shape[0], dtype=np.int64)
            for i in range(len(types)):
                sw += W[:, offs[i]:offs[i + 1]].any(1)
            # F2 rank check (exact) and min site weight check (brute force over all 2^m - 1 codewords)
            if len({tuple(w) for w in W}) != 2 ** m or sw[1:].min() < dmin:
                bad += 1
    return len(codes), len(frames), st["nodes"], bad


tag = lambda ts: "|".join("4" if t == Z4 else "22" for t in ts)
print("[enum] exhaustive families (n=8, dmin=5):")
for z, m, what in [(2, 6, "(c) z=2"), (1, 6, "(c) z=1"), (1, 7, "(b) z=1"), (0, 7, "(b) z=0"),
                   (0, 8, "index-1 z=0 (BMS)"), (0, 6, "CONTROL z=0 m=6 (F4-linear [8,3,5]_4 exist)")]:
    types = [Z4] * z + [Z22] * (8 - z)
    t1 = time.time()
    ncodes, nfr, nodes, bad = run_family(types, m, 5, verify=True, max_codes=2000 if "CONTROL" in what else None)
    print(f"   {what:46s} types={tag(types)} m={m}: frames={nfr} nodes={nodes} codes={ncodes} "
          f"bad={bad} ({time.time()-t1:.1f}s)")
    if "CONTROL" in what:
        assert ncodes > 0 and bad == 0
    else:
        assert ncodes == 0

# independent route for (c) z=1 (Z4 site 0 with B-projection L_0):
#  * L_0 = 0: B itself is an additive (7, 2^6, 5)_4 code on the other sites -> enumerate (expect none);
#  * L_0 = point: B_0 = {b : b_0 = 0} (dim 5) punctured at site 0 is an additive (7, 2^5, 5)_4 code B', and
#    B = B_0 + <g> with g_0 != 0, so every word of g' + B' has weight >= 4: B' must have covering radius >= 4.
#    Covering radius is invariant under site permutations and per-site GL(2,2), and the enumeration below meets
#    every equivalence class, so "all listed B' have covering radius <= 3" proves the point case empty without
#    the 8-site DFS.
def site_weights(W, nsites, r=2):
    return sum(W[:, r * i:r * i + r].any(1) for i in range(nsites))


t1 = time.time()
n6, nfr, nodes, bad = run_family([Z22] * 7, 6, 5)
print(f"[indep] additive (7, 2^6, 5)_4: frames={nfr} nodes={nodes} codes={n6} ({time.time()-t1:.1f}s)")
assert n6 == 0
st_ = dict(nodes=0, frames=0, timed_out=False)
SP5 = S5.Space(2, 5, 2)
fr5 = S5.frame_reps(2, 5, [Z22] * 7, 5)
codes5 = list(S5.enum_codes(SP5, 5, [Z22] * 7, 5, fr5, time.time() + 600, st_))
assert not st_["timed_out"]
allv = np.array(list(itertools.product((0, 1), repeat=14)), dtype=np.int64)
radii = []
for ch in codes5:
    W = all_words(S5.code_generator_matrix(SP5, 5, [Z22] * 7, ch))
    assert site_weights(W[1:], 7).min() >= 5
    dist = np.full(allv.shape[0], 99)
    for w in W:
        dist = np.minimum(dist, site_weights(allv ^ w[None, :], 7))
    radii.append(int(dist.max()))
print(f"[indep] additive (7, 2^5, 5)_4: {len(codes5)} frame-classes (all d>=5 verified); covering radii "
      f"{sorted(set(radii))} -> max {max(radii)} (need >= 4 for a z=1 extension) ({time.time()-t1:.1f}s)")
assert max(radii) <= 3

# z = 2 by partial spreads: 6 lines pairwise complementary in F_2^6 / (P1 + P2) = F_2^4 would be needed
lines = [G for G in subspaces_rref(4, 2)]
spans = [frozenset(map(tuple, all_words(G))) for G in lines]
comp = np.array([[len(a & b) == 1 for b in spans] for a in spans])
best = 0


def clique(cur, cand):
    global best
    best = max(best, len(cur))
    for i, v in enumerate(cand):
        clique(cur + [v], [w for w in cand[i + 1:] if comp[v, w]])


clique([], list(range(len(lines))))
print(f"[z=2] max set of pairwise complementary lines in PG(3,2): {best} (< 6 needed) over {len(lines)} lines")
assert best == 5

# brute force vs DFS on n = 4, dmin = 3 (all types z, all m) -- existence must agree
print("[bf] n=4, dmin=3: brute force over all subspaces vs DFS (existence per family)")
for z in range(5):
    types = [Z4] * z + [Z22] * (4 - z)
    nb = sum(len(t) for t in types)
    for m in range(1, 5):
        if m > sum(len(t) for t in types[:2]):
            continue
        cnt_bf = 0
        offs = np.cumsum([0] + [len(t) for t in types])
        for G in subspaces_rref(nb, m):
            W = all_words(G)[1:]
            sw = sum(W[:, offs[i]:offs[i + 1]].any(1) for i in range(4))
            if sw.min() >= 3:
                cnt_bf += 1
        nd, _, _, _ = run_family(types, m, 3)
        print(f"   z={z} m={m}: brute-force codes={cnt_bf:6d}  DFS frame-classes={nd:4d}")
        assert (cnt_bf > 0) == (nd > 0)
print(f"ALL CHECKS PASSED ({time.time()-t0:.1f}s)")
