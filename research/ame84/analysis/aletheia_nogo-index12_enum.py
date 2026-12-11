"""aletheia nogo-index12: INDEPENDENT re-implementation (shares no code with strategies/r5s2.py) of the exhaustive
code-level checks behind the index-1/index-2 no-go for AME(8,4).

Objects.  An elementary abelian dual code X <= prod_i F_2^{r_i} (r_i = 1 for a Z4 site, whose 2-torsion is {0,2};
r_i = 2 for a Z2^2 site) of F_2-dimension m and minimum SITE distance >= dmin on n sites.

Geometric model (Blokhuis-Brouwer).  Fix a generator matrix G (m x sum r_i).  Site i gives L_i = column space of its
block (a subspace of F_2^m of dim <= r_i).  The codeword uG (u in F_2^m, u != 0) vanishes at site i iff u is
orthogonal to L_i.  Hence  d(X) >= dmin  <=>  every hyperplane u^perp contains at most n - dmin of the L_i
(this also forces rank G = m).

Exhaustiveness.  f = n - dmin + 1 sites form an information set of any such X (a word vanishing on f sites has
weight <= dmin - 1).  We take the first f sites as the frame: the projection of X onto the frame coordinates
(R = sum_{i<f} r_i bits) is an m-dim subspace I <= F_2^R.  Given I and a fixed basis K of I, X is the row space of
[K | G_rest] with G_rest uniquely determined, so X is determined by I and the column spaces L_i (i >= f) of
G_rest, which range over ALL subspaces of dim <= r_i.  Two reductions are used, both code equivalences that
preserve site weights: (1) the group  prod_{i<f} GL(r_i,2)  x  (permutations of equal-type frame sites)  acting on
I; we compute its orbits on the candidate I's by applying every group element explicitly (no normal forms);
(2) permutations of the non-frame sites of equal type: we require non-decreasing subspace index among them.
All non-frame sites in the families below are Z2^2 sites.

Families checked (n = 8, dmin = 5 unless stated):
  (c) z=2, m=6;  (c) z=1, m=6;  (b) z=1, m=7;  (b) z=0, m=7;  index-1 z=0, m=8;
  CONTROL z=0, m=6 (additive (8,2^6,5)_4 codes exist; stop after the first few, verify by brute force);
  LEMMA C: all additive (7,2^5,5)_4 codes (n=7, dmin=5, m=5) and their covering radius in (F_2^2)^7;
  SANITY: for small (n, dmin, types, m) the DFS leaf set WITHOUT reductions equals the set of configurations of all
  codes found by brute force over every subspace, and the reduced DFS agrees on existence.
Run:  py analysis\\aletheia_nogo-index12_enum.py   (output saved next to it as .out)
"""
import itertools
import math
import sys
import time

import numpy as np

sys.stdout.reconfigure(line_buffering=True)
T0 = time.time()


def popc(x):
    return bin(x).count("1")


def span(gens):
    s = {0}
    for g in gens:
        s |= {v ^ g for v in s}
    return frozenset(s)


def subspaces(m, rmax):
    """All subspaces of F_2^m (ints) of dim <= rmax, as frozensets, in a fixed order."""
    out = {frozenset({0}): 0}
    order = [frozenset({0})]
    layer = [frozenset({0})]
    for _ in range(rmax):
        nxt = []
        for S in layer:
            for v in range(1, 2 ** m):
                if v in S:
                    continue
                T = frozenset(S | {x ^ v for x in S})
                if T not in out:
                    out[T] = len(order)
                    order.append(T)
                    nxt.append(T)
        layer = nxt
    return order


def inc_row(S, m):
    """Boolean vector over hyperplanes u = 1..2^m-1: True iff S <= u^perp."""
    return np.array([all(popc(u & x) % 2 == 0 for x in S) for u in range(1, 2 ** m)], dtype=bool)


def rref_rows(rows, R):
    """Reduced row echelon form of a list of R-bit ints; returns tuple (canonical key)."""
    rows = [r for r in rows]
    piv_rows = []
    for bit in range(R - 1, -1, -1):
        p = None
        for i, r in enumerate(rows):
            if (r >> bit) & 1:
                p = i
                break
        if p is None:
            continue
        pr = rows.pop(p)
        rows = [r ^ pr if (r >> bit) & 1 else r for r in rows]
        piv_rows = [q ^ pr if (q >> bit) & 1 else q for q in piv_rows]
        piv_rows.append(pr)
    return tuple(sorted(piv_rows))


def all_subspaces_dim(R, m):
    """All m-dim subspaces of F_2^R, each as its RREF key (tuple of m basis ints): the annihilators of all
    (R-m)-dim subspaces D of the dual space (kernel computed by brute force over the 2^R vectors)."""
    c = R - m
    res = set()
    for D in subspaces(R, c):
        if len(D) != 2 ** c:
            continue
        ker = [v for v in range(2 ** R) if all(popc(v & h) % 2 == 0 for h in D)]
        basis = []
        for v in ker:
            if v and v not in span(basis):
                basis.append(v)
        assert len(basis) == m
        res.add(rref_rows(basis, R))
    return sorted(res)


def gl_mats(r):
    """GL(r,2) as list of r x r 0/1 matrices (rows)."""
    out = []
    for ent in itertools.product((0, 1), repeat=r * r):
        M = [ent[i * r:(i + 1) * r] for i in range(r)]
        if r == 1 and M[0][0] == 1:
            out.append(M)
        elif r == 2 and (M[0][0] * M[1][1] + M[0][1] * M[1][0]) % 2 == 1:
            out.append(M)
    return out


def frame_orbit_reps(ranks_f, types_f, m, reduce=True):
    """Orbit representatives of m-dim subspaces I <= F_2^R under prod GL(r_i) x perms of equal-type frame sites.
    Bits: site i occupies bits [off_i, off_i + r_i) counted from the most significant end."""
    R = sum(ranks_f)
    offs = np.cumsum([0] + ranks_f)
    cands = all_subspaces_dim(R, m)
    f = len(ranks_f)
    perms = [p for p in itertools.permutations(range(f)) if all(types_f[p[i]] == types_f[i] for i in range(f))]
    gls = [gl_mats(r) for r in ranks_f]

    def site_bits(v, i):
        # bits of site i as a list (MSB first)
        return [(v >> (R - 1 - (offs[i] + j))) & 1 for j in range(ranks_f[i])]

    def act(v, perm, gs):
        # new site i := g_i applied to old site perm[i]
        out = 0
        for i in range(f):
            b = site_bits(v, perm[i])
            g = gs[i]
            nb = [sum(b[k] * g[k][j] for k in range(len(b))) % 2 for j in range(len(b))]
            for j, bit in enumerate(nb):
                out |= bit << (R - 1 - (offs[i] + j))
        return out

    group = [(p, gs) for p in perms for gs in itertools.product(*gls)]
    if not reduce:
        return cands, len(cands), len(group)
    rep_of = {}
    reps = []
    for key in cands:
        if key in rep_of:
            continue
        reps.append(key)
        for p, gs in group:
            k2 = rref_rows([act(v, p, gs) for v in key], R)
            rep_of[k2] = key
    return reps, len(cands), len(group)


def colspace_of_block(key, i, ranks_f, m):
    """Basis rows of I (key, m ints of R bits) -> K (m x R); return column space (ints in F_2^m) of block i."""
    R = sum(ranks_f)
    off = sum(ranks_f[:i])
    cols = []
    for j in range(ranks_f[i]):
        bitpos = R - 1 - (off + j)
        c = 0
        for row_idx, row in enumerate(key):
            if (row >> bitpos) & 1:
                c |= 1 << (m - 1 - row_idx)
        cols.append(c)
    return span(cols)


def enumerate_codes(types, m, dmin, max_codes=None, reduce=True, order=True):
    """types: list of ranks r_i (1 or 2), first sites = frame.  Returns (#codes, #frame reps, #candidate I, nodes, codes)."""
    n = len(types)
    f = n - dmin + 1
    cap = n - dmin
    ranks_f = types[:f]
    if sum(ranks_f) < m:
        return 0, 0, 0, 0, []
    reps, ncand, gsz = frame_orbit_reps(ranks_f, ranks_f, m, reduce)
    subs = subspaces(m, max(types))
    dims = np.array([len(S).bit_length() - 1 for S in subs])
    INC = np.array([inc_row(S, m) for S in subs])               # (#subs, 2^m - 1)
    index = {S: i for i, S in enumerate(subs)}
    cand_by_r = {r: np.flatnonzero(dims <= r) for r in set(types)}
    st = {"nodes": 0}
    found = []
    keys = []
    cur_key = [None]

    def dfs(i, counts, chosen):
        st["nodes"] += 1
        if max_codes is not None and len(found) >= max_codes:
            return
        if i == n:
            found.append(list(chosen))
            keys.append(cur_key[0])
            return
        c = cand_by_r[types[i]]
        if order and i > f and types[i] == types[i - 1]:
            c = c[c >= chosen[-1]]
        full = counts >= cap
        if full.any():
            c = c[~INC[c][:, full].any(1)]
        for s in c:
            dfs(i + 1, counts + INC[s], chosen + [int(s)])
            if max_codes is not None and len(found) >= max_codes:
                return

    for key in reps:
        cur_key[0] = key
        chosen = [index[colspace_of_block(key, i, ranks_f, m)] for i in range(f)]
        counts = INC[chosen].sum(0).astype(np.int64)
        if counts.max() > cap:
            continue
        dfs(f, counts, chosen)
        if max_codes is not None and len(found) >= max_codes:
            break
    return len(found), len(reps), ncand, st["nodes"], (found, subs, keys)


def code_words(subs, chosen, types, m):
    """All 2^m codewords as tuples of per-site values (ints < 2^r_i) from the subspace choice."""
    # basis of each L_i -> coordinate functionals; codeword of u at site i = (u.b_1, ..., u.b_r)
    bases = []
    for si, r in zip(chosen, types):
        S = sorted(subs[si])
        basis = []
        for v in S:
            if v and v not in span(basis):
                basis.append(v)
        bases.append(basis + [0] * (r - len(basis)))
    words = []
    for u in range(2 ** m):
        w = []
        for basis in bases:
            val = 0
            for b in basis:
                val = (val << 1) | (popc(u & b) % 2)
            w.append(val)
        words.append(tuple(w))
    return words


def min_site_weight(words):
    return min(sum(1 for x in w if x) for w in words if any(w))


out = []
print("[enum] n=8, dmin=5 (types: 1 = Z4 site restricted to its 2-torsion, 2 = Z2^2 site)")
for name, types, m in [("(c) z=2 |B|=2^6", [1, 1, 2, 2, 2, 2, 2, 2], 6),
                       ("(c) z=1 |B|=2^6", [1, 2, 2, 2, 2, 2, 2, 2], 6),
                       ("(b) z=1 |A|=2^7", [1, 2, 2, 2, 2, 2, 2, 2], 7),
                       ("(b) z=0 |A|=2^7", [2] * 8, 7),
                       ("idx1 z=0 |S|=2^8", [2] * 8, 8)]:
    t1 = time.time()
    nc, nr, ncand, nodes, _ = enumerate_codes(types, m, 5)
    print(f"   {name:18s} m={m}: frame subspaces={ncand} orbit reps={nr} nodes={nodes} codes={nc} ({time.time()-t1:.1f}s)")
    assert nc == 0

t1 = time.time()
nc, nr, ncand, nodes, (codes, subs, _) = enumerate_codes([2] * 8, 6, 5, max_codes=50, reduce=False)
ok = all(min_site_weight(code_words(subs, ch, [2] * 8, 6)) >= 5 and
         len(set(code_words(subs, ch, [2] * 8, 6))) == 64 for ch in codes)
print(f"   CONTROL z=0 |B|=2^6 m=6: stopped after {nc} codes (exist, as expected); all verified d>=5, |B|=64 by brute "
      f"force: {ok} ({time.time()-t1:.1f}s)")
assert nc > 0 and ok

# ---------------------------------------------------------------- Lemma C: (7, 2^5, 5)_4 covering radius
t1 = time.time()
nc, nr, ncand, nodes, (codes, subs, _) = enumerate_codes([2] * 7, 5, 5)
allv = np.array(list(itertools.product(range(4), repeat=7)), dtype=np.int64)   # (F_2^2)^7 as values 0..3
radii = []
for ch in codes:
    W = np.array(code_words(subs, ch, [2] * 7, 5), dtype=np.int64)
    assert min_site_weight([tuple(w) for w in W]) >= 5 and len({tuple(w) for w in W}) == 32
    dist = np.full(allv.shape[0], 99)
    for w in W:
        dist = np.minimum(dist, (allv != w[None, :]).sum(1))
    radii.append(int(dist.max()))
print(f"[lemmaC] additive (7,2^5,5)_4: frame subspaces={ncand} orbit reps={nr} nodes={nodes} codes found={nc}; "
      f"covering radii in (F_2^2)^7: {sorted(set(radii))} ({time.time()-t1:.1f}s)")
assert nc > 0 and max(radii) <= 3

# ---------------------------------------------------------------- sanity: DFS leaf set == brute-force set (small n)
# Without orbit reduction and without site ordering, the DFS leaves must be exactly the configurations
# (frame projection I, column spaces L_i of the non-frame sites w.r.t. the RREF basis of I) of ALL codes with the
# given parameters, found here by brute force over every m-dim subspace of prod F_2^{r_i}.
print("[bf] exact leaf-set comparison, DFS (no reductions) vs brute force over all subspaces")
for n, dmin, types in [(4, 3, [2, 2, 2, 2]), (4, 3, [1, 2, 2, 2]), (4, 3, [1, 1, 2, 2]), (4, 3, [1, 1, 1, 2]),
                       (4, 3, [1, 1, 1, 1]), (5, 4, [1, 1, 2, 2, 2]), (5, 4, [1, 2, 2, 2, 2]), (5, 3, [1, 1, 1, 2, 2])]:
    nb = sum(types)
    offs = [0]
    for r in types:
        offs.append(offs[-1] + r)
    f = n - dmin + 1
    R = offs[f]
    for m in range(1, R + 1):
        if math.comb(2 ** nb - 1, m) > 600_000:
            continue
        site = lambda v, i: (v >> (nb - offs[i + 1])) & ((1 << types[i]) - 1)
        bf = set()
        seen = set()
        for gens in itertools.combinations(range(1, 2 ** nb), m):
            X = span(gens)
            if len(X) != 2 ** m or X in seen:
                continue
            seen.add(X)
            if min(sum(1 for i in range(n) if site(v, i)) for v in X if v) < dmin:
                continue
            frame = {v >> (nb - R): v for v in X}
            assert len(frame) == 2 ** m
            key = rref_rows([v >> (nb - R) for v in gens], R)
            rows = [frame[k] for k in key]
            Ls = []
            for i in range(f, n):
                cols = []
                for j in range(types[i]):
                    c = 0
                    for ridx, x in enumerate(rows):
                        if (site(x, i) >> (types[i] - 1 - j)) & 1:
                            c |= 1 << (m - 1 - ridx)
                    cols.append(c)
                Ls.append(span(cols))
            bf.add((key, tuple(Ls)))
        nd, _, _, _, (leaves, subs, keys) = enumerate_codes(types, m, dmin, reduce=False, order=False)
        dfs_set = {(k, tuple(subs[c] for c in ch[f:])) for k, ch in zip(keys, leaves)}
        nr_ = enumerate_codes(types, m, dmin)[0]
        print(f"   n={n} dmin={dmin} types={types} m={m}: brute-force configs={len(bf)} DFS leaves={nd} "
              f"(distinct {len(dfs_set)}) equal={bf == dfs_set}; with reductions: {nr_} leaves")
        assert bf == dfs_set and nd == len(dfs_set) and (nr_ > 0) == (nd > 0) and nr_ <= nd
print(f"ALL CHECKS PASSED ({time.time()-T0:.1f}s)")
