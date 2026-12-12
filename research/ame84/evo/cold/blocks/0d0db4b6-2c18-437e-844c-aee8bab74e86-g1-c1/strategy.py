"""r6s2: exhaustive isomorphism classification of index-d additive OA supports D = B^perp + per-class block solve.

Lineage r5s2 (which enumerated index 1/2 supports; its control run showed that additive (8,2^6,5)_4 codes with
z = 0 exist, i.e. index-4 supports, which nobody had solved on).

Family (generic in (n, d), d = p^e, k = n//2, f = n-k-1).  Per-site group G = (Z_p)^e (z = 0: no Z_{p^2} sites).
Dual code B <= (F_p^e)^n with |B| = p^m, m = e*f, min site-distance >= k+1, so D = B^perp is an additive OA of
strength k and index d (|D| = d^(k+1)).  Geometric picture (Blokhuis-Brouwer): a generator matrix of B gives per
site a subspace L_i <= V = F_p^m (dim <= e); d(B) >= k+1 <=> every hyperplane of V contains <= f of the L_i.

Enumeration (exact, exhaustive, no randomness).  A frame is an ordered f-set of sites whose L_i are e-dimensional
and form a direct sum V; S is a frame <=> no codeword of B has support exactly the complement of S (|S^c| = k+1).
A frame-free code needs A_{k+1}(B) >= (p-1) C(n,k+1); `frame_free_possible` excludes that with the MacWilliams
LP over integers (for (8,4) and (6,4) it is excluded; for the other suite cases by counting).  So WLOG sites 0..f-1
are the standard frame, and the k+1 remaining sites are any subspaces of dim <= e (sorted, interchangeable),
the first of them an orbit representative of the frame stabiliser GL(e,p)^f x| S_f (candidates ranked by orbit).
Each leaf gets a canonical form: min over every ordered frame S of the configuration and every block-diagonal
h in GL(e,p)^f of the sorted tuple of the images (h g_S) L_i of the other sites (g_S maps the frame to standard).
Equal canonical forms <=> equivalent codes (code equivalence = GL(m,p) x S_n x per-site GL(e,p)).

Block structure.  For a cut T (|T| = k), A_T = D cap {supp in T}, B_T = D cap {supp in T^c}; D is a disjoint
union of cosets of A_T + B_T and every flattening restricted to D is a direct sum of full |A_T| x |B_T| blocks
(K_{d,d} for n even).  psi = sum_{x in D} c(x)|x> is AME iff d^k X X^dag = I for every block X of every cut.

Search path (all (n, d)): random dives through the same frame-normalised DFS tree (CodeStream), deduped by a code
invariant (code_invariant); the full canonical classification (classify) is kept for offline analysis only, since
for (8,4) it needs ~1.37M labelled leaves x ~1-3 s of canonical forms per class.
Solve per support (continuous, from random unimodular phases; quadratic = stabilizer phases are measure zero and
ruled out by BMS): (1) phase-only L-BFGS (|c| = |D|^-1/2: every block
must be a complex Hadamard; for d=4 the one-parameter family F4(a)), (2) release moduli (full complex c on D),
L-BFGS, (3) Levenberg-Marquardt polish with the exact block Jacobian (relative tolerance, max_err < 1e-12
reachable).  Classes are cycled; every restart runs to stationarity.  Returns the lowest-max_err state (None if
no code exists, rule E).
"""
import itertools
import math
import os
import time

import numpy as np

NAME = "0d0db4b6-2c18-437e-844c-aee8bab74e86-g1-c1"
PARENT = "8fde7cb1-5dbd-4532-9026-a83394b69df5"
IDEA = "Replace the fixed eighth-power cleanup with a temperature-annealed smooth-max objective and an L2 anchor, progressively emphasizing the active worst cuts without hard switching."


# ----------------------------------------------------------------------------- finite-field linear algebra
def _factor_pe(d):
    for p in range(2, d + 1):
        if d % p == 0:
            e, q = 0, d
            while q % p == 0:
                q //= p
                e += 1
            return (p, e) if q == 1 else (None, None)
    return None, None


def _rank(Mx, p):
    A = np.array(Mx, dtype=np.int64) % p
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        if r == rows:
            break
        nz = np.flatnonzero(A[r:, c])
        if nz.size == 0:
            continue
        i = r + nz[0]
        if i != r:
            A[[r, i]] = A[[i, r]]
        A[r] = (A[r] * pow(int(A[r, c]), -1, p)) % p
        for j in range(rows):
            if j != r and A[j, c]:
                A[j] = (A[j] - A[j, c] * A[r]) % p
        r += 1
    return r


def _inv(Mx, p):
    m = Mx.shape[0]
    A = np.concatenate([np.array(Mx, dtype=np.int64) % p, np.eye(m, dtype=np.int64)], axis=1)
    for c in range(m):
        i = c + np.flatnonzero(A[c:, c])[0]
        if i != c:
            A[[c, i]] = A[[i, c]]
        A[c] = (A[c] * pow(int(A[c, c]), -1, p)) % p
        for j in range(m):
            if j != c and A[j, c]:
                A[j] = (A[j] - A[j, c] * A[c]) % p
    return A[:, m:]


def _kernel(H, p):
    """Basis rows of {x : H x = 0 mod p}."""
    A = np.array(H, dtype=np.int64) % p
    rows, cols = A.shape
    piv, r = [], 0
    for c in range(cols):
        if r == rows:
            break
        nz = np.flatnonzero(A[r:, c])
        if nz.size == 0:
            continue
        i = r + nz[0]
        if i != r:
            A[[r, i]] = A[[i, r]]
        A[r] = (A[r] * pow(int(A[r, c]), -1, p)) % p
        for j in range(rows):
            if j != r and A[j, c]:
                A[j] = (A[j] - A[j, c] * A[r]) % p
        piv.append(c)
        r += 1
    free = [c for c in range(cols) if c not in piv]
    K = np.zeros((len(free), cols), dtype=np.int64)
    for t, fc in enumerate(free):
        K[t, fc] = 1
        for i, pc in enumerate(piv):
            K[t, pc] = (-A[i, fc]) % p
    return K


def _gl(e, p):
    out = []
    for ent in itertools.product(range(p), repeat=e * e):
        g = np.array(ent, dtype=np.int64).reshape(e, e)
        if _rank(g, p) == e:
            out.append(g)
    return out


def _kraw(j, w, n, q):
    return sum((-1) ** s * (q - 1) ** (j - s) * math.comb(w, s) * math.comb(n - w, j - s) for s in range(j + 1))


def frame_free_possible(n, k, p, m, d):
    """Can an additive (n, p^m, >=k+1)_d code have A_{k+1} >= (p-1) C(n,k+1)?  Integer MacWilliams feasibility by
    exhaustive search over weight distributions (A_w multiples of p-1).  False => every code has a frame."""
    need = (p - 1) * math.comb(n, k + 1)
    tot = p ** m - 1
    if need > tot:
        return False
    ws = list(range(k + 1, n + 1))
    unit = p - 1
    T = tot // unit

    def rec(i, left, acc):
        if i == len(ws) - 1:
            yield acc + [left]
            return
        lo = need // unit if i == 0 else 0
        for a in range(lo, left + 1):
            yield from rec(i + 1, left - a, acc + [a])

    for dist in rec(0, T, []):
        A = {w: a * unit for w, a in zip(ws, dist)}
        ok = True
        for j in range(1, n + 1):
            v = _kraw(j, 0, n, d) + sum(A[w] * _kraw(j, w, n, d) for w in ws)
            if v < 0 or v % (p ** m):
                ok = False
                break
        if ok:
            return True
    return False


# ----------------------------------------------------------------------------- geometry of V = F_p^m
class Geo:
    def __init__(self, p, m, e):
        self.p, self.m, self.e = p, m, e
        N = p ** m
        self.N = N
        self.V = np.array(list(itertools.product(range(p), repeat=m)), dtype=np.int64)
        self.pw = p ** np.arange(m - 1, -1, -1)
        # subspaces of dim <= e, stored as sorted element-index tuples
        subs = {(0,): np.zeros((0, m), dtype=np.int64)}
        layer = dict(subs)
        coef_cache = {}
        for r in range(e):
            nxt = {}
            for el, basis in layer.items():
                es = set(el)
                for v in range(1, N):
                    if v in es:
                        continue
                    nb = np.vstack([basis, self.V[v]])
                    rr = nb.shape[0]
                    if rr not in coef_cache:
                        coef_cache[rr] = np.array(list(itertools.product(range(p), repeat=rr)), dtype=np.int64)
                    key = tuple(sorted(set((((coef_cache[rr] @ nb) % p) @ self.pw).tolist())))
                    if key not in subs and key not in nxt:
                        nxt[key] = nb
            subs.update(nxt)
            layer = nxt
        keys = sorted(subs, key=lambda t: (len(t), t))
        self.keys = keys
        self.bases = [subs[t] for t in keys]
        self.dims = np.array([b.shape[0] for b in self.bases])
        self.sid = {t: i for i, t in enumerate(keys)}
        smax = max(len(t) for t in keys)
        self.E = np.zeros((len(keys), smax), dtype=np.int64)        # padded with the zero vector
        for i, t in enumerate(keys):
            self.E[i, :len(t)] = t
        hyp = [u for u in range(1, N) if self.V[u][np.flatnonzero(self.V[u])[0]] == 1]
        self.H = self.V[hyp]
        # inc[s, h] = subspace s lies in hyperplane h
        inc = np.ones((len(keys), len(hyp)), dtype=bool)
        for i, b in enumerate(self.bases):
            if b.shape[0]:
                inc[i] = ((b @ self.H.T) % p == 0).all(axis=0)
        self.inc = inc

    def perm_of(self, g):
        """Vector-index permutation of x -> g x (g: m x m)."""
        img = (self.V @ g.T) % self.p
        return img @ self.pw

    def key_of_elements(self, els):
        return tuple(sorted(set(int(x) for x in els)))


def _std_frame(geo, f):
    e, m = geo.e, geo.m
    out = []
    for j in range(f):
        b = np.zeros((e, m), dtype=np.int64)
        for t in range(e):
            b[t, e * j + t] = 1
        coef = np.array(list(itertools.product(range(geo.p), repeat=e)), dtype=np.int64)
        out.append(geo.sid[tuple(sorted(set((((coef @ b) % geo.p) @ geo.pw).tolist())))])
    return out


def _frame_stab_gens(geo, f):
    """Generators of GL(e,p)^f x| S_f acting on V (as m x m matrices)."""
    p, e, m = geo.p, geo.e, geo.m
    gens = []
    gl = _gl(e, p)
    # generators of GL(e,p): use all elements (small) on block 0, plus block transpositions
    for g in gl:
        M = np.eye(m, dtype=np.int64)
        M[:e, :e] = g
        gens.append(M)
    for j in range(f - 1):
        P = np.zeros((m, m), dtype=np.int64)
        order = list(range(f))
        order[j], order[j + 1] = order[j + 1], order[j]
        for a, b in enumerate(order):
            P[e * a:e * a + e, e * b:e * b + e] = np.eye(e, dtype=np.int64)
        gens.append(P)
    return gens


def _orbits(geo, gens):
    n_sub = len(geo.keys)
    perms = [geo.perm_of(g) for g in gens]
    orb = -np.ones(n_sub, dtype=np.int64)
    r = 0
    for s in range(n_sub):
        if orb[s] >= 0:
            continue
        orb[s] = r
        stack = [s]
        while stack:
            t = stack.pop()
            for pm in perms:
                u = geo.sid[geo.key_of_elements(pm[geo.E[t]])]
                if orb[u] < 0:
                    orb[u] = r
                    stack.append(u)
        r += 1
    return orb


def enumerate_codes(n, k, p, e, deadline=None, stats=None):
    """All frame-normalised configurations (lists of n subspace ids) of additive (n, p^m, >=k+1) codes, z = 0."""
    f = n - k - 1
    m = e * f
    geo = Geo(p, m, e)
    frame = _std_frame(geo, f)
    cap = f
    counts0 = geo.inc[frame].sum(axis=0).astype(np.int64)
    if (counts0 > cap).any():
        return geo, []
    orb = _orbits(geo, _frame_stab_gens(geo, f))
    n_sub = len(geo.keys)
    order = np.lexsort((np.arange(n_sub), orb))      # rank by (orbit, index)
    rank = np.empty(n_sub, dtype=np.int64)
    rank[order] = np.arange(n_sub)
    reps = []
    seen = set()
    for s in order:
        if orb[s] not in seen:
            seen.add(orb[s])
            reps.append(s)
    inc_o = geo.inc[order]
    free = n - f
    leaves = []
    nodes = [0]
    n_h = inc_o.shape[1]
    hyps_of = [np.flatnonzero(inc_o[c]).tolist() for c in range(n_sub)]
    in_h = [0] * n_h                                              # bitset over ranked candidates per hyperplane
    for c in range(n_sub):
        for h in hyps_of[c]:
            in_h[h] |= 1 << c
    all_bits = (1 << n_sub) - 1

    def rec(start, counts, allowed, chosen):
        nodes[0] += 1
        if (nodes[0] & 4095) == 0 and deadline is not None and time.time() > deadline:
            raise TimeoutError
        if len(chosen) == free:
            leaves.append(frame + [int(order[c]) for c in chosen])
            return
        cand = (allowed >> start) << start
        while cand:
            low = cand & -cand
            c = low.bit_length() - 1
            cand ^= low
            nc = list(counts)
            al = allowed
            for h in hyps_of[c]:
                nc[h] += 1
                if nc[h] == cap:
                    al &= ~in_h[h]
                elif nc[h] > cap:
                    al = -1
                    break
            if al != -1:
                rec(c, nc, al, chosen + [c])

    base_allowed = all_bits
    for h in range(n_h):
        if counts0[h] >= cap:
            base_allowed &= ~in_h[h]
    for s in reps:
        c0 = int(rank[s])
        if not (base_allowed >> c0) & 1:
            continue
        nc = [int(x) for x in counts0]
        al = base_allowed
        bad = False
        for h in hyps_of[c0]:
            nc[h] += 1
            if nc[h] == cap:
                al &= ~in_h[h]
            elif nc[h] > cap:
                bad = True
        if not bad:
            rec(c0, nc, al, [c0])
    if stats is not None:
        stats["nodes"] = nodes[0]
        stats["labelled"] = len(leaves)
        stats["n_sub"] = n_sub
    return geo, leaves


class CodeStream:
    """Random dives through the same frame-normalised DFS tree as enumerate_codes (identical pruning and orbit-rep
    symmetry breaking), so every yielded leaf is a valid frame-normalised code and every leaf has positive
    probability.  Used by search() on every (n, d): the full canonical classification of the (8,4) tree (1.37M
    labelled leaves, ~1-3 s of canonical forms per class) does not fit a runner budget, so search() dedupes leaves
    by a code invariant instead and reports how many distinct invariants it solved on."""

    def __init__(self, n, k, p, e):
        self.f = f = n - k - 1
        self.free = n - f
        self.geo = geo = Geo(p, e * f, e)
        self.frame = _std_frame(geo, f)
        self.cap = f
        self.counts0 = geo.inc[self.frame].sum(axis=0).astype(np.int64)
        self.dead = bool((self.counts0 > f).any())
        orb = _orbits(geo, _frame_stab_gens(geo, f))
        n_sub = len(geo.keys)
        self.order = np.lexsort((np.arange(n_sub), orb))
        seen, reps = set(), []
        for s in self.order:
            if orb[s] not in seen:
                seen.add(orb[s])
                reps.append(int(s))
        rank = np.empty(n_sub, dtype=np.int64)
        rank[self.order] = np.arange(n_sub)
        self.rep_ranks = [int(rank[s]) for s in reps]
        inc_o = geo.inc[self.order]
        self.hyps_of = [np.flatnonzero(inc_o[c]) for c in range(n_sub)]
        self.n_sub = n_sub
        self.exhausted_tries = 0

    def dive(self, rng, tries=200):
        """One random root-to-leaf path (ranked candidates non-decreasing); None after `tries` dead ends."""
        f, cap = self.f, self.cap
        for _ in range(tries):
            counts = self.counts0.copy()
            chosen = []
            lo = 0
            c0 = self.rep_ranks[rng.integers(len(self.rep_ranks))]
            ok = True
            c = c0
            while True:
                h = self.hyps_of[c]
                counts[h] += 1
                if (counts[h] > cap).any():
                    ok = False
                    break
                chosen.append(c)
                if len(chosen) == self.free:
                    break
                full = counts >= cap
                cand = [x for x in range(c, self.n_sub) if not full[self.hyps_of[x]].any()]
                if not cand:
                    ok = False
                    break
                c = cand[rng.integers(len(cand))]
            if ok:
                return self.frame + [int(self.order[x]) for x in chosen]
        return None


def code_invariant(geo, conf, n, d):
    """Equivalence invariant: weight distributions of B and D=B^perp, and the sorted multiset over all k-sets T of
    the weight profile of the order-|A_T| subgroup A_T of D supported in T."""
    p, e = geo.p, geo.e
    Gm, K, X = support_from_conf(geo, conf, n, d)
    coefB = np.array(list(itertools.product(range(p), repeat=Gm.shape[0])), dtype=np.int64)
    Bw = ((coefB @ Gm) % p).reshape(-1, n, e).any(axis=2)
    Dw = X.reshape(len(X), n, e).any(axis=2)
    wd = np.bincount(Dw.sum(1), minlength=n + 1)
    wb = np.bincount(Bw.sum(1), minlength=n + 1)
    k = n // 2
    prof = []
    for T in itertools.combinations(range(n), k):
        Tc = [i for i in range(n) if i not in T]
        inT = ~Dw[:, Tc].any(axis=1)
        prof.append(tuple(sorted(Dw[inT].sum(1).tolist())))
    prof.sort()
    return (tuple(wd.tolist()), tuple(wb.tolist()), tuple(prof)), X


_HS_CACHE = {}


def _block_diag_gl(p, e, f):
    key = (p, e, f)
    if key not in _HS_CACHE:
        gl = _gl(e, p)
        m = e * f
        hs = []
        for combo in itertools.product(range(len(gl)), repeat=f):
            Hm = np.zeros((m, m), dtype=np.int64)
            for j, gi in enumerate(combo):
                Hm[e * j:e * j + e, e * j:e * j + e] = gl[gi]
            hs.append(Hm)
        _HS_CACHE[key] = np.array(hs)
    return _HS_CACHE[key]


def _sub_keys(geo):
    smax = geo.E.shape[1]
    wN = geo.N ** np.arange(smax - 1, -1, -1, dtype=np.int64)
    keys = np.sort(geo.E, axis=1) @ wN
    o = np.argsort(keys)
    return wN, keys[o], o


def pack_ids(ids, n_sub):
    """Injective int64 code of a sorted tuple of subspace ids."""
    v = 0
    for x in sorted(ids):
        v = v * n_sub + int(x)
    return v


def all_forms(geo, conf, f):
    """All frame-normalised forms of conf: for every ordered frame S of conf and every h in GL(e,p)^f, the packed
    sorted ids of the images (h g_S) L_i of the non-frame sites.  Two configurations are equivalent iff the
    (frame-0..f-1) form of one lies in all_forms of the other; min(all_forms) is a canonical form."""
    p, e, m = geo.p, geo.e, geo.m
    n = len(conf)
    n_sub = len(geo.keys)
    wN, skeys, sorder = _sub_keys(geo)
    full_sites = [i for i in range(n) if geo.dims[conf[i]] == e]
    hs = _block_diag_gl(p, e, f)
    out = []
    for S in itertools.permutations(full_sites, f):
        Bm = np.concatenate([geo.bases[conf[s]] for s in S], axis=0)   # rows: basis vectors, frame order
        if _rank(Bm, p) < m:
            continue
        gS = _inv(Bm.T, p)                                       # gS @ Bm.T = I  (maps frame to standard)
        G = np.einsum("hij,jk->hik", hs, gS) % p                 # (nh, m, m)
        others = [i for i in range(n) if i not in S]
        ids = []
        for i in others:
            els = geo.V[geo.E[conf[i]]]                          # (smax, m) (padding = zero vector)
            img = np.einsum("hij,sj->hsi", G, els) % p
            key = np.sort(img @ geo.pw, axis=1) @ wN
            ids.append(sorder[np.searchsorted(skeys, key)])
        K = np.sort(np.stack(ids, axis=1), axis=1)               # (nh, n-f)
        code = np.zeros(len(K), dtype=np.int64)
        for j in range(K.shape[1]):
            code = code * n_sub + K[:, j]
        out.append(code)
    return np.unique(np.concatenate(out))


def classify(n, d, deadline=None, log=None):
    p, e = _factor_pe(d)
    k = n // 2
    f = n - k - 1
    info = {"p": p, "e": e, "k": k, "f": f, "m": (e or 0) * f}
    if p is None or f < 1:
        return info, None, []
    info["frame_free_possible"] = frame_free_possible(n, k, p, e * f, d)
    st = {}
    geo, leaves = enumerate_codes(n, k, p, e, deadline=deadline, stats=st)
    info.update(st)
    n_sub = len(geo.keys)
    codes = np.array([pack_ids(c[f:], n_sub) for c in leaves], dtype=np.int64)
    uc, first = np.unique(codes, return_index=True)
    alive = np.ones(len(uc), dtype=bool)
    classes = []
    sizes = []
    while alive.any():
        i = int(np.flatnonzero(alive)[0])
        conf = leaves[first[i]]
        forms = all_forms(geo, conf, f)
        hit = alive & np.isin(uc, forms)
        assert hit[i]
        alive &= ~hit
        classes.append((int(forms[0]), conf))
        sizes.append(int(hit.sum()))
    info["classes"] = len(classes)
    info["class_leaf_counts"] = sizes
    classes.sort()
    return info, geo, [c for _, c in classes]


# ----------------------------------------------------------------------------- support and block structure
def support_from_conf(geo, conf, n, d):
    p, e, m = geo.p, geo.e, geo.m
    Gm = np.zeros((m, e * n), dtype=np.int64)
    for i, s in enumerate(conf):
        b = geo.bases[s]
        for t in range(b.shape[0]):
            Gm[:, e * i + t] = b[t]
    K = _kernel(Gm, p)                                           # basis of D (rows, length e*n)
    coef = np.array(list(itertools.product(range(p), repeat=K.shape[0])), dtype=np.int64)
    X = (coef @ K) % p                                           # elements of D, (|D|, e n)
    return Gm, K, X


def _sym(X, n, e, p):
    """site symbols (|X|, n) in 0..d-1."""
    w = p ** np.arange(e - 1, -1, -1)
    return (X.reshape(len(X), n, e) * w).sum(axis=2)


def build_blocks(X, n, d, p, e, cuts):
    """For each cut: array (nb, a, b) of indices into X such that the flattening restricted to D is block-diagonal."""
    k = len(cuts[0][0])
    Sym = _sym(X, n, e, p)
    flat = np.ravel_multi_index(Sym.T, (d,) * n)
    pos = -np.ones(d ** n, dtype=np.int64)
    pos[flat] = np.arange(len(X))
    out = []
    for T, Tc in cuts:
        zT = (Sym[:, T] == 0).all(axis=1)
        zTc = (Sym[:, Tc] == 0).all(axis=1)
        A = X[zTc]                                               # supported in T
        B = X[zT]                                                # supported in T^c
        a, b = len(A), len(B)
        AB = (A[:, None, :] + B[None, :, :]) % p                 # (a, b, en)
        seen = np.zeros(len(X), dtype=bool)
        blocks = []
        for x in range(len(X)):
            if seen[x]:
                continue
            el = (X[x][None, None, :] + AB) % p
            s = _sym(el.reshape(a * b, -1), n, e, p)
            ix = pos[np.ravel_multi_index(s.T, (d,) * n)]
            assert (ix >= 0).all()
            seen[ix] = True
            blocks.append(ix.reshape(a, b))
        blk = np.array(blocks)
        assert seen.all() and len(np.unique(blk)) == len(X)
        # row-orientation check: rows of a block differ only on T, columns only on T^c
        out.append(blk)
    return out, flat


# ----------------------------------------------------------------------------- objective on a support
class BlockProblem:
    def __init__(self, blocks, k, d, ncoef):
        self.s = float(d ** k)
        self.D = d ** k
        self.ncoef = ncoef
        self.groups = {}
        for ci, blk in enumerate(blocks):
            self.groups.setdefault(blk.shape[1:], []).append((ci, blk))
        self.G = []
        for shp, lst in self.groups.items():
            idx = np.concatenate([b for _, b in lst], axis=0)
            cut_of = np.concatenate([np.full(len(b), ci) for ci, b in lst])
            self.G.append((idx, cut_of))
        self.ncut = len(blocks)

    def eval(self, c, grad=True, w=None):
        """L = sum over blocks of w[cut] * ||s X X^+ - I||_F^2 (w = 1 by default)."""
        s = self.s
        L = 0.0
        percut = np.zeros(self.ncut)
        g = np.zeros(self.ncoef, dtype=complex) if grad else None
        for idx, cut_of in self.G:
            Xb = c[idx]
            a = idx.shape[1]
            R = s * np.einsum("gij,gkj->gik", Xb, Xb.conj()) - np.eye(a)
            r2 = (np.abs(R) ** 2).sum(axis=(1, 2))
            wb = np.ones(len(r2)) if w is None else w[cut_of]
            L += (wb * r2).sum()
            percut += np.bincount(cut_of, r2, minlength=self.ncut)
            if grad:
                GX = 4 * s * np.einsum("gik,gkj->gij", R, Xb) * wb[:, None, None]
                fi = idx.ravel()
                g += np.bincount(fi, GX.real.ravel(), minlength=self.ncoef)
                g += 1j * np.bincount(fi, GX.imag.ravel(), minlength=self.ncoef)
        errs = np.sqrt(percut / self.D)
        return L, g, errs

    def normal_eq(self, c):
        """Gauss-Newton normal matrix J^T J and J^T r in real coordinates [Re c, Im c]."""
        s = self.s
        P = 2 * self.ncoef
        Hm = np.zeros(P * P)
        gr = np.zeros(P)
        for idx, _ in self.G:
            Xb = c[idx]
            G_, a, b = idx.shape
            R = s * np.einsum("gij,gkj->gik", Xb, Xb.conj()) - np.eye(a)
            eye = np.eye(a)
            T1 = np.einsum("pi,gqj->gpqij", eye, Xb.conj())
            T2 = np.einsum("qi,gpj->gpqij", eye, Xb)
            Jre = s * (T1 + T2)
            Jim = s * (1j * T1 - 1j * T2)
            Jc = np.concatenate([Jre.reshape(G_, a * a, a * b), Jim.reshape(G_, a * a, a * b)], axis=2)
            J = np.concatenate([Jc.real, Jc.imag], axis=1)       # (G, 2a^2, 2ab)
            rv = np.concatenate([R.real.reshape(G_, -1), R.imag.reshape(G_, -1)], axis=1)
            JtJ = np.einsum("gki,gkj->gij", J, J)
            Jtr = np.einsum("gki,gk->gi", J, rv)
            pi = np.concatenate([idx.reshape(G_, -1), idx.reshape(G_, -1) + self.ncoef], axis=1)
            lin = (pi[:, :, None] * P + pi[:, None, :]).ravel()
            Hm += np.bincount(lin, JtJ.ravel(), minlength=P * P)
            gr += np.bincount(pi.ravel(), Jtr.ravel(), minlength=P)
        return Hm.reshape(P, P), gr


# ----------------------------------------------------------------------------- search
def search(problem, rng, budget_s, log):
    from scipy.optimize import minimize

    t0 = time.time()
    n, d = problem.n, problem.d
    k = problem.k
    last = [0.0]
    best = {"err": np.inf, "psi": None}
    state = {"restart": 0, "cls": -1, "stage": "init", "gn": float("nan")}

    def do_log(errs=None, force=False, **extra):
        now = time.time()
        if not force and now - last[0] < 2.0:
            return
        last[0] = now
        rec = {"max_err": float(errs.max()) if errs is not None else float("nan"),
               "best_max_err": float(best["err"]), "restart": state["restart"], "class": state["cls"],
               "stage": state["stage"], "grad_norm": state["gn"]}
        if errs is not None:
            rec["sum2"] = float(2 * (errs ** 2).sum())
        rec.update(extra)
        log(rec)

    p, e = _factor_pe(d)
    if p is None or n - k - 1 < 1:
        do_log(force=True, enum="no elementary-abelian family")
        return None
    cs = CodeStream(n, k, p, e)
    geo = cs.geo
    do_log(force=True, n_sub=cs.n_sub, rep_orbits=len(cs.rep_ranks), frame_dead=cs.dead,
           enum_s=round(time.time() - t0, 2))
    if cs.dead:
        return None
    sup = []
    invs = {}
    n_dives = [0, 0]                                             # dives, consecutive dives without a new invariant

    def new_support():
        while n_dives[1] < 60 and time.time() < t0 + budget_s - 1:
            conf = cs.dive(rng)
            n_dives[0] += 1
            if conf is None:
                n_dives[1] = 60
                break
            inv, X = code_invariant(geo, conf, n, d)
            if inv in invs:
                n_dives[1] += 1
                continue
            n_dives[1] = 0
            blocks, flat = build_blocks(X, n, d, p, e, problem.cuts)
            invs[inv] = len(sup)
            sup.append((BlockProblem(blocks, k, d, len(X)), flat))
            return len(sup) - 1
        return None

    def to_state(ci, c):
        psi = np.zeros(d ** n, dtype=complex)
        psi[sup[ci][1]] = c
        return (psi / np.linalg.norm(psi)).reshape((d,) * n)

    def consider(ci, c, errs):
        """Engine metric is on the normalised state: re-evaluate c/|c| (the block objectives leave |c| free)."""
        nrm = float(np.linalg.norm(c))
        if nrm > 0 and abs(nrm - 1) > 1e-13:
            errs = sup[ci][0].eval(c / nrm, grad=False)[2]
        me = float(errs.max())
        if me < best["err"]:
            best["err"] = me
            best["psi"] = to_state(ci, c)
        return errs

    deadline = t0 + budget_s
    while time.time() < deadline - 0.5:
        ci = new_support()
        fresh = ci is not None
        if ci is None:
            if not sup:
                do_log(force=True, enum="no code found by dives", dives=n_dives[0])
                return None
            ci = int(rng.integers(len(sup)))
        state["cls"] = int(ci)
        do_log(force=True, supports=len(sup), dives=n_dives[0], new_class=int(fresh))
        bp, _ = sup[ci]
        Nc = bp.ncoef
        amp = 1.0 / math.sqrt(Nc)
        th = rng.uniform(0, 2 * np.pi, Nc)
        radial_seed = rng.random() < 0.5
        if radial_seed:
            # A radial kick escapes the phase-only critical manifolds while keeping
            # the same norm and leaving the phase stage as a generic fallback.
            radial = np.exp(rng.normal(0.0, 0.75, Nc))
            c = radial * np.exp(1j * th)
            c /= np.linalg.norm(c)
        else:
            c = amp * np.exp(1j * th)
        state["stage"] = "phase" if not radial_seed else "radial"
        L, g, errs = bp.eval(c, grad=False)
        do_log(consider(ci, c, errs), force=True, start=1, radial_seed=int(radial_seed))

        def fph(x):
            cc = amp * np.exp(1j * x)
            L, g, errs = bp.eval(cc)
            gt = np.real(np.conj(g) * 1j * cc)
            state["gn"] = float(np.linalg.norm(gt))
            do_log(consider(ci, cc, errs))
            if time.time() > deadline:
                raise TimeoutError
            return L, gt

        if not radial_seed:
            try:
                res = minimize(fph, th, jac=True, method="L-BFGS-B",
                               options={"maxiter": 20000, "maxcor": 30, "ftol": 1e-16, "gtol": 1e-12})
                th = res.x
            except TimeoutError:
                break
            c = amp * np.exp(1j * th)
        state["stage"] = "full"

        def ffull(x):
            cc = x[:Nc] + 1j * x[Nc:]
            L, g, errs = bp.eval(cc)
            state["gn"] = float(np.linalg.norm(g))
            do_log(consider(ci, cc, errs))
            if time.time() > deadline:
                raise TimeoutError
            return L, np.concatenate([g.real, g.imag])

        try:
            res = minimize(ffull, np.concatenate([c.real, c.imag]), jac=True, method="L-BFGS-B",
                           options={"maxiter": 20000, "maxcor": 30, "ftol": 1e-16, "gtol": 1e-12})
            c = res.x[:Nc] + 1j * res.x[Nc:]
        except TimeoutError:
            break
        # Levenberg-Marquardt polish (exact block Jacobian)
        if 2 * Nc <= 4096:
            state["stage"] = "lm"
            lam = 1e-3
            L, _, errs = bp.eval(c, grad=False)
            for it in range(200):
                if time.time() > deadline or errs.max() < 1e-13:
                    break
                Hm, gr = bp.normal_eq(c)
                state["gn"] = float(np.linalg.norm(gr))
                improved = False
                for _ in range(8):
                    A = Hm + lam * (np.diag(np.diag(Hm)) + 1e-12 * np.eye(len(gr)))
                    try:
                        step = np.linalg.solve(A, -gr)
                    except np.linalg.LinAlgError:
                        lam *= 10
                        continue
                    cn = c + step[:Nc] + 1j * step[Nc:]
                    Ln, _, en = bp.eval(cn, grad=False)
                    if Ln < L:
                        c, L, errs = cn, Ln, en
                        lam = max(lam / 3, 1e-12)
                        improved = True
                        break
                    lam *= 10
                do_log(consider(ci, c, errs))
                if not improved or lam > 1e8:
                    break
        L, _, errs = bp.eval(c, grad=False)
        if errs.max() > 1e-12:
            # Continuation toward minimax: softmax weights track the active cuts while
            # retaining a mean-square anchor early in the schedule.
            state["stage"] = "smooth_max"
            x0 = np.concatenate([c.real, c.imag])
            for beta, anchor in ((2.0, 0.70), (8.0, 0.35), (32.0, 0.10)):
                def fsm(x, beta=beta, anchor=anchor):
                    cc = x[:Nc] + 1j * x[Nc:]
                    _, _, e0 = bp.eval(cc, grad=False)
                    z = e0 ** 2
                    zz = beta * (z - z.max())
                    soft = np.exp(zz)
                    soft /= soft.sum()
                    w = anchor / bp.ncut + (1.0 - anchor) * soft
                    _, g, errs = bp.eval(cc, w=w)
                    state["gn"] = float(np.linalg.norm(g))
                    do_log(consider(ci, cc, errs), beta=beta)
                    if time.time() > deadline:
                        raise TimeoutError
                    # The returned scalar is only for line search; its gradient is
                    # the anchored smooth-max gradient above.
                    val = anchor * float(z.mean()) + (1.0 - anchor) * float(
                        np.log(np.exp(zz).sum()) / beta + z.max())
                    return val, np.concatenate([g.real, g.imag])

                try:
                    res = minimize(fsm, x0, jac=True, method="L-BFGS-B",
                                   options={"maxiter": 1800, "maxcor": 30,
                                            "ftol": 1e-15, "gtol": 1e-10})
                    x0 = res.x
                    c = x0[:Nc] + 1j * x0[Nc:]
                except TimeoutError:
                    raise
        L, _, errs = bp.eval(c, grad=False)
        do_log(consider(ci, c, errs), force=True, end=1)
        state["restart"] += 1
        if best["err"] < 1e-12:
            break
    do_log(force=True, final=1)
    return best["psi"]
