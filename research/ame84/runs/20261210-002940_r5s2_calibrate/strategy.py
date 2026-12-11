"""r5s2: EXHAUSTIVE exact enumeration of group-code OA supports of index 1 / 2 (incl. non-additive unions).

Lineage r4s1 (which only sampled).  Exact solver (no continuous optimisation, no seeds, no randomness used).

Family.  Per-site abelian group G_i of order d = p^e (all cyclic decompositions, sites sorted by rank, which is
WLOG by S_n).  Dual group code B <= prod G_i[p] (elementary abelian, |B| = p^m), with Hamming (site) distance
>= k+1, so D = B^perp is a group code of strength k (Delsarte) and index M = d^(n-k) / p^m.  Supports:
  M = 1 : C = D, any phases -> AME (index-1 OA).
  M = 2 : C = D, index-2 -> K22 block test + phase system.
  M = 4 : C = phi^-1{0, E/4} for EVERY character phi of D of order 4 (union of two cosets of ker phi, the
          non-additive union-stabilizer-type support).  Strength k <=> phi nontrivial on every K_T = D cap
          {x : x|_T = 0} (|T| = k).
Geometric enumeration of B (Blokhuis-Brouwer picture): a generator matrix of B gives per site the column space
L_i <= F_p^m (dim <= rank of site i); codeword u has a zero at site i iff L_i <= u^perp.  Distance >= k+1
<=> every hyperplane of F_p^m contains at most n-k-1 of the L_i.  B injects into any n-k sites, so WLOG the
first f = n-k sites form an information frame: B|_frame = I, an m-dim subspace of F_p^R (R = sum of frame
ranks), enumerated up to prod GL(r_i,p) x (permutations of equal-type frame sites).  The other sites range over
ALL subspaces of dim <= r_i with non-decreasing index among equal-type sites.  This enumeration is exhaustive.
Exact phase test (index 2): every cut flattening restricted to C must be a disjoint union of 2x2 blocks (K22);
each block gives th(a)+th(e)-th(b)-th(c) = 1/2 mod 1, solved exactly over Z/2^MB by 2-adic minimal-valuation
pivoting (equivalent to solvability over R/Z when all pivot valuations < MB-1).  Moduli: the block conditions
|a|=|e|, |b|=|c|, |a|^2+|b|^2 = const are satisfied by uniform moduli, and the phase equations do not depend on
moduli, so unit modulus is WLOG (exhaustive per support).
Families run in order of increasing m (cheapest first); for (8,4) this is family (c) (M=4, z in {1,2}) first,
then (b) (M=2, an additive (8,2^7,5)_4 classification), then M=1.  Returns None if no support reached the
phase stage (rule E: no random fallback).
"""
import itertools
import math
import time

import numpy as np

NAME = "r5s2"
PARENT = "r4s1"
IDEA = ("Exhaustive geometric (hyperplane-count) enumeration of elementary dual group codes B with an information "
        "frame, all order-4 characters of B^perp, index-1/2 OA supports, exact K22 phase solve mod 2^m.")

MB = 24


# ----------------------------------------------------------------------------- arithmetic helpers
def _factor(d):
    f, q = {}, 2
    while q * q <= d:
        while d % q == 0:
            f[q] = f.get(q, 0) + 1
            d //= q
        q += 1
    if d > 1:
        f[d] = f.get(d, 0) + 1
    return f


def _partitions(e, top=None):
    top = e if top is None else top
    if e == 0:
        yield ()
        return
    for a in range(min(e, top), 0, -1):
        for rest in _partitions(e - a, a):
            yield (a,) + rest


def _rref(Mx, p):
    """Row-reduced echelon form over F_p; returns (R, pivots)."""
    A = np.array(Mx, dtype=np.int64) % p
    rows, cols = A.shape
    piv = []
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
        piv.append(c)
        r += 1
    return A[:r], piv


def _kernel(H, p, R):
    """Basis (rows) of {x in F_p^R : H x = 0}."""
    if H.shape[0] == 0:
        return np.eye(R, dtype=np.int64)
    Rr, piv = _rref(H, p)
    free = [c for c in range(R) if c not in piv]
    K = np.zeros((len(free), R), dtype=np.int64)
    for t, fc in enumerate(free):
        K[t, fc] = 1
        for i, pc in enumerate(piv):
            K[t, pc] = (-Rr[i, fc]) % p
    return K


def _gl(r, p):
    out = []
    for ent in itertools.product(range(p), repeat=r * r):
        g = np.array(ent, dtype=np.int64).reshape(r, r)
        if _rref(g, p)[0].shape[0] == r:
            out.append(g)
    return out


class Space:
    """F_p^m: vectors as ints (base p), hyperplanes u^perp, all subspaces of dim <= rmax, incidence matrix."""

    def __init__(self, p, m, rmax):
        self.p, self.m = p, m
        N = p ** m
        V = np.array(list(itertools.product(range(p), repeat=m)), dtype=np.int64)  # index = base-p value
        self.V = V
        self.pw = p ** np.arange(m - 1, -1, -1)
        hyp = [u for u in range(1, N) if V[u][np.flatnonzero(V[u])[0]] == 1]     # normalised functionals
        self.H = V[hyp]
        subs, keys = [np.zeros((0, m), dtype=np.int64)], {(0,): 0}
        frontier = [(0, np.zeros((0, m), dtype=np.int64), (0,))]
        self.dims = [0]
        for _ in range(rmax):
            nf = []
            for _, basis, elems in frontier:
                es = set(elems)
                for v in range(1, N):
                    if v in es:
                        continue
                    nb = np.vstack([basis, V[v]])
                    el = tuple(sorted(set(((np.array(list(itertools.product(range(p), repeat=nb.shape[0])))
                                            @ nb) % p) @ self.pw)))
                    if el in keys:
                        continue
                    keys[el] = len(subs)
                    subs.append(nb)
                    self.dims.append(nb.shape[0])
                    nf.append((keys[el], nb, el))
            frontier = nf
        self.subs, self.keys = subs, keys
        self.dims = np.array(self.dims)
        inc = np.zeros((len(subs), len(hyp)), dtype=np.uint8)
        for i, b in enumerate(subs):
            if b.shape[0]:
                inc[i] = np.all((b @ self.H.T) % p == 0, axis=0)
            else:
                inc[i] = 1
        self.inc = inc

    def index_of_colspace(self, cols):
        """cols: m x r matrix; return index of its column space."""
        Bm = cols.T % self.p
        r = Bm.shape[0]
        el = tuple(sorted(set(((np.array(list(itertools.product(range(self.p), repeat=r))) @ Bm) % self.p)
                              @ self.pw))) if r else (0,)
        return self.keys[el]


# ----------------------------------------------------------------------------- exact phase solver
def solve_dyadic(A, b, mbits=MB):
    """Solve A x = b over Z/2^mbits by 2-adic minimal-valuation pivoting. Returns (x or None, partial x, vmax)."""
    mod = 1 << mbits
    A = np.array(A, dtype=np.int64) % mod
    b = np.array(b, dtype=np.int64) % mod
    R, N = A.shape
    cols = np.arange(N)
    pivs = []
    r = 0
    while r < min(R, N):
        sub = A[r:, r:]
        nz = sub != 0
        if not nz.any():
            break
        odd = (sub & 1) != 0
        if odd.any():
            i, j = np.unravel_index(np.argmax(odd), sub.shape)
            v = 0
        else:
            val = np.full(sub.shape, mbits, dtype=np.int64)
            for t in range(mbits - 1, -1, -1):
                val[((sub >> t) & 1) == 1] = t
            i, j = np.unravel_index(np.argmin(val), sub.shape)
            v = int(val[i, j])
        i += r
        j += r
        if i != r:
            A[[r, i]] = A[[i, r]]
            b[[r, i]] = b[[i, r]]
        if j != r:
            A[:, [r, j]] = A[:, [j, r]]
            cols[[r, j]] = cols[[j, r]]
        colv = A[r + 1:, r]
        rows = np.flatnonzero(colv)
        if rows.size:
            W = (colv[rows] >> v) * pow(int(A[r, r]) >> v, -1, mod) % mod
            A[r + 1 + rows] = (A[r + 1 + rows] - np.outer(W, A[r])) % mod
            b[r + 1 + rows] = (b[r + 1 + rows] - W * b[r]) % mod
        keep = np.r_[np.ones(r + 1, dtype=bool), np.any(A[r + 1:] != 0, axis=1) | (b[r + 1:] != 0)]
        A, b = A[keep], b[keep]
        R = A.shape[0]
        pivs.append(v)
        r += 1
    ok = not np.any(b[r:] % mod)
    y = np.zeros(N, dtype=np.int64)
    for q in range(r - 1, -1, -1):
        v = pivs[q]
        rhs = (int(b[q]) - int((A[q, q + 1:r] * y[q + 1:r]).sum() % mod)) % mod
        if rhs % (1 << v):
            ok = False
            rhs -= rhs % (1 << v)
        y[q] = ((rhs >> v) * pow(int(A[q, q]) >> v, -1, mod)) % mod
    x = np.zeros(N, dtype=np.int64)
    x[cols] = y
    return (x if ok else None), x, (max(pivs) if pivs else 0)


# ----------------------------------------------------------------------------- exhaustive code enumeration
_GL = {}


def frame_reps(p, m, types, dmin=None):
    """Representatives of m-dim subspaces I <= F_p^R (R = sum of frame ranks, frame = first f = n-dmin+1 sites)
    up to prod GL(r_i,p) x permutations of equal-type frame sites; returned as parity-check matrices H (c x R)."""
    n = len(types)
    ranks = [len(t) for t in types]
    dmin = n // 2 + 1 if dmin is None else dmin
    f = n - dmin + 1
    fr = ranks[:f]
    R = sum(fr)
    c = R - m
    if c < 0:
        return []
    offs = np.cumsum([0] + fr)
    blocks = []
    for r in fr:
        if (r, p) not in _GL:
            _GL[(r, p)] = _gl(r, p)
        blocks.append(_GL[(r, p)])
    perms = [pm for pm in itertools.permutations(range(f)) if all(types[pm[i]] == types[i] for i in range(f))]
    gsize = len(perms) * int(np.prod([len(b) for b in blocks]))
    Hs = []
    for pivc in itertools.combinations(range(R), c):
        free = [(i, j) for i in range(c) for j in range(R) if j > pivc[i] and j not in pivc]
        for vals in itertools.product(range(p), repeat=len(free)):
            Hm = np.zeros((c, R), dtype=np.int64)
            for i in range(c):
                Hm[i, pivc[i]] = 1
            for (i, j), v in zip(free, vals):
                Hm[i, j] = v
            Hs.append(Hm)
    seen = set()
    frames = []
    for Hm in Hs:
        if c == 1:
            # GL(r_i,p) is transitive on nonzero row vectors of each block: normal form = block pattern,
            # sorted within runs of equal-type frame sites (a representative of the same orbit)
            Hn = np.zeros_like(Hm)
            flags = [bool(Hm[0, offs[i]:offs[i + 1]].any()) for i in range(f)]
            i0 = 0
            while i0 < f:
                i1 = i0
                while i1 < f and types[i1] == types[i0]:
                    i1 += 1
                for i, fl in zip(range(i0, i1), sorted(flags[i0:i1])):
                    if fl:
                        Hn[0, offs[i + 1] - 1] = 1
                i0 = i1
            if Hn.tobytes() not in seen:
                seen.add(Hn.tobytes())
                frames.append(Hn)
            continue
        if Hm.tobytes() in seen:
            continue
        frames.append(Hm)
        if c and gsize * len(Hs) <= 3_000_000:
            for pm in perms:
                cols_perm = np.concatenate([np.arange(offs[pm[i]], offs[pm[i] + 1]) for i in range(f)])
                Hp = Hm[:, cols_perm]
                for gs in itertools.product(*blocks):
                    Hg = np.concatenate([(Hp[:, offs[i]:offs[i + 1]] @ gs[i]) % p for i in range(f)], 1)
                    seen.add(_rref(Hg, p)[0].tobytes())
    return frames


def enum_codes(SP, m, types, dmin, frames, deadline, st, tick=None, order=True):
    """Yield every code B (as a list of per-site subspace indices into SP) of dim m over the per-site ranks with
    site distance >= dmin, frame-normalised (frames from frame_reps).  st['timed_out'] is set on timeout."""
    p = SP.p
    n = len(types)
    ranks = [len(t) for t in types]
    f = n - dmin + 1
    cap = n - dmin
    offs = np.cumsum([0] + ranks[:f])
    R = int(offs[-1])
    cand_by_rank = {r: np.flatnonzero(SP.dims <= r) for r in set(ranks)}
    st["timed_out"] = False

    def rec(i, counts, chosen):
        if time.time() > deadline:
            st["timed_out"] = True
            return
        st["nodes"] += 1
        if tick is not None:
            tick()
        if i == n:
            yield list(chosen)
            return
        cands = cand_by_rank[ranks[i]]
        if order and i > f and types[i] == types[i - 1]:
            cands = cands[cands >= chosen[-1]]
        full = counts >= cap
        if full.any():
            cands = cands[~SP.inc[cands][:, full].any(1)]
        for cnd in cands:
            yield from rec(i + 1, counts + SP.inc[cnd], chosen + [int(cnd)])
            if st["timed_out"]:
                return

    for Hm in frames:
        st["frames"] += 1
        K = _kernel(Hm, p, R)                                  # m x R basis of I = B|_frame
        if K.shape[0] != m:
            continue
        chosen = [SP.index_of_colspace(K[:, offs[i]:offs[i + 1]]) for i in range(f)]
        counts = SP.inc[chosen].sum(0).astype(np.int64)
        if counts.max() > cap:
            continue
        yield from rec(f, counts, chosen)
        if st["timed_out"]:
            return


def code_generator_matrix(SP, m, types, chosen):
    """m x (sum ranks) generator matrix over F_p (columns grouped by site) of the code with subspaces `chosen`."""
    cols = []
    for t, si in zip(types, chosen):
        bsub = SP.subs[si]
        blk = np.zeros((m, len(t)), dtype=np.int64)
        blk[:, :bsub.shape[0]] = bsub.T
        cols.append(blk)
    return np.concatenate(cols, 1)



# ----------------------------------------------------------------------------- group code machinery
class Groups:
    def __init__(self, n, types):
        self.n = n
        self.types = types
        self.mods = np.array([q for t in types for q in t], dtype=np.int64)
        self.site = np.array([i for i, t in enumerate(types) for _ in t])
        self.E = int(np.lcm.reduce(self.mods))
        self.scale = self.E // self.mods
        self.all = np.indices(tuple(self.mods)).reshape(len(self.mods), -1).T.astype(np.int64)
        rad = np.ones(len(self.mods), dtype=np.int64)
        for i in range(n):
            idx = np.flatnonzero(self.site == i)
            acc = 1
            for c in idx[::-1]:
                rad[c] = acc
                acc *= self.mods[c]
        self.rad = rad

    def symbols(self, X):
        S = np.zeros((X.shape[0], self.n), dtype=np.int64)
        for c in range(len(self.mods)):
            S[:, self.site[c]] += X[:, c] * self.rad[c]
        return S

    def generators(self, X):
        enc = np.cumprod(np.r_[1, self.mods[:0:-1]])[::-1]
        have = {0}
        H = np.zeros((1, len(self.mods)), dtype=np.int64)
        gens = []
        for x in X:
            if int(x @ enc) in have:
                continue
            gens.append(x)
            o = int(self.E // math.gcd(self.E, int(np.gcd.reduce(np.r_[x * self.scale, self.E]))))
            H = ((H[:, None, :] + (np.arange(o)[:, None] * x[None, :])[None]) % self.mods).reshape(-1, len(self.mods))
            H = np.unique(H, axis=0)
            have = set((H @ enc).tolist())
            if len(have) == X.shape[0]:
                break
        return np.array(gens, dtype=np.int64)

    def zero_sites(self, X):
        Z = np.ones((X.shape[0], self.n), dtype=bool)
        for c in range(len(self.mods)):
            Z[:, self.site[c]] &= X[:, c] == 0
        return Z


def search(problem, rng, budget_s, log):
    t0 = time.time()
    n, d, k = problem.n, problem.d, problem.k
    fac = _factor(d)
    best = {"err": np.inf, "psi": None, "info": None}
    st = dict(families=0, fam_done=0, frames=0, nodes=0, timed_out=False, codes=0, supports=0, strength_ok=0,
              k22=0, solved=0, phase_fail=0)
    last = [0.0]

    def do_log(force=False, **extra):
        if force or time.time() - last[0] > 2.0:
            last[0] = time.time()
            rec = {"max_err": float(best["err"]) if np.isfinite(best["err"]) else None, "restart": st["codes"],
                   "grad_norm": None}
            rec.update({"n_" + a: v for a, v in st.items()})
            rec.update(extra)
            log(rec)

    if len(fac) != 1:
        log({"event": "unsupported_d", "max_err": None, "restart": 0, "grad_norm": None})
        return None
    p, e = next(iter(fac.items()))
    tlist = sorted((tuple(p ** a for a in part) for part in _partitions(e)), key=lambda t: (len(t), t))
    ranks_of = {t: len(t) for t in tlist}
    f = n - k
    subsets_k = list(itertools.combinations(range(n), k))
    cuts = problem.cuts
    Dk = d ** k

    def strength_ok(Sym, lam):
        for S in subsets_k:
            idx = np.zeros(Sym.shape[0], dtype=np.int64)
            for s in S:
                idx = idx * d + Sym[:, s]
            cnt = np.bincount(idx, minlength=Dk)
            if cnt.size != Dk or np.any(cnt != lam):
                return False
        return True

    def k22_blocks(Sym):
        """Equations (a,e,b,c) for index-2 support or None if some cut is not a disjoint union of K22 blocks."""
        Nc = Sym.shape[0]
        eqs = []
        for S, Sc in cuts:
            r = np.zeros(Nc, dtype=np.int64)
            for s in S:
                r = r * d + Sym[:, s]
            c = np.zeros(Nc, dtype=np.int64)
            for s in Sc:
                c = c * d + Sym[:, s]
            o = np.lexsort((c, r))
            if np.any(r[o[0::2]] != r[o[1::2]]):
                return None
            e1, e2 = o[0::2], o[1::2]                     # the two entries of each row (c[e1] < c[e2])
            key = c[e1] * (d ** len(Sc)) + c[e2]
            ok_ = np.argsort(key, kind="stable")
            ks = key[ok_]
            starts = np.flatnonzero(np.r_[True, ks[1:] != ks[:-1]])
            sizes = np.diff(np.r_[starts, ks.size])
            # columns shared by two rows must belong to a K22: count column multiplicities
            cc = np.bincount(c)
            if np.any(cc > 2):
                return None
            multi = sizes[sizes > 1]
            if np.any(multi != 2):
                return None
            single_rows = ok_[starts[sizes == 1]]
            if single_rows.size and (np.any(cc[c[e1[single_rows]]] > 1) or np.any(cc[c[e2[single_rows]]] > 1)):
                return None
            two = starts[sizes == 2]
            ra, rb = ok_[two], ok_[two + 1]
            # rows ra: (e1[ra] at col c1, e2[ra] at col c2); rows rb same cols. a=e1[ra], e=e2[rb], b=e2[ra], c=e1[rb]
            eqs.append(np.stack([e1[ra], e2[rb], e2[ra], e1[rb]], 1))
        if not eqs:
            return np.zeros((0, 4), dtype=np.int64)
        E4 = np.concatenate(eqs)
        d1 = np.sort(E4[:, :2], 1)
        d2 = np.sort(E4[:, 2:], 1)
        sw = d1[:, 0] > d2[:, 0]
        return np.unique(np.where(sw[:, None], np.c_[d2, d1], np.c_[d1, d2]), axis=0)

    def state_of(Sym, ph):
        psi = np.zeros((d,) * n, dtype=complex)
        psi[tuple(Sym.T)] = np.exp(2j * np.pi * ph / float(1 << MB))
        return psi / np.linalg.norm(psi)

    def test_support(Sym, lam, info):
        st["supports"] += 1
        if not strength_ok(Sym, lam):
            return False
        st["strength_ok"] += 1
        if lam == 1:
            psi = state_of(Sym, np.zeros(Sym.shape[0], dtype=np.int64))
            err = problem.metrics(psi)["max_err"]
            if err < best["err"]:
                best.update(err=err, psi=psi, info=info)
            return err < 1e-9
        eqs = k22_blocks(Sym)
        if eqs is None:
            return False
        st["k22"] += 1
        A = np.zeros((eqs.shape[0], Sym.shape[0]), dtype=np.int64)
        rr = np.arange(eqs.shape[0])
        np.add.at(A, (rr, eqs[:, 0]), 1)
        np.add.at(A, (rr, eqs[:, 1]), 1)
        np.add.at(A, (rr, eqs[:, 2]), -1)
        np.add.at(A, (rr, eqs[:, 3]), -1)
        bv = np.full(eqs.shape[0], 1 << (MB - 1), dtype=np.int64)
        x, xp, vmax = solve_dyadic(A, bv)
        if x is not None:
            assert np.all((A @ x - bv) % (1 << MB) == 0)
            st["solved"] += 1
        else:
            st["phase_fail"] += 1
        psi = state_of(Sym, x if x is not None else xp)
        err = problem.metrics(psi)["max_err"]
        if err < best["err"]:
            best.update(err=err, psi=psi, info=dict(info, n_eq=int(eqs.shape[0]), vmax=int(vmax)))
        log({"event": "phase_solve", "max_err": float(best["err"]), "restart": st["codes"], "grad_norm": None,
             "solved": x is not None, "cand_err": float(err), "n_eq": int(eqs.shape[0]), "vmax": int(vmax), **info})
        return err < 1e-9

    # ---- families (site-type multisets x index M), cheapest (smallest m) first
    fams = []
    for combo in itertools.combinations_with_replacement(range(len(tlist)), n):
        types = [tlist[i] for i in combo]
        ranks = [ranks_of[t] for t in types]
        maxcyc = max(max(t) for t in types)
        for M in (1, 2, 4):
            tot = (d ** (n - k))
            if tot % M:
                continue
            val = tot // M
            m = round(math.log(val, p))
            if p ** m != val or m < 1:
                continue
            if M > 1 and p != 2:
                continue
            if M == 4 and maxcyc < 4:
                continue
            if m > sum(ranks[:f]) or m > sum(ranks):      # B injects into the first n-k sites (Singleton)
                continue
            fams.append((m, -M, combo, types, ranks, M))
    fams.sort(key=lambda z: (z[0], z[1], z[2]))
    st["families"] = len(fams)
    spaces = {}
    hit = False
    log({"event": "families", "max_err": None, "restart": 0, "grad_norm": None,
         "list": [dict(m=fm[0], M=fm[5], types="|".join("x".join(map(str, t)) for t in fm[3])) for fm in fams]})

    for m, _, combo, types, ranks, M in fams:
        if hit or time.time() - t0 > budget_s:
            break
        famkey = dict(m=int(m), M=int(M), types="|".join("x".join(map(str, t)) for t in types))
        fam_t0 = time.time()
        rmax = max(ranks)
        if (m, rmax) not in spaces:
            spaces[(m, rmax)] = Space(p, m, rmax)
        SP = spaces[(m, rmax)]
        G = Groups(n, types)
        fam_codes = fam_sup = 0
        frames = frame_reps(p, m, types, k + 1)
        log({"event": "family_start", "max_err": float(best["err"]) if np.isfinite(best["err"]) else None,
             "restart": st["codes"], "grad_norm": None, "frames": len(frames), **famkey})

        def leaf(chosen):
            nonlocal fam_codes, fam_sup
            st["codes"] += 1
            fam_codes += 1
            Gm = code_generator_matrix(SP, m, types, chosen)  # m x L generator matrix of B (F_p coords)
            Y = (Gm * (G.mods // p)[None, :]) % G.mods        # generators of B in group coordinates
            ip = (G.all @ (Y * G.scale).T) % G.E
            Dset = G.all[np.all(ip == 0, axis=1)]
            info = dict(famkey, code=int(st["codes"]))
            if M in (1, 2):
                fam_sup += 1
                return test_support(G.symbols(Dset), M, info)
            # characters of D: phi_y(x) = <x, y>; distinct characters <-> distinct values on generators of D
            gens = G.generators(Dset)
            sig = (G.all @ (gens * G.scale).T) % G.E
            _, ridx = np.unique(sig, axis=0, return_index=True)
            Phi_u = ((G.all[ridx] * G.scale) @ Dset.T) % G.E   # one row per character, columns = D
            g = np.gcd.reduce(np.c_[Phi_u, np.full(Phi_u.shape[0], G.E)], axis=1)
            ok = (G.E // g) == 4
            Z = G.zero_sites(Dset)
            for S in subsets_k:
                KT = np.all(Z[:, list(S)], axis=1)
                ok &= np.any(Phi_u[:, KT] != 0, axis=1)
            chars = Phi_u[ok]
            # phi and -phi give translates (local unitaries) of each other
            keyset = set()
            for ch in chars:
                kk = ch.tobytes()
                if kk in keyset:
                    continue
                keyset.add(kk)
                keyset.add(((-ch) % G.E).tobytes())
                fam_sup += 1
                Csel = Dset[(ch == 0) | (ch == G.E // 4)]
                if test_support(G.symbols(Csel), 2, dict(info, union=True)):
                    return True
            return False

        timed_out = True
        for chosen in enum_codes(SP, m, types, k + 1, frames, t0 + budget_s, st, tick=do_log):
            if leaf(chosen):
                hit = True
                break
        else:
            timed_out = st["timed_out"]
        if not timed_out:
            st["fam_done"] += 1
        log({"event": "family_end", "max_err": float(best["err"]) if np.isfinite(best["err"]) else None,
             "restart": st["codes"], "grad_norm": None, "exhausted": (not timed_out) and not hit, "hit": hit,
             "fam_codes": fam_codes, "fam_supports": fam_sup, "fam_s": round(time.time() - fam_t0, 2), **famkey,
             **{"n_" + a: v for a, v in st.items()}})
    do_log(force=True)
    log({"event": "done", "max_err": float(best["err"]) if np.isfinite(best["err"]) else None,
         "restart": st["codes"], "grad_norm": None, "best_info": best["info"], **{"n_" + a: v for a, v in st.items()}})
    return best["psi"]
