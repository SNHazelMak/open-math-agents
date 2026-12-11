"""r4s1: exact algebraic search for AME(n,d) states with uniform modulus on an orthogonal-array support.

Support C (|C| = lam * d^k, k = n//2) must be an OA of strength k with index lam in {1, 2}.
 * lam = 1: every flattening is a phased permutation, so any phases give an AME state (exact).
 * lam = 2: every k|n-k flattening restricted to C has 2 entries per row; unitarity forces its support graph to be
   a disjoint union of K_{2,2} blocks (structure agent, round 3).  With unit moduli each block gives one linear
   equation  th(a) + th(e) - th(b) - th(c) = 1/2 (mod 1)  (a,e diagonal; b,c anti-diagonal), so the AME
   condition is a linear system over R/Z, solved EXACTLY mod 2^m by a Smith normal form over Z/2^m (m = 24).
   A solution gives exact phases in Q(zeta_{2^m}); no solution (with all pivot valuations < m-1) is an exact
   no-go for that support.
Supports are abelian-group codes in prod_i G_i (per-site group G_i of order d: Z4, Z2^2, mixed, ... ) built as
annihilators of random dual subgroups B with min site-weight >= k+1 (Delsarte => strength k):
   M = 1 : C = B^perp (index 1, MDS-type)            M = 2 : C = B^perp (index-2 group code)
   M = 4 : C = psi^{-1}{0, E/4} for a character psi of B^perp with image Z4 (index 2, NOT a coset of a group:
           union of two cosets A u (A+t) with 2t not in A, the non-additive union-stabilizer-type support).
Optional F_q-linear closure (q = d prime power, elementary sites).  No continuous optimisation, no parents.
"""
import itertools
import math
import os
import time

import numpy as np

NAME = "r4s1"
PARENT = None
IDEA = ("Exact: abelian-group (Z4/Z2^2/mixed, Fq-linear) and non-additive union-of-coset OA supports of index "
        "1/2, K22 block test, unimodular phase system solved exactly mod 2^m (Smith form).")

MBITS = 24


# ----------------------------------------------------------------------------- small number theory
def _factor(d):
    f, p = {}, 2
    while p * p <= d:
        while d % p == 0:
            f[p] = f.get(p, 0) + 1
            d //= p
        p += 1
    if d > 1:
        f[d] = f.get(d, 0) + 1
    return f


def _partitions(e, maxpart=None):
    maxpart = e if maxpart is None else maxpart
    if e == 0:
        yield ()
        return
    for a in range(min(e, maxpart), 0, -1):
        for rest in _partitions(e - a, a):
            yield (a,) + rest


def group_types(d):
    """All abelian groups of order d as tuples of cyclic factor orders (primary decomposition)."""
    per_p = []
    for p, e in _factor(d).items():
        per_p.append([tuple(p ** a for a in part) for part in _partitions(e)])
    return [sum(combo, ()) for combo in itertools.product(*per_p)]


def _irreducible_companion(p, e):
    """Companion matrix (e x e over F_p) of a monic irreducible polynomial of degree e, or None."""
    if e == 1:
        return None

    def polymod(a, b):  # coefficient lists low->high, b monic
        a = list(a)
        while len(a) >= len(b):
            c = a[-1] % p
            if c:
                sh = len(a) - len(b)
                for i, bi in enumerate(b):
                    a[sh + i] = (a[sh + i] - c * bi) % p
            a.pop()
        return a

    for coeffs in itertools.product(range(p), repeat=e):
        f = list(coeffs) + [1]
        if f[0] == 0:
            continue
        ok = True
        for deg in range(1, e // 2 + 1):
            for c2 in itertools.product(range(p), repeat=deg):
                g = list(c2) + [1]
                if not any(polymod(f, g)):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            T = np.zeros((e, e), dtype=np.int64)
            for i in range(1, e):
                T[i, i - 1] = 1
            T[:, e - 1] = [(-c) % p for c in coeffs]
            return T
    return None


# ----------------------------------------------------------------------------- exact solver over Z/2^m
def solve_mod2m(A, b, m=MBITS):
    """Solve A x = b (mod 2^m) exactly via Smith form. Returns (x or None, x_partial, min_bad_valuation_info)."""
    mod = 1 << m
    A = np.array(A, dtype=np.int64) % mod
    b = np.array(b, dtype=np.int64) % mod
    R, N = A.shape
    V = np.eye(N, dtype=np.int64)
    vals = []
    r = 0
    while r < min(R, N):
        sub = A[r:, r:]
        nz = sub != 0
        if not nz.any():
            break
        odd = (sub & 1).astype(bool)
        if odd.any():
            i, j = np.unravel_index(np.argmax(odd), sub.shape)
            v = 0
        else:
            tz = np.where(nz, sub, 0)
            vv = np.full(sub.shape, m + 1, dtype=np.int64)
            x = tz.copy()
            cur = np.zeros(sub.shape, dtype=np.int64)
            for t in range(m):
                mask = nz & (vv > m) & ((x >> t) & 1).astype(bool)
                vv[mask] = t
            i, j = np.unravel_index(np.argmin(vv), sub.shape)
            v = int(vv[i, j])
        i += r
        j += r
        if i != r:
            A[[r, i]] = A[[i, r]]
            b[[r, i]] = b[[i, r]]
        if j != r:
            A[:, [r, j]] = A[:, [j, r]]
            V[:, [r, j]] = V[:, [j, r]]
        u = int(A[r, r]) >> v
        uinv = pow(u, -1, mod)
        A[r] = (A[r] * uinv) % mod
        b[r] = (b[r] * uinv) % mod
        col = A[r + 1:, r]
        rows = np.flatnonzero(col)
        if rows.size:
            W = (col[rows] >> v)
            A[r + 1 + rows] = (A[r + 1 + rows] - np.outer(W, A[r])) % mod
            b[r + 1 + rows] = (b[r + 1 + rows] - W * b[r]) % mod
        rowr = A[r, r + 1:]
        cols = np.flatnonzero(rowr)
        if cols.size:
            W = rowr[cols] >> v
            V[:, r + 1 + cols] = (V[:, r + 1 + cols] - np.outer(V[:, r], W)) % mod
            A[r, r + 1:] = 0
        vals.append(v)
        r += 1
    y = np.zeros(N, dtype=np.int64)
    ok = True
    for p, v in enumerate(vals):
        if b[p] % (1 << v):
            ok = False
        y[p] = (b[p] >> v) % mod
    if np.any(b[len(vals):] % mod):
        ok = False
    x = (V @ y) % mod
    return (x if ok else None), x, (max(vals) if vals else 0)


# ----------------------------------------------------------------------------- the search
class GroupSpace:
    def __init__(self, n, d, types):
        self.n, self.d = n, d
        self.types = types
        self.mods = np.array([m for t in types for m in t], dtype=np.int64)
        self.site_of = np.array([i for i, t in enumerate(types) for _ in t])
        self.L = len(self.mods)
        self.E = int(np.lcm.reduce(self.mods))
        self.scale = self.E // self.mods
        grids = np.indices(tuple(self.mods)).reshape(self.L, -1).T
        self.all = grids.astype(np.int64)                         # every element of prod G_i
        rad = np.ones(self.L, dtype=np.int64)
        for i, t in enumerate(types):                            # per-site mixed radix -> symbol 0..d-1
            idx = np.flatnonzero(self.site_of == i)
            acc = 1
            for c in idx[::-1]:
                rad[c] = acc
                acc *= self.mods[c]
        self.rad = rad
        enc = np.ones(self.L, dtype=np.int64)
        acc = 1
        for c in range(self.L - 1, -1, -1):
            enc[c] = acc
            acc *= self.mods[c]
        self.enc = enc

    def symbols(self, X):
        S = np.zeros((X.shape[0], self.n), dtype=np.int64)
        for c in range(self.L):
            S[:, self.site_of[c]] += X[:, c] * self.rad[c]
        return S

    def site_weight(self, X):
        nzs = np.zeros((X.shape[0], self.n), dtype=bool)
        for c in range(self.L):
            nzs[:, self.site_of[c]] |= X[:, c] != 0
        return nzs.sum(1)

    def closure(self, B, g, cap):
        o = int(max(m // math.gcd(int(x), int(m)) if x else 1 for x, m in zip(g, self.mods)))
        mult = (np.arange(o)[:, None] * g[None, :]) % self.mods
        new = ((B[:, None, :] + mult[None, :, :]) % self.mods).reshape(-1, self.L)
        _, idx = np.unique(new @ self.enc, return_index=True)
        if idx.size > cap:
            return None
        return new[idx]


def search(problem, rng, budget_s, log):
    t0 = time.time()
    n, d, k = problem.n, problem.d, problem.k
    Dk = d ** k
    types_all = group_types(d)
    fac = _factor(d)
    q_prime = list(fac)[0] if len(fac) == 1 else None
    q_exp = fac[q_prime] if q_prime else 0
    Tq = _irreducible_companion(q_prime, q_exp) if (q_prime and q_exp > 1) else None
    elem_type = tuple([q_prime] * q_exp) if q_prime else None
    cut_list = problem.cuts
    subsets = list(itertools.combinations(range(n), k))
    spaces = {}
    stats = dict(cand=0, dual_ok=0, strength=0, k22=0, solved=0, phase_fail=0, lam1=0)
    best = {"err": np.inf, "psi": None, "info": None}
    last_log = [0.0]

    def do_log(force=False):
        if force or time.time() - last_log[0] > 2.0:
            last_log[0] = time.time()
            rec = {"max_err": float(best["err"]) if np.isfinite(best["err"]) else None, "restart": stats["cand"],
                   "grad_norm": None}
            rec.update({f"n_{a}": b for a, b in stats.items()})
            log(rec)

    def state_from(Sym, phases_int):
        psi = np.zeros((d,) * n, dtype=complex)
        psi[tuple(Sym.T)] = np.exp(2j * np.pi * phases_int / float(1 << MBITS))
        return psi / np.linalg.norm(psi)

    def strength_ok(Sym, lam):
        for S in subsets:
            idx = np.zeros(Sym.shape[0], dtype=np.int64)
            for s in S:
                idx = idx * d + Sym[:, s]
            cnt = np.bincount(idx, minlength=Dk)
            if cnt.size != Dk or np.any(cnt != lam):
                return False
        return True

    def k22_equations(Sym):
        """Return list of equation index quadruples (a, e, b, c) or None if some cut is not a union of K22."""
        eqs = []
        Nc = Sym.shape[0]
        for S, Sc in cut_list:
            r = np.zeros(Nc, dtype=np.int64)
            for s in S:
                r = r * d + Sym[:, s]
            j = np.zeros(Nc, dtype=np.int64)
            for s in Sc:
                j = j * d + Sym[:, s]
            o = np.argsort(r, kind="stable")
            p = np.empty(Nc, dtype=np.int64)
            p[o[0::2]] = o[1::2]
            p[o[1::2]] = o[0::2]
            pc = j[p]
            oc = np.lexsort((pc, j))
            js, pcs = j[oc], pc[oc]
            starts = np.flatnonzero(np.r_[True, js[1:] != js[:-1]])
            sizes = np.diff(np.r_[starts, Nc])
            if np.any(sizes > 2):
                return None
            two = starts[sizes == 2]
            if np.any(pcs[two] != pcs[two + 1]):
                return None
            c1, c2 = oc[two], oc[two + 1]
            # block: c1=(r1,j1), p(c1)=(r1,j2), c2=(r2,j1), p(c2)=(r2,j2)
            eqs.append(np.stack([c1, p[c2], p[c1], c2], 1))
        if not eqs:
            return np.zeros((0, 4), dtype=np.int64)
        E4 = np.concatenate(eqs)
        d1 = np.sort(E4[:, :2], 1)
        d2 = np.sort(E4[:, 2:], 1)
        swap = d1[:, 0] > d2[:, 0]
        key = np.where(swap[:, None], np.c_[d2, d1], np.c_[d1, d2])
        return np.unique(key, axis=0)

    def try_support(Sym, lam, info):
        stats["strength"] += 1
        if lam == 1:
            stats["lam1"] += 1
            psi = state_from(Sym, np.zeros(Sym.shape[0], dtype=np.int64))
            err = problem.metrics(psi)["max_err"]
            if err < best["err"]:
                best.update(err=err, psi=psi, info=info)
            return err < 1e-9
        eqs = k22_equations(Sym)
        if eqs is None:
            return False
        stats["k22"] += 1
        A = np.zeros((eqs.shape[0], Sym.shape[0]), dtype=np.int64)
        rows = np.arange(eqs.shape[0])
        A[rows, eqs[:, 0]] += 1
        A[rows, eqs[:, 1]] += 1
        A[rows, eqs[:, 2]] -= 1
        A[rows, eqs[:, 3]] -= 1
        bvec = np.full(eqs.shape[0], 1 << (MBITS - 1), dtype=np.int64)
        x, xpart, vmax = solve_mod2m(A, bvec)
        if x is not None:
            assert np.all((A @ x - bvec) % (1 << MBITS) == 0)
            stats["solved"] += 1
        else:
            stats["phase_fail"] += 1
        psi = state_from(Sym, x if x is not None else xpart)
        err = problem.metrics(psi)["max_err"]
        info = dict(info, n_eq=int(eqs.shape[0]), vmax=int(vmax), solved=x is not None)
        if err < best["err"]:
            best.update(err=err, psi=psi, info=info)
        log({"max_err": float(best["err"]), "restart": stats["cand"], "grad_norm": None, "event": "phase_solve",
             "solved": bool(x is not None), "cand_err": float(err), "n_eq": int(eqs.shape[0]), "support": int(Sym.shape[0]),
             "M": info["M"], "types": info["types"], "vmax": int(vmax)})
        return err < 1e-9

    Ms = [1, 2, 4]
    while time.time() - t0 < budget_s:
        do_log()
        stats["cand"] += 1
        # ---- per-site group types
        mode_t = rng.integers(3)
        if mode_t == 0 or len(types_all) == 1:
            types = [types_all[rng.integers(len(types_all))]] * n
        elif mode_t == 1:
            maj = types_all[rng.integers(len(types_all))]
            types = [types_all[rng.integers(len(types_all))] if rng.random() < 0.125 else maj for _ in range(n)]
        else:
            types = [types_all[rng.integers(len(types_all))] for _ in range(n)]
        key = tuple(types)
        if key not in spaces:
            spaces[key] = GroupSpace(n, d, types)
        G = spaces[key]
        M = Ms[rng.integers(len(Ms))]
        if M == 4 and G.E % 4:
            M = 2
        if (d ** (n - k)) % M:
            continue
        target = d ** (n - k) // M        # |B| = d^n / (M d^k)
        linear = Tq is not None and all(t == elem_type for t in types) and rng.random() < 0.75
        gen_mode = rng.integers(3)          # 0 random, 1 socle only, 2 mixed
        B = np.zeros((1, G.L), dtype=np.int64)
        gens = []
        ok = True
        while B.shape[0] < target:
            g = G.all[rng.integers(G.all.shape[0])].copy()
            if gen_mode == 1 or (gen_mode == 2 and rng.random() < 0.5):
                p = list(fac)[rng.integers(len(fac))]
                g = np.where(G.mods % p == 0, (g * (G.mods // p)) % G.mods, 0)
            new_g = [g]
            if linear:
                e = q_exp
                for _ in range(e - 1):
                    gg = new_g[-1].reshape(n, e)
                    new_g.append(((gg @ Tq.T) % q_prime).reshape(-1))
            for gg in new_g:
                B2 = G.closure(B, gg, target)
                if B2 is None:
                    ok = False
                    break
                B = B2
                gens.append(gg)
            if not ok:
                break
        if not ok or B.shape[0] != target:
            continue
        w = G.site_weight(B[1:]) if B.shape[0] > 1 else np.array([n + 1])
        if w.min() < k + 1:
            continue
        stats["dual_ok"] += 1
        Y = np.array(gens) * G.scale
        At = G.all[np.all((G.all @ Y.T) % G.E == 0, axis=1)]     # annihilator B^perp, strength k by Delsarte
        tinfo = "".join("4" if t == (4,) else "22" if t == (2, 2) else "x".join(map(str, t)) for t in types[:1])
        info = {"M": int(M), "types": "|".join("x".join(map(str, t)) for t in types)}
        if M in (1, 2):
            Sym = G.symbols(At)
            if strength_ok(Sym, M) and try_support(Sym, M, info):
                break
        else:
            for _ in range(24):
                y = G.all[rng.integers(G.all.shape[0])] * G.scale
                psi_v = (At @ y) % G.E
                gcd = int(np.gcd.reduce(np.r_[psi_v, G.E]))
                if gcd != G.E // 4:
                    continue
                C = At[(psi_v == 0) | (psi_v == G.E // 4)]
                Sym = G.symbols(C)
                if strength_ok(Sym, 2):
                    if try_support(Sym, 2, dict(info, union=True)):
                        break
            if best["err"] < 1e-9:
                break
        if best["err"] < 1e-9:
            break
    do_log(force=True)
    log({"event": "done", "max_err": float(best["err"]) if np.isfinite(best["err"]) else None,
         "restart": stats["cand"], "grad_norm": None, "best_info": best["info"], **{f"n_{a}": b for a, b in stats.items()}})
    if best["psi"] is None:
        return problem.random_state(rng)
    return best["psi"]
