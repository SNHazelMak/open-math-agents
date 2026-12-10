"""Twisted-symmetry ansatz (r1s3 lineage), round-2 revision: *tensor-induced* monomial actions.

For a transitive permutation group G of the parties (PSL(2,q) on n = q + 1 points, AGL(1,q) on n = q points; Z_n only
if neither exists), every twisted action U_g = (L_{g,0} (x) ... (x) L_{g,n-1}) o P(pi_g) that is an honest group
action is, up to local unitaries, the tensor induction of a representation phi: G_0 -> U(d) of the point stabiliser
G_0 (Shapiro's lemma: twist classes <-> H^1(G, Ind_{G_0}^G U(d)) = Hom(G_0, U(d))/conj).  Explicitly, with a
transversal t_i (t_i(0) = i):  L_{g,i} = phi(t_{g(i)}^{-1} g t_i).  Random site-wise twists (previous version) almost
always generate huge groups and empty subspaces; this version enumerates the twists directly from monomial reps of
G_0: direct sums of characters of G_0 and of induced blocks Ind_K^{G_0} chi (K <= G_0 of index <= d), combined with
a character lambda of G (U_g psi = lambda_g psi).  Consequence: for the regular Z_n action every twist is LU-trivial,
so only characters matter there.  Each restart samples a new (phi, lambda) class (plain = phi trivial is one class),
builds the phased-orbit basis by label propagation, then L-BFGS on cut-orbit representatives to a stationary point,
then matrix-free Levenberg-Marquardt with the analytic Jacobian.
"""
import itertools
import math
import time

import numpy as np
from scipy.optimize import minimize

from strategies.r1s3 import _GF, _prime_power, _closure, _polish

NAME = "r2s1"
PARENT = "r1s3"
IDEA = ("Tensor-induced monomial actions of PSL/AGL (twist classes = monomial reps of the point stabiliser x chars of G),"
        " phased-orbit basis, L-BFGS on cut-orbit reps + analytic-Jacobian LM; one new twist class per restart.")


# ---------------------------------------------------------------- permutation generators
def _gens(kind, n):
    if kind == "cyclic":
        return [tuple((i + 1) % n for i in range(n))]
    if kind == "agl":
        F = _GF(n)
        prim = next(a for a in range(2, n) if len({_mpow(F, a, e) for e in range(n - 1)}) == n - 1) if n > 2 else 1
        return [tuple(F.add_t[x][1] for x in range(n)), tuple(F.mul_t[prim][x] for x in range(n))]
    q = n - 1
    F = _GF(q)
    inf = q
    squares = sorted({F.mul_t[a][a] for a in range(1, q)})
    # one generator of the (cyclic) group of nonzero squares suffices
    sgen = [s for s in squares if len({_mpow(F, s, e) for e in range(1, q)}) == len(squares)][:1]
    gens = [tuple(inf if x == inf else F.add_t[x][1] for x in range(q + 1))]
    gens += [tuple(inf if x == inf else F.mul_t[s][x] for x in range(q + 1)) for s in sgen if s != 1]
    gens.append(tuple(0 if x == inf else (inf if x == 0 else F.neg[F.inv[x]]) for x in range(q + 1)))
    return gens


def _mpow(F, a, e):
    r = 1
    for _ in range(e):
        r = F.mul_t[r][a]
    return r


# ---------------------------------------------------------------- twisted invariant subspace
class TwistedAnsatz:
    def __init__(self, problem, kind, gens, twists, lams, label):
        n, d = problem.n, problem.d
        self.n, self.d, self.label, self.shape = n, d, label, problem.shape
        N = d ** n
        dig = np.indices(problem.shape).reshape(n, N)  # dig[j] = level of party j
        weights = d ** np.arange(n - 1, -1, -1)
        edges = []
        for pi, tw, lam in zip(gens, twists, lams):
            # U|x> = prod_j ph_j(x_j) |y>,  y_{pi(j)} = p_j(x_j)
            y = np.zeros(N, dtype=np.int64)
            c = np.ones(N, complex)
            for j in range(n):
                p, ph = tw[j]
                y += p[dig[j]] * weights[pi[j]]
                c *= ph[dig[j]]
            edges.append((y, c / lam))  # psi[y(i)] = c_i psi[i]
        lab = np.arange(N)
        phs = np.ones(N, complex)
        for _ in range(4 * N):
            changed = False
            for y, c in edges:
                L2 = np.empty_like(lab)
                L2[y] = lab
                P2 = np.empty_like(phs)
                P2[y] = c * phs
                m = L2 < lab
                if m.any():
                    lab[m], phs[m], changed = L2[m], P2[m], True
                L3 = lab[y]
                P3 = phs[y] / c
                m = L3 < lab
                if m.any():
                    lab[m], phs[m], changed = L3[m], P3[m], True
            while True:  # pointer jumping: psi[i] = phs[i] psi[lab[i]]
                l2 = lab[lab]
                if np.array_equal(l2, lab):
                    break
                phs = phs * phs[lab]
                lab = l2
            if not changed:
                break
        dead = np.zeros(N, bool)
        for y, c in edges:
            bad = np.abs(phs[y] - c * phs) > 1e-8
            dead[lab[bad]] = True
        alive = ~dead[lab]
        roots, inv = np.unique(lab[alive], return_inverse=True)
        self.dim = len(roots)
        self.idx = np.nonzero(alive)[0]
        self.inv = inv
        counts = np.bincount(inv, minlength=self.dim)
        self.s = 1.0 / np.sqrt(np.maximum(counts, 1))
        self.ph = phs[alive]
        self.N = N
        # cut-orbit representatives under the permutation part
        perms = _closure(gens, n)
        self.reps = _cut_reps(problem, perms)
        self.gsize = len(perms)
        # position of each alive basis index inside each representative flattening
        ar = np.arange(N).reshape(problem.shape)
        self.pos = []
        for p, ip, w in self.reps:
            Q = ar.transpose(p).ravel()
            posg = np.empty(N, dtype=np.int64)
            posg[Q] = np.arange(N)
            self.pos.append(posg[self.idx])
        self.D = problem.D

    def vals(self, c):
        return (c * self.s)[self.inv] * self.ph

    def mats(self, v):
        """Flattenings of the state with alive amplitudes v at the representative cuts."""
        out = []
        for pos in self.pos:
            M = np.zeros(self.N, complex)
            M[pos] = v
            out.append(M.reshape(self.D, -1))
        return out

    def pull(self, Gs):
        """B^dagger applied to the sum over reps of tensors given in flattened form."""
        g = sum(G.ravel()[pos] for G, pos in zip(Gs, self.pos)) * np.conj(self.ph)
        m = self.dim
        return (np.bincount(self.inv, g.real, m) + 1j * np.bincount(self.inv, g.imag, m)) * self.s

    def embed(self, c):
        out = np.zeros(self.N, complex)
        out[self.idx] = (c * self.s)[self.inv] * self.ph
        return out.reshape(self.shape)

    def pullback(self, G):
        g = G.ravel()[self.idx] * np.conj(self.ph)
        m = self.dim
        return (np.bincount(self.inv, g.real, m) + 1j * np.bincount(self.inv, g.imag, m)) * self.s


def _cut_reps(problem, perms):
    n = problem.n

    def key(S):
        S = tuple(sorted(S))
        if n % 2 == 0:
            Sc = tuple(sorted(set(range(n)) - set(S)))
            return min(S, Sc)
        return S

    orbit_of, reps = {}, []
    for idx, (S, _) in enumerate(problem.cuts):
        kS = key(S)
        if kS in orbit_of:
            reps[orbit_of[kS]][1] += 1
            continue
        r = len(reps)
        reps.append([idx, 1])
        for g in perms:
            orbit_of.setdefault(key([g[s] for s in S]), r)
    out = []
    for i, w in reps:
        S, Sc = problem.cuts[i]
        p = S + Sc
        out.append((p, list(np.argsort(p)), w))
    return out


# ---------------------------------------------------------------- objective, Jacobian, LM
def _residuals(problem, ans, c):
    D = problem.D
    eye = np.eye(D)
    Ms = ans.mats(ans.vals(c))
    As = [np.sqrt(w) * (D * (M @ M.conj().T) - eye) for M, (p, ip, w) in zip(Ms, ans.reps)]
    return Ms, As


def _JT(problem, ans, Ms, Us):
    """J^T U pulled back to the orbit coordinates (complex vector; real/imag = d/dRe, d/dIm)."""
    D = problem.D
    return ans.pull([(2 * D * np.sqrt(w)) * (U @ M) for (p, ip, w), M, U in zip(ans.reps, Ms, Us)])


def _J(problem, ans, Ms, v):
    D = problem.D
    dMs = ans.mats(ans.vals(v))
    out = []
    for (p, ip, w), M, dM in zip(ans.reps, Ms, dMs):
        W = dM @ M.conj().T
        out.append(np.sqrt(w) * D * (W + W.conj().T))
    return out


def _fg(problem, ans, c):
    Ms, As = _residuals(problem, ans, c)
    f = sum(np.vdot(A, A).real for A in As)
    return f, 2 * _JT(problem, ans, Ms, As)


def _rep_metrics(problem, ans, c):
    """max_err (exact: cut errors are constant on cut orbits) and 2*sum_cuts err^2 at the normalised state."""
    c = c / np.linalg.norm(c)
    D = problem.D
    eye = np.eye(D)
    errs, s2 = [], 0.0
    for M, (p, ip, w) in zip(ans.mats(ans.vals(c)), ans.reps):
        e2 = np.linalg.norm(D * (M @ M.conj().T) - eye) ** 2 / D
        errs.append(np.sqrt(e2))
        s2 += w * e2
    return float(max(errs)), 2 * s2


def _lm(problem, ans, c, t_end, log, restart, iters=30, cg_iters=60):
    """Levenberg-Marquardt with the analytic Jacobian, matrix-free CG on (J^T J + mu I) dx = -J^T r."""
    mu = 1e-3
    f, g = _fg(problem, ans, c)
    for it in range(iters):
        if time.time() > t_end or f < 1e-26:
            break
        Ms, As = _residuals(problem, ans, c)
        b = -_JT(problem, ans, Ms, As)

        def A_op(v):
            return _JT(problem, ans, Ms, _J(problem, ans, Ms, v)) + mu * v

        # complex CG in the real inner product Re<.,.>
        x = np.zeros_like(b)
        r = b.copy()
        pdir = r.copy()
        rr = np.vdot(r, r).real
        rr0 = rr
        for _ in range(cg_iters):
            Ap = A_op(pdir)
            den = np.vdot(pdir, Ap).real
            if not den > 0:
                break
            alpha = rr / den
            x += alpha * pdir
            r -= alpha * Ap
            rr_new = np.vdot(r, r).real
            if rr_new < 1e-24 * rr0:
                break
            pdir = r + (rr_new / rr) * pdir
            rr = rr_new
        fc, gc = _fg(problem, ans, c + x)
        if fc < f:
            c, f, g = c + x, fc, gc
            mu = max(mu / 5, 1e-15)
        else:
            mu *= 8
        if it % 3 == 0 or f < 1e-20:
            me, s2 = _rep_metrics(problem, ans, c)
            log({"max_err": me, "sum2err2": s2, "loss": f, "grad_norm": float(np.linalg.norm(g)),
                 "phase": "lm", "it": it, "mu": mu, "restart": restart, "ansatz": ans.label})
        if mu > 1e8:
            break
    return c, f, g




# ---------------------------------------------------------------- finite permutation group helpers
def _comp(a, b):  # (a o b)(x) = a(b(x))
    return tuple(a[x] for x in b)


def _pinv(a):
    out = [0] * len(a)
    for i, x in enumerate(a):
        out[x] = i
    return tuple(out)


def _gen_set(K, n):
    ident = tuple(range(n))
    gens, cur = [], {ident}
    for x in sorted(K, key=lambda y: -_order(y)):
        if x not in cur:
            gens.append(x)
            cur = set(_closure(gens, n))
            if len(cur) == len(K):
                break
    return gens


def _order(x):
    ident = tuple(range(len(x)))
    k, y = 1, x
    while y != ident:
        y = _comp(x, y)
        k += 1
    return k


def _characters(K, n):
    """All characters of the permutation group K, as (e, {elem: k}) meaning chi(elem) = exp(2 pi i k / e)."""
    ident = tuple(range(n))
    if len(K) == 1:
        return [(1, {ident: 0})]
    gens = _gen_set(K, n)
    ords = [_order(g) for g in gens]
    e = 1
    for o in ords:
        e = e * o // math.gcd(e, o)
    out = []
    for ks in itertools.product(*[range(o) for o in ords]):
        imgs = [k * (e // o) for k, o in zip(ks, ords)]
        vals, queue, ok = {ident: 0}, [ident], True
        qi = 0
        while ok and qi < len(queue):
            x = queue[qi]
            qi += 1
            for s, v in zip(gens, imgs):
                y = _comp(s, x)
                w = (vals[x] + v) % e
                if y in vals:
                    if vals[y] != w:
                        ok = False
                        break
                else:
                    vals[y] = w
                    queue.append(y)
        if ok:
            out.append((e, vals))
    return out


class _Induced:
    """Point-stabiliser data of a transitive permutation group and its monomial twist pieces."""

    def __init__(self, gens, n, d):
        self.n, self.d, self.gens = n, d, gens
        G = _closure(gens, n)
        self.order = len(G)
        H = [g for g in G if g[0] == 0]
        t = {}
        for g in G:
            t.setdefault(g[0], g)
        self.transitive = len(t) == n
        self.t = [t[i] for i in range(n)] if self.transitive else None
        self.H = H
        if self.transitive:
            tinv = [_pinv(x) for x in self.t]
            self.h = [[_comp(tinv[g[i]], _comp(g, self.t[i])) for i in range(n)] for g in gens]
        self.Gchars = _characters(G, n) if len(G) <= 2000 else [(1, {g: 0 for g in G})]
        self.Hchars = _characters(H, n)
        # induced blocks Ind_K^H chi for proper subgroups K of index 2..d (K generated by <= 2 elements)
        subs = {}
        for a in H:
            for b in H:
                K = frozenset(_closure([a, b], n))
                m = len(H) // len(K)
                if 2 <= m <= d:
                    subs.setdefault(K, m)
        self.blocks = []
        for K, m in sorted(subs.items(), key=lambda kv: (kv[1], sorted(kv[0]))):
            Kl = sorted(K)
            for ci, ch in enumerate(_characters(Kl, n)):
                self.blocks.append((m, Kl, ch, f"Ind[{len(Kl)}]{ci}"))

    def block_ops(self, Kl, ch):
        e, vals = ch
        Kset = set(Kl)
        reps, covered = [], set()
        for h in self.H:
            if h not in covered:
                reps.append(h)
                covered |= {_comp(h, k) for k in Kl}
        coset = {}
        for a, r in enumerate(reps):
            for k in Kl:
                coset[_comp(r, k)] = a
        rinv = [_pinv(r) for r in reps]
        m = len(reps)
        ops = {}
        for h in self.H:
            p, ph = np.empty(m, np.int64), np.empty(m, complex)
            for a, r in enumerate(reps):
                y = _comp(h, r)
                b = coset[y]
                k = _comp(rinv[b], y)
                assert k in Kset
                p[a], ph[a] = b, np.exp(2j * np.pi * vals[k] / e)
            ops[h] = (p, ph)
        return ops

    def sample(self, rng):
        """Random phi = (+) of pieces filling d levels, and a character lambda of G. Returns (phi ops, lam, key)."""
        d = self.d
        pieces, rem = [], d
        while rem > 0:
            fits = [b for b in self.blocks if b[0] <= rem]
            if fits and rng.random() < 0.5:
                pieces.append(("B", fits[int(rng.integers(len(fits)))]))
                rem -= pieces[-1][1][0]
            else:
                pieces.append(("C", int(rng.integers(len(self.Hchars)))))
                rem -= 1
        lam_i = int(rng.integers(len(self.Gchars)))
        key = (tuple(sorted(("C%d" % p[1]) if p[0] == "C" else p[1][3] for p in pieces)), lam_i)
        mats = {h: (np.zeros(d, np.int64), np.ones(d, complex)) for h in self.H}
        off = 0
        for kind, pc in pieces:
            if kind == "C":
                e, vals = self.Hchars[pc]
                for h in self.H:
                    mats[h][0][off] = off
                    mats[h][1][off] = np.exp(2j * np.pi * vals[h] / e)
                off += 1
            else:
                m, Kl, ch, _ = pc
                for h, (p, ph) in self.block_ops(Kl, ch).items():
                    mats[h][0][off:off + m] = p + off
                    mats[h][1][off:off + m] = ph
                off += m
        e, vals = self.Gchars[lam_i]
        lams = [np.exp(2j * np.pi * vals[g] / e) for g in self.gens]
        twists = [[mats[hh] for hh in hrow] for hrow in self.h]
        return twists, lams, key


def _is_plain(key):
    return key[1] == 0 and all(k == "C0" for k in key[0])


# ---------------------------------------------------------------- search
def search(problem, rng, budget_s, log):
    try:
        from threadpoolctl import threadpool_limits
    except ImportError:
        return _search(problem, rng, budget_s, log)
    with threadpool_limits(1):  # 256-size BLAS is not faster with more threads here (see r1s1 finding)
        return _search(problem, rng, budget_s, log)


def _search(problem, rng, budget_s, log):
    t0 = time.time()
    t_end = t0 + budget_s
    n, d = problem.n, problem.d
    kinds = []
    if _prime_power(n - 1):
        kinds.append("psl")
    if _prime_power(n):
        kinds.append("agl")
    if not kinds:
        kinds.append("cyclic")
    groups = {}
    for kind in kinds:
        I = _Induced(_gens(kind, n), n, d)
        if I.transitive:
            groups[kind] = I
    kinds = [k for k in kinds if k in groups]
    N = d ** n
    dmin = 2
    dmax = max(64, N // 16)
    used = {k: set() for k in kinds}
    best, best_err = None, float("inf")
    restart = 0
    cap0 = max(budget_s / 9.0, 4.0)
    raw_log, last_log = log, [0.0]
    stats = {}
    log({"phase": "groups", "restart": 0, "groups": {k: {"order": I.order, "stab": len(I.H),
         "stab_chars": len(I.Hchars), "blocks": len(I.blocks), "G_chars": len(I.Gchars)} for k, I in groups.items()}})

    def log(m, force=False):  # throttle: tiny cases run thousands of sub-second restarts
        now = time.time()
        if force or now - last_log[0] > 0.5:
            last_log[0] = now
            raw_log(m)

    while time.time() < t_end - 0.5:
        kind = kinds[restart % len(kinds)]
        restart += 1
        I = groups[kind]
        ans = None
        for attempt in range(30):
            twists, lams, key = I.sample(rng)
            if key in used[kind] and attempt < 29:
                continue
            used[kind].add(key)
            lab = f"{kind}:{'+'.join(key[0])}|lam{key[1]}"
            a = TwistedAnsatz(problem, kind, I.gens, twists, lams, lab)
            if dmin <= a.dim <= dmax:
                a.label += f",dim={a.dim}"
                ans = a
                break
        if ans is None:
            log({"phase": "empty", "restart": restart, "ansatz": kind})
            continue
        m = ans.dim
        c0 = (rng.normal(size=m) + 1j * rng.normal(size=m))
        c0 /= np.linalg.norm(c0)
        x0 = np.concatenate([c0.real, c0.imag])
        st = {"it": 0, "hist": [], "tlog": time.time(), "why": "lbfgs_done"}
        cap = cap0 * min(2.5, max(1.0, m / 500.0))
        t_rs = min(t_end, time.time() + cap)

        def fg(x):
            f, g = _fg(problem, ans, x[:m] + 1j * x[m:])
            st["g"] = g
            return f, np.concatenate([g.real, g.imag])

        def cb(intermediate_result):
            xk, f = intermediate_result.x, float(intermediate_result.fun)
            st["it"] += 1
            h = st["hist"]
            h.append(f)
            now = time.time()
            if now - st["tlog"] > 2.0:
                st["tlog"] = now
                me, s2 = _rep_metrics(problem, ans, xk[:m] + 1j * xk[m:])
                log({"max_err": me, "sum2err2": s2, "loss": f, "grad_norm": float(np.linalg.norm(st["g"])),
                     "it": st["it"], "restart": restart, "phase": "lbfgs", "ansatz": ans.label})
            if f < 1e-22:
                st["why"] = "hit"
                raise StopIteration
            if now > t_rs:
                st["why"] = "time_limit"
                raise StopIteration
            if len(h) > 100 and h[-100] - f < 1e-5 * f:
                st["why"] = "stationary"
                raise StopIteration

        res = minimize(fg, x0, jac=True, method="L-BFGS-B", callback=cb,
                       options={"maxiter": 10 ** 6, "maxcor": 30, "ftol": 0.0, "gtol": 1e-12, "maxfun": 10 ** 7})
        c = res.x[:m] + 1j * res.x[m:]
        me, _ = _rep_metrics(problem, ans, c)
        lm_t = min(t_end, time.time() + (max(3.0, 0.1 * cap) if me < 1e-2 else 0.04 * cap))
        c, f, g = _lm(problem, ans, c, lm_t, log, restart, iters=60 if me < 1e-2 else 3,
                      cg_iters=60 if me < 1e-2 else 20)
        me, s2 = _rep_metrics(problem, ans, c)
        gn = float(np.linalg.norm(g))
        conv = st["why"] != "time_limit"
        sk = stats.setdefault(kind + ("-plain" if _is_plain(key) else "-induced"),
                              {"n": 0, "conv": 0, "errs": [], "s2": [], "conv_errs": []})
        sk["n"] += 1
        sk["conv"] += conv
        sk["errs"].append(round(me, 6))
        sk["s2"].append(round(s2, 3))
        if conv:
            sk["conv_errs"].append(round(me, 6))
        log({"max_err": me, "sum2err2": s2, "loss": f, "grad_norm": gn, "rel_grad": gn / max(f, 1e-300),
             "it": st["it"], "restart": restart, "phase": "restart_end", "status": st["why"],
             "converged": conv, "ansatz": ans.label, "dim": ans.dim, "group_order": ans.gsize},
            force=(time.time() - t_rs + cap > 1.0) or me < best_err)
        psi = ans.embed(c)
        psi /= np.linalg.norm(psi)
        err = me
        if 1e-12 < err < 1e-3:
            psi, err = _polish(problem, psi, t_end, log, ans.label)
        if err < best_err:
            best, best_err = psi.copy(), err
        if best_err < 1e-12:
            break
    for sk in stats.values():  # keep the summary small on tiny cases
        e = np.array(sk["errs"])
        sk.update(best=float(e.min()), median=float(np.median(e)), worst=float(e.max()))
        for k in ("errs", "s2", "conv_errs"):
            sk[k] = sk[k][:40]
    log({"phase": "summary", "restart": restart, "max_err": best_err, "groups": stats}, force=True)
    return best if best is not None else problem.random_state(rng)
