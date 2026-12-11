"""Twisted-symmetry ansatz (r1s3 lineage): optimise inside the subspace of states that are eigenvectors of a
*monomial* group action  U_g = (L_{g,0} (x) ... (x) L_{g,n-1}) o P(pi_g),  U_g psi = lambda_g psi, where pi_g runs
over a transitive permutation group of the parties (AGL(1,q) for n = q, PSL(2,q) for n = q + 1, cyclic Z_n) and the
L_{g,j} are local monomial operators on C^d (level permutations x -> a x + b over GF(d) or Z_d, combined with
additive-character / Z_d-Pauli / Frobenius phases). Only the generators are needed: the invariant subspace is
spanned by phased orbit sums of computational basis vectors, found by vectorised label propagation (orbits whose
phases are inconsistent are killed). Cut errors are LU invariant, so the loss sum_cuts ||D MM^+ - I||^2 is evaluated
on cut-orbit representatives of the permutation part only. L-BFGS to a stationary point, then matrix-free
Levenberg-Marquardt with the analytic Jacobian (CG on the Gauss-Newton normal equations) inside the subspace.
Restart 1 per group is the untwisted (plain) subspace; later restarts draw random twists and characters.
"""
import time

import numpy as np
from scipy.optimize import minimize

from strategies.r1s3 import _GF, _prime_power, _closure, _agl, _psl, _polish

NAME = "r2s1"
PARENT = "r1s3"
IDEA = ("Invariant subspaces of monomial (perm x local affine/Pauli/phase twist x character) actions of AGL/PSL/Z_n, "
        "phased-orbit basis, L-BFGS on cut-orbit reps + analytic-Jacobian matrix-free LM; plain then random twists.")


# ---------------------------------------------------------------- local monomial operators on C^d
class _Local:
    """Local monomial ops V|x> = ph[x] |p[x]>, stored as (p, ph)."""

    def __init__(self, d):
        self.d = d
        pp = _prime_power(d)
        self.F = _GF(d) if pp else None
        x = np.arange(d)
        self.ident = (x.copy(), np.ones(d, complex))
        self.w = np.exp(2j * np.pi / d)

    def random(self, rng, p_id=0.25):
        d, F = self.d, self.F
        x = np.arange(d)
        if rng.random() < p_id:
            return self.ident
        # level permutation
        r = rng.random()
        if F is not None and r < 0.6:
            a = int(rng.integers(1, d))
            b = int(rng.integers(d)) if rng.random() < 0.6 else 0
            p = np.array([F.add_t[F.mul_t[a][v]][b] for v in x])
            if F.k > 1 and rng.random() < 0.3:  # Frobenius x -> x^p first
                frob = np.array([self._pow(v, F.p) for v in x])
                p = p[frob]
        elif r < 0.8:
            p = (x + int(rng.integers(d))) % d
        else:
            p = x.copy()
        # phases
        r = rng.random()
        if r < 0.35:
            ph = np.ones(d, complex)
        elif F is not None and r < 0.65:
            b = int(rng.integers(d))
            ph = np.array([np.exp(2j * np.pi * self._tr(F.mul_t[b][v]) / F.p) for v in x])
        elif r < 0.9:
            ph = self.w ** ((int(rng.integers(d)) * x) % d)
        else:
            ph = np.exp(2j * np.pi * rng.integers(0, 2 * d, size=d) / (2 * d))
        return (p, ph.astype(complex))

    def _pow(self, v, e):
        F, r = self.F, 1
        for _ in range(e):
            r = F.mul_t[r][v]
        return r

    def _tr(self, v):  # absolute trace GF(p^k) -> GF(p)
        F, t, y = self.F, 0, v
        for _ in range(F.k):
            t = F.add_t[t][y]
            y = self._pow(y, F.p)
        return F.digits[t][0]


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


# ---------------------------------------------------------------- ansatz sampling
def _sample_ansatz(problem, kind, rng, plain, loc, dmin, dmax, cache):
    n, d = problem.n, problem.d
    gens = _gens(kind, n)
    if plain:
        key = (kind, "plain")
        if key not in cache:
            tw = [[loc.ident] * n for _ in gens]
            cache[key] = TwistedAnsatz(problem, kind, gens, tw, [1.0] * len(gens), f"{kind}-plain")
        a = cache[key]
        return a if 0 < a.dim <= dmax else None
    for attempt in range(25):
        mode = rng.choice(["global", "site", "mixed"])
        twists, desc = [], []
        for g in gens:
            if mode == "global":
                V = loc.random(rng)
                tw = [V] * n
            elif mode == "site":
                tw = [loc.random(rng, p_id=0.5) for _ in range(n)]
            else:  # same level perm everywhere, site-dependent phases
                V = loc.random(rng)
                tw = []
                for _ in range(n):
                    W = loc.random(rng, p_id=0.5)
                    tw.append((V[0], V[1] * W[1]))
            twists.append(tw)
        lams = [1.0 if rng.random() < 0.5 else np.exp(2j * np.pi * rng.integers(2 * d) / (2 * d)) for _ in gens]
        lab = f"{kind}-{mode}-lam{[int(round(np.angle(l) / (np.pi / d))) % (2 * d) for l in lams]}"
        a = TwistedAnsatz(problem, kind, gens, twists, lams, lab)
        if dmin <= a.dim <= dmax:
            a.label += f",dim={a.dim}"
            return a
    return None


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
    kinds.append("cyclic")
    loc = _Local(d)
    N = d ** n
    dmin = max(2, min(64, N // 2048))
    dmax = max(64, N // 16)
    cache = {}
    best, best_err = None, float("inf")
    restart = 0
    n_restarts_cap = max(budget_s / 9.0, 4.0)
    raw_log, last_log = log, [0.0]
    stats = {}

    def log(m, force=False):  # throttle: tiny cases run thousands of sub-second restarts
        now = time.time()
        if force or now - last_log[0] > 0.5:
            last_log[0] = now
            raw_log(m)

    while time.time() < t_end - 0.5:
        kind = kinds[restart % len(kinds)]
        plain = restart < len(kinds)
        restart += 1
        ans = _sample_ansatz(problem, kind, rng, plain, loc, dmin, dmax, cache)
        if ans is None:
            log({"phase": "empty", "restart": restart, "ansatz": kind})
            continue
        m = ans.dim
        c0 = (rng.normal(size=m) + 1j * rng.normal(size=m))
        c0 /= np.linalg.norm(c0)
        x0 = np.concatenate([c0.real, c0.imag])
        st = {"it": 0, "hist": [], "tlog": time.time(), "why": "lbfgs_done"}
        t_rs = min(t_end, time.time() + n_restarts_cap)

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
        # LM: short confirmation/polish at a plateau, full polish near a solution
        lm_t = min(t_end, time.time() + (max(3.0, 0.1 * n_restarts_cap) if me < 1e-2 else 0.04 * n_restarts_cap))
        c, f, g = _lm(problem, ans, c, lm_t, log, restart, iters=60 if me < 1e-2 else 3,
                      cg_iters=60 if me < 1e-2 else 20)
        me, s2 = _rep_metrics(problem, ans, c)
        gn = float(np.linalg.norm(g))
        conv = st["why"] != "time_limit"
        sk = stats.setdefault(kind + ("-plain" if plain else "-twisted"), {"n": 0, "conv": 0, "errs": [], "s2": []})
        sk["n"] += 1
        sk["conv"] += conv
        sk["errs"].append(round(me, 6))
        sk["s2"].append(round(s2, 3))
        log({"max_err": me, "sum2err2": s2, "loss": f, "grad_norm": gn, "rel_grad": gn / max(f, 1e-300),
             "it": st["it"], "restart": restart, "phase": "restart_end", "status": st["why"],
             "converged": conv, "ansatz": ans.label, "dim": ans.dim, "group_order": ans.gsize},
            force=(time.time() - t_rs + n_restarts_cap > 1.0) or me < best_err)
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
        if len(e) > 40:
            sk["errs"], sk["s2"] = sk["errs"][:40], sk["s2"][:40]
    log({"phase": "summary", "restart": restart, "max_err": best_err, "groups": stats}, force=True)
    return best if best is not None else problem.random_state(rng)
