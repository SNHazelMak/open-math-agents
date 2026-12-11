"""Code-twisted symmetric subspaces (r2s1 lineage).

Ansatz: joint eigenspaces of H = S x| G, where G is a 2-transitive permutation group of the parties (PSL(2,q) on n = q+1
points, AGL(1,q) on n = q points; Z_n only as a fallback) and S is an abelian group of generalised Pauli operators
built from STRUCTURED G-invariant codes instead of random site twists:
    S = < Z(b) : b in M_Z >  x  < X(a) : a in M_X >,   M = B (x) L,
with B an F_p[G]-submodule of the permutation module F_p^n (repetition, extended Hamming, even weight, ... found as
spans of G-orbits of seed vectors), L an F_p-subspace of F_d (d = p^k), X(a)|x> = |x+a>, Z(b)|x> = w^{tr(b.x)}|x>,
and tr(M_X . M_Z) = 0 so S is abelian.  The eigen-characters are G-invariant by construction:
mu(v) = w^{tr(e * sum_j v_j)} (e in F_d) on S, and a 1-dim character of G on the permutation generators (e.g. the
Z_7 characters of AGL(1,8) = 2^3:7, never sampled before).  A non-global module (e.g. extended Hamming) gives a per-site
(not V^{(x)n}) twist with consistent cocycle characters by construction, unlike random site twists which almost always
generate huge groups.
Each (group, M_Z, M_X, e_Z, e_X, lambda) class whose subspace dimension lies in a window is one restart; every restart
is run to a stationary point (L-BFGS, stationarity test) and confirmed with analytic-Jacobian LM (r2s1 helpers).
The first restart per group is the plain permutation-invariant subspace (finds AME(6,4), AME(4,4)).
"""
import itertools
import time

import numpy as np
from scipy.optimize import minimize

from strategies.r1s3 import _GF, _prime_power, _closure, _polish
from strategies.r2s1 import TwistedAnsatz, _gens, _fg, _lm, _rep_metrics, _Local, _sample_ansatz

NAME = "r3s1"
PARENT = "r2s1"
IDEA = ("Eigenspaces of (G-invariant CSS Pauli code group S from F_p[G]-submodules, e.g. ext. Hamming (x) F_q) x| PSL/AGL "
        "with G-invariant characters (incl. Z_7 chars of AGL); one class per restart, each run to stationarity.")


# ---------------------------------------------------------------- F_p linear algebra
def _rref(rows, p):
    """Row-reduced basis (tuple of tuples) of the F_p span of rows."""
    A = [list(r) for r in rows if any(r)]
    if not A:
        return ()
    A = np.array(A, dtype=np.int64) % p
    r = 0
    m, ncol = A.shape
    for c in range(ncol):
        piv = next((i for i in range(r, m) if A[i, c]), None)
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, c]), p - 2, p)) % p
        for i in range(m):
            if i != r and A[i, c]:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
        if r == m:
            break
    return tuple(tuple(int(x) for x in row) for row in A[:r])


def _module(seed, perms, p):
    """F_p span of the orbit of a vector under the permutation generators (vectors in F_p^n, (pi v)_{pi(j)} = v_j)."""
    basis = _rref([seed], p)
    while True:
        new = list(basis)
        for b in basis:
            for pi in perms:
                w = [0] * len(b)
                for j, x in enumerate(b):
                    w[pi[j]] = x
                new.append(tuple(w))
        nb = _rref(new, p)
        if nb == basis:
            return basis
        basis = nb


class _Field:
    def __init__(self, d):
        self.d = d
        self.F = _GF(d)
        self.p, self.k = self.F.p, self.F.k
        loc = _Local(d)
        self.tr = [loc._tr(v) for v in range(d)]
        self.w = np.exp(2j * np.pi / self.p)
        # F_p-subspaces L of F_d spanned by one element (up to F_p^*), and the whole field
        lines, seen = [], set()
        for c in range(1, d):
            span = frozenset(self._fp_mul(t, c) for t in range(self.p))
            if span not in seen:
                seen.add(span)
                lines.append(("c%d" % c, [c]))
        if self.k > 1:
            lines.append(("F", [self._enc_unit(i) for i in range(self.k)]))
        self.L = lines

    def _pow(self, v, e):
        r = 1
        for _ in range(e):
            r = self.F.mul_t[r][v]
        return r

    def _fp_mul(self, t, c):  # t in F_p (as field element t*1)
        r = 0
        for _ in range(t):
            r = self.F.add_t[r][c]
        return r

    def _enc_unit(self, i):
        return self.F.p ** i

    def scale(self, vec_fp, c):
        """F_p vector (length n) times field element c -> list of field elements."""
        return [self._fp_mul(int(t), c) for t in vec_fp]

    def dot_tr(self, a, b):
        s = 0
        for x, y in zip(a, b):
            s = self.F.add_t[s][self.F.mul_t[x][y]]
        return self.tr[s]


def _fsum(v, fld):
    s = 0
    for x in v:
        s = fld.F.add_t[s][x]
    return s


def _code_gens(B, Lgen, fld):
    """F_p-generators (field-element vectors) of the module B (x) L."""
    return [fld.scale(b, c) for b in B for c in Lgen]


def _pauli_twist(kind, v, fld):
    """Per-site monomial ops (p, ph) of X(v) or Z(v)."""
    d, F = fld.d, fld.F
    x = np.arange(d)
    out = []
    for vj in v:
        if kind == "X":
            out.append((np.array([F.add_t[t][vj] for t in x]), np.ones(d, complex)))
        else:
            out.append((x.copy(), np.array([fld.w ** fld.tr[F.mul_t[vj][t]] for t in x], complex)))
    return out


def _perm_order(g):
    k, y, ident = 1, g, tuple(range(len(g)))
    while y != ident:
        y = tuple(g[i] for i in y)
        k += 1
    return k


def _is_character(gens, orders, js, max_order=5000):
    """Does g_i -> exp(2 pi i js_i / ord_i) extend to a homomorphism of the generated permutation group?"""
    import math
    e = 1
    for o in orders:
        e = e * o // math.gcd(e, o)
    imgs = [j * (e // o) for j, o in zip(js, orders)]
    ident = tuple(range(len(gens[0])))
    vals, queue = {ident: 0}, [ident]
    while queue:
        x = queue.pop()
        for s, v in zip(gens, imgs):
            y = tuple(s[i] for i in x)
            w = (vals[x] + v) % e
            if y in vals:
                if vals[y] != w:
                    return False
            else:
                if len(vals) > max_order:
                    return True  # too large to check; label propagation will kill it if inconsistent
                vals[y] = w
                queue.append(y)
    return True


def _classes(problem, kind, fld, rng):
    """Enumerate (M_Z, M_X, e_Z, e_X, lambda) classes for group `kind`; returns list of dict specs."""
    n = problem.n
    gens = _gens(kind, n)
    p = fld.p
    seeds = []
    for t in range(1, n + 1):
        Ts = list(itertools.combinations(range(n), t))
        if len(Ts) > 40:
            Ts = [Ts[i] for i in rng.choice(len(Ts), 40, replace=False)]
        for T in Ts:
            seeds.append(tuple(1 if j in T else 0 for j in range(n)))
    seeds.append(tuple([1, p - 1] + [0] * (n - 2)))
    mods = {}
    for s in seeds:
        B = _module(s, gens, p)
        if 0 < len(B) < n:  # proper nonzero submodules (the full module is too large for S)
            mods.setdefault(B, len(B))
    mods = sorted(mods.items(), key=lambda kv: kv[1])
    # binary-type modules tensored with F_p-subspaces of F_d
    opts = [(None, 0, "-", False)]
    for B, kB in mods:
        for lname, Lg in fld.L:
            opts.append(((B, Lg), kB * len(Lg), f"B{kB}{lname}", kB > 1))
    # characters of G on the permutation generators: lambda_g = exp(2 pi i j / ord(g)) (inconsistent ones die)
    orders = [_perm_order(g) for g in gens]
    out = []
    seen = set()
    for (mz, kz, nz, sz), (mx, kx, nx, sx) in itertools.product(opts, opts):
        if mz is None and mx is None:
            continue
        gz = _code_gens(*mz, fld) if mz else []
        gx = _code_gens(*mx, fld) if mx else []
        if any(fld.dot_tr(a, b) for a in gx for b in gz):
            continue
        # LU dedupe: local x -> s x maps (L_Z, L_X) -> (L_Z/s, s L_X), Frobenius squares both; keep c_Z*c_X class
        if mz and mx and len(mz[1]) == 1 and len(mx[1]) == 1:
            q = fld.F.mul_t[mz[1][0]][mx[1][0]]
            orb = [q]
            for _ in range(fld.k - 1):
                orb.append(fld.F.mul_t[orb[-1]][orb[-1]] if fld.p == 2 else fld._pow(orb[-1], fld.p))
            qk = min(orb)
        else:
            qk = None
        base = (mz[0] if mz else None, mx[0] if mx else None, len(mz[1]) if mz else 0, len(mx[1]) if mx else 0, qk)
        for ez in (range(fld.d) if gz else [0]):
            for ex in (range(fld.d) if gx else [0]):
                ev = tuple(fld.tr[fld.F.mul_t[e][_fsum(v, fld)]] for e, vs in ((ez, gz), (ex, gx)) for v in vs)
                if (base, ev) in seen:
                    continue
                seen.add((base, ev))
                out.append({"kind": kind, "gz": gz, "gx": gx, "ez": ez, "ex": ex, "logS": kz + kx,
                            "lam": [0] * len(gens), "label": f"{kind}:Z{nz}e{ez}|X{nx}e{ex}",
                            "prio": 2 if (sz or sx) else 0})
    # plain subspace with nontrivial G-characters (only for groups with an abelian quotient)
    for js in itertools.product(*[range(o) for o in orders]):
        if any(js) and _is_character(gens, orders, js):
            out.append({"kind": kind, "gz": [], "gx": [], "ez": 0, "ex": 0, "logS": 0, "lam": list(js),
                        "label": f"{kind}:chi{list(js)}", "prio": 1})
    return gens, orders, out


def _build(problem, spec, gens, orders, fld):
    n, d = problem.n, problem.d
    ident = (np.arange(d), np.ones(d, complex))
    G, tw, lams = [], [], []
    for g, o, j in zip(gens, orders, spec["lam"]):
        G.append(g)
        tw.append([ident] * n)
        lams.append(np.exp(2j * np.pi * j / o))
    e_id = tuple(range(n))
    for kind, key, e in (("Z", "gz", spec["ez"]), ("X", "gx", spec["ex"])):
        for v in spec[key]:
            s = 0
            for vj in v:
                s = fld.F.add_t[s][vj]
            G.append(e_id)
            tw.append(_pauli_twist(kind, v, fld))
            lams.append(fld.w ** fld.tr[fld.F.mul_t[e][s]])
    return TwistedAnsatz(problem, spec["kind"], G, tw, lams, spec["label"])


# ---------------------------------------------------------------- search
def search(problem, rng, budget_s, log):
    try:
        from threadpoolctl import threadpool_limits
    except ImportError:
        return _search(problem, rng, budget_s, log)
    with threadpool_limits(1):
        return _search(problem, rng, budget_s, log)


def _descend(problem, ans, rng, t_rs, t_end, log, restart):
    m = ans.dim
    c0 = rng.normal(size=m) + 1j * rng.normal(size=m)
    c0 /= np.linalg.norm(c0)
    x0 = np.concatenate([c0.real, c0.imag])
    st = {"it": 0, "hist": [], "tlog": time.time(), "why": "lbfgs_done", "g": None}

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
        if len(h) > 80 and h[-80] - f < 1e-6 * f:
            st["why"] = "stationary"
            raise StopIteration

    res = minimize(fg, x0, jac=True, method="L-BFGS-B", callback=cb,
                   options={"maxiter": 10 ** 6, "maxcor": 30, "ftol": 0.0, "gtol": 1e-12, "maxfun": 10 ** 7})
    c = res.x[:m] + 1j * res.x[m:]
    me, _ = _rep_metrics(problem, ans, c)
    near = me < 1e-2
    lm_t = min(t_end, time.time() + (max(3.0, 0.3 * (t_rs - time.time())) if near else 2.0))
    c, f, g = _lm(problem, ans, c, lm_t, log, restart, iters=60 if near else 3, cg_iters=60 if near else 20)
    return c, f, g, st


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
    all_kinds = kinds + ([] if "cyclic" in kinds else ["cyclic"])
    N = d ** n
    dmin, dmax = max(2, min(64, N // 2048)), max(64, N // 16)
    loc = _Local(d)
    fld = _Field(d) if _prime_power(d) else None
    raw_log, last_log = log, [0.0]

    def log(m, force=False):
        now = time.time()
        if force or now - last_log[0] > 0.5:
            last_log[0] = now
            raw_log(m)

    plain, queues, info = {}, {}, {}
    for kind in all_kinds:
        gens = _gens(kind, n)
        plain[kind] = TwistedAnsatz(problem, kind, gens, [[loc.ident] * n for _ in gens], [1.0] * len(gens),
                                    f"{kind}-plain")
        if fld is not None and kind in kinds:
            g, o, cl = _classes(problem, kind, fld, rng)
            # prefer non-global structured modules (global V^{(x)n} twists were r2s1's), then random order
            rng.shuffle(cl)
            cl.sort(key=lambda c: c["prio"])  # stable: pop() takes structured (non-global) modules first
            queues[kind] = (g, o, cl)
            info[kind] = len(cl)
    D0 = {k: a.dim for k, a in plain.items()}
    log({"phase": "setup", "restart": 0, "plain_dims": D0, "n_classes": info}, force=True)

    cap = max(4.0, min(45.0, budget_s / 4.0))
    best, best_err = None, float("inf")
    restart, stats = 0, {}
    todo = [("plain", k) for k in all_kinds if 0 < plain[k].dim <= dmax]
    ki, fb, cache = 0, 0, {}
    while time.time() < t_end - 0.5:
        if todo:
            _, kind = todo.pop(0)
            ans, cls = plain[kind], "plain"
        else:
            kind = kinds[ki % len(kinds)]
            ki += 1
            ans = None
            if kind in queues:
                g, o, cl = queues[kind]
                lo, hi = max(2, D0[kind] // 25), max(8, D0[kind] // 2)
                tb = time.time()
                while cl and time.time() - tb < 20 and time.time() < t_end - 1:
                    spec = cl.pop()
                    est = D0[kind] / (fld.p ** spec["logS"])
                    if spec["logS"] and not (lo / 2 <= est <= hi * 2):
                        continue
                    a = _build(problem, spec, g, o, fld)
                    if lo <= a.dim <= hi:
                        ans = a
                        ans.label += f",dim={a.dim}"
                        break
                    log({"phase": "reject", "restart": restart, "ansatz": spec["label"], "dim": a.dim})
            cls = "code"
            if ans is None:  # classes exhausted or none fit: r2s1-style random monomial twist or plain restart
                fb += 1
                fk = all_kinds[fb % len(all_kinds)]
                ans = _sample_ansatz(problem, fk, rng, False, loc, dmin, dmax, cache) if fb % 2 else None
                kind, cls = fk, "fallback-twist"
                if ans is None:
                    kind = kinds[fb % len(kinds)]
                    ans, cls = plain[kind], "plain"
        if ans.dim == 0:
            continue
        restart += 1
        t_rs = min(t_end, time.time() + cap)
        c, f, g, st = _descend(problem, ans, rng, t_rs, t_end, log, restart)
        me, s2 = _rep_metrics(problem, ans, c)
        gn = float(np.linalg.norm(g))
        conv = st["why"] != "time_limit"
        key = f"{kind}-{cls}"
        sk = stats.setdefault(key, {"n": 0, "conv": 0, "errs": [], "s2": [], "labels": []})
        sk["n"] += 1
        sk["conv"] += conv
        sk["errs"].append(round(me, 6))
        sk["s2"].append(round(s2, 3))
        sk["labels"].append(ans.label)
        log({"max_err": me, "sum2err2": s2, "loss": f, "grad_norm": gn, "rel_grad": gn / max(f, 1e-300),
             "it": st["it"], "restart": restart, "phase": "restart_end", "status": st["why"], "converged": conv,
             "ansatz": ans.label, "dim": ans.dim, "group_order": ans.gsize}, force=True)
        psi = ans.embed(c)
        psi /= np.linalg.norm(psi)
        err = me
        if 1e-12 < err < 1e-3:
            psi, err = _polish(problem, psi, t_end, log, ans.label)
        if err < best_err:
            best, best_err = psi.copy(), err
        if best_err < 1e-12:
            break
    for sk in stats.values():
        e = np.array(sk["errs"])
        sk.update(best=float(e.min()), median=float(np.median(e)), worst=float(e.max()))
        for k in ("errs", "s2", "labels"):
            sk[k] = sk[k][:40]
    log({"phase": "summary", "restart": restart, "max_err": best_err, "groups": stats}, force=True)
    return best if best is not None else problem.random_state(rng)
