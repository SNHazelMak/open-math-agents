"""Seeded deformation + basin hopping from abelian group-code (stabilizer-like) states, v2.

Seeds: codeword states |C> = sum_{c in C}|c>/sqrt|C| of random subgroup codes C < G^n for EVERY abelian group G of
order d (Z_d, and e.g. Z_2 x Z_2 = additive F_4 codes when d = 4), plus F_q-linear codes when d = q is a non-prime
prime power. Seeds are ranked by their exact score 2*sum_cuts err^2 (rank rho_S = |C|/(|K_S||K_Sc|), K_S = codewords
supported in S; valid for any group code). Restarts cycle over the best score tiers and an eps schedule.
Each restart: seed + eps*random, L-BFGS on f_p = sum_cuts F_c^p, F_c = ||D M M^+ - I||_F^2 (p = 1 ~ A_4), exact
threaded gradient, LM polish (r1s2) near solutions. Basin hopping (v1 used Clifford-like +-pi/2, pi coset phases,
which only mapped quantized stabilizer-like critical points to equivalent ones): non-Clifford moves, namely
(a) a random two-party entangling unitary exp(i t H) on (a in S, b in S^c) for a defective cut S chosen with prob
~ err_S^2, (b) a generic-angle phase on a coset {x : a.x = b} (Z_d or F_q functional); re-descent alternates
p = 1 and p = 2 (p = 2 penalises concentrated defects); Metropolis acceptance on max_err.
"""
import itertools
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from strategies.r1s3 import _GF, _prime_power  # noqa: E402
from strategies.r1s2 import _lm_polish  # noqa: E402

try:
    from threadpoolctl import threadpool_limits
except ImportError:  # pragma: no cover
    threadpool_limits = None

NAME = "r2s3"
PARENT = "r1s2"
IDEA = ("v2: seeds = best abelian group-code states (all groups of order d + F_q-linear); eps-perturb, L-BFGS on "
        "sum F_c^p (p=1,2) + LM; basin hopping with defect-targeted entangling kicks / generic coset phases.")

EPS_SCHEDULE = [0.1, 0.2, 0.35, 0.05, 0.5, 0.7, 1.0]
NTIER = 2
T_ACCEPT = 0.03  # Metropolis temperature on max_err
_EX = ThreadPoolExecutor(4)


# ------------------------------------------------------------------ groups / codes
def _factor(d):
    out, p = {}, 2
    while d > 1:
        while d % p == 0:
            out[p] = out.get(p, 0) + 1
            d //= p
        p += 1
    return out


def _partitions(e, mx=None):
    mx = e if mx is None else mx
    if e == 0:
        yield ()
        return
    for k in range(min(e, mx), 0, -1):
        for rest in _partitions(e - k, k):
            yield (k,) + rest


def _abelian_groups(d):
    """All abelian groups of order d as tuples of cyclic orders."""
    per_p = [[tuple(p ** k for k in part) for part in _partitions(e)] for p, e in _factor(d).items()]
    return [sum(choice, ()) for choice in itertools.product(*per_p)] or [(1,)]


def _group_add_table(orders):
    d = int(np.prod(orders))
    digs = np.array(np.unravel_index(np.arange(d), orders)).T  # (d, r)
    s = (digs[:, None, :] + digs[None, :, :]) % np.array(orders)
    return np.ravel_multi_index(tuple(np.moveaxis(s, -1, 0)), orders)


def _fq_add_table(F):
    return np.array(F.add_t)


def _subgroup_code(add, d, n, lo, hi, rng):
    C = np.zeros((1, n), dtype=np.int64)
    for _ in range(4 * n + 8):
        if len(C) >= lo:
            break
        g = rng.integers(d, size=n)
        mult = [np.zeros(n, dtype=np.int64)]
        cur = g.copy()
        while cur.any():
            mult.append(cur)
            cur = add[cur, g]
        M = np.array(mult)
        C = np.unique(add[C[:, None, :], M[None, :, :]].reshape(-1, n), axis=0)
        if len(C) > hi:
            return None
    return C if lo <= len(C) <= hi else None


def _fq_linear_code(F, n, k, rng):
    q = F.q
    mul = np.array(F.mul_t)
    add = np.array(F.add_t)
    G = np.concatenate([np.eye(k, dtype=np.int64), rng.integers(q, size=(k, n - k))], axis=1)
    G = G[:, rng.permutation(n)]
    msgs = np.array(np.unravel_index(np.arange(q ** k), (q,) * k)).T
    C = np.zeros((q ** k, n), dtype=np.int64)
    for i in range(k):
        C = add[C, mul[msgs[:, i:i + 1], G[i][None, :]]]
    return C


def _code_score(problem, C):
    """Exact 2*sum_cuts err^2 and max err of the codeword state of the group code C (rows = codewords)."""
    n = problem.n
    supp = (C != 0).astype(np.int64) @ (1 << np.arange(n))
    total = len(C)
    errs = []
    for S, Sc in problem.cuts:
        mS = sum(1 << j for j in S)
        mSc = sum(1 << j for j in Sc)
        kS = np.count_nonzero((supp & ~mS) == 0)
        kSc = np.count_nonzero((supp & ~mSc) == 0)
        errs.append(max(problem.D * kS * kSc / total - 1.0, 0.0))
    e2 = np.array(errs)
    return 2 * e2.sum(), float(np.sqrt(e2.max()))


def _seed_pool(problem, rng, t_lim, max_codes=4000):
    n, d = problem.n, problem.d
    lo, hi = d ** (n // 2), d ** ((n + 1) // 2)
    sources = [("G" + "x".join(map(str, o)), _group_add_table(o)) for o in _abelian_groups(d)]
    pp = _prime_power(d)
    F = _GF(d) if pp and pp[1] > 1 else None
    if F is not None:
        sources.append(("Fq", F))
    pool, tried, by_src = {}, 0, {}
    while tried < max_codes and (time.time() < t_lim or tried < 20):
        name, obj = sources[tried % len(sources)]
        tried += 1
        if hi > 2 ** 16:
            break
        if name == "Fq":
            k = [n // 2, (n + 1) // 2][tried % 2]
            C = _fq_linear_code(obj, n, k, rng)
        else:
            C = _subgroup_code(obj, d, n, lo, hi, rng)
        if C is None:
            continue
        sc, mx = _code_score(problem, C)
        key = round(sc, 6)
        pool.setdefault(key, []).append((C, mx, name))
        by_src[name] = min(by_src.get(name, np.inf), key)
    tiers = sorted(pool)
    return [(t, pool[t]) for t in tiers], tried, by_src


# ------------------------------------------------------------------ loss / gradient
class _Loss:
    def __init__(self, problem):
        self.p = problem
        self.D = problem.D
        self.shape = problem.shape
        self.N = int(np.prod(self.shape))
        self.perms = [S + Sc for S, Sc in problem.cuts]
        self.invs = [list(np.argsort(p)) for p in self.perms]
        self.eye = np.eye(self.D)
        self.pexp = 1
        self.last = {}

    def _one(self, args):
        psi, i, nrm2 = args
        D = self.D
        M = psi.transpose(self.perms[i]).reshape(D, -1)
        Gm = M @ M.conj().T
        A = D * Gm - self.eye
        An = (D / nrm2) * Gm - self.eye
        e2 = np.vdot(An, An).real / D
        Fc = np.vdot(A, A).real
        w = self.pexp * Fc ** (self.pexp - 1)
        g = (w * 4 * D * (A @ M)).reshape(self.shape).transpose(self.invs[i])
        return Fc ** self.pexp, g, e2

    def fg_c(self, psi):
        nrm2 = np.vdot(psi, psi).real
        m = len(self.perms)
        if threadpool_limits is not None:
            with threadpool_limits(1):
                out = list(_EX.map(self._one, [(psi, i, nrm2) for i in range(m)]))
        else:
            out = [self._one((psi, i, nrm2)) for i in range(m)]
        f = sum(o[0] for o in out)
        g = out[0][1].copy()
        for o in out[1:]:
            g += o[1]
        e2 = np.array([o[2] for o in out])
        self.last = {"f": f, "max_err": float(np.sqrt(e2.max())), "mean_err": float(np.sqrt(e2).mean()),
                     "A4est": float(2 * e2.sum()), "grad_norm": float(np.linalg.norm(g))}
        return f, g

    def fg(self, x):
        N = self.N
        f, g = self.fg_c((x[:N] + 1j * x[N:]).reshape(self.shape))
        g = g.ravel()
        return f, np.concatenate([g.real, g.imag])

    def to_c(self, x):
        return (x[:self.N] + 1j * x[self.N:]).reshape(self.shape)

    def to_r(self, z):
        z = z.ravel()
        return np.concatenate([z.real, z.imag])


def _descend(L, psi, t_stop, log, tag):
    """L-BFGS to a stationary point. Returns psi (normalised), converged flag, its, reason."""
    st = {"it": 0, "hist": [], "tlog": time.time(), "why": "maxiter"}

    def cb(xk):
        st["it"] += 1
        last = L.last
        st["hist"].append(last["f"])
        now = time.time()
        if now - st["tlog"] > 2.0:
            st["tlog"] = now
            log({"max_err": last["max_err"], "mean_err": last["mean_err"], "A4est": last["A4est"],
                 "grad_norm": last["grad_norm"], "f": last["f"], "it": st["it"], "phase": "lbfgs", **tag})
        h = st["hist"]
        if last["max_err"] < 1e-8:
            st["why"] = "near_solution"
            raise StopIteration
        if now > t_stop:
            st["why"] = "time_limit"
            raise StopIteration
        if last["grad_norm"] < 1e-7 * max(1.0, last["f"]):
            st["why"] = "grad_tol"
            raise StopIteration
        if len(h) > 60 and h[-60] - h[-1] < 1e-6 * h[-1]:
            st["why"] = "stalled"
            raise StopIteration

    x0 = L.to_r(psi / np.linalg.norm(psi))
    res = minimize(L.fg, x0, jac=True, method="L-BFGS-B", callback=cb,
                   options={"maxiter": 20000, "maxcor": 30, "ftol": 0.0, "gtol": 0.0, "maxfun": 10 ** 6})
    if st["why"] == "maxiter" and res.status == 0:
        st["why"] = "lbfgs_conv"
    psi = L.to_c(res.x)
    L.fg_c(psi)
    conv = st["why"] in ("grad_tol", "stalled", "lbfgs_conv", "near_solution")
    return psi / np.linalg.norm(psi), conv, st["it"], st["why"]


def _apply_two(psi, U, a, b, d):
    n = psi.ndim
    rest = [j for j in range(n) if j not in (a, b)]
    T = psi.transpose([a, b] + rest).reshape(d * d, -1)
    T = (U @ T).reshape((d, d) + psi.shape[2:])
    return T.transpose(np.argsort([a, b] + rest))


# ------------------------------------------------------------------ search
def search(problem, rng, budget_s, log):
    t0 = time.time()
    t_end = t0 + budget_s
    n, d = problem.n, problem.d
    L = _Loss(problem)
    tiers, tried, by_src = _seed_pool(problem, rng, t0 + min(0.05 * budget_s, 5.0))
    log({"phase": "seed_pool", "codes": tried, "tiers": [t for t, _ in tiers[:6]],
         "tier_sizes": [len(c) for _, c in tiers[:6]], "best_by_source": by_src,
         "best_seed_max_err": tiers[0][1][0][1] if tiers else None})
    X = np.array(np.unravel_index(np.arange(d ** n), problem.shape)).T
    pp = _prime_power(d)
    Fq = _GF(d) if pp else None

    def coset_move(psi):
        w = int(rng.integers(2, n + 1))
        sites = rng.choice(n, size=w, replace=False)
        val = np.zeros(len(X), dtype=np.int64)
        if Fq is not None and rng.random() < 0.5:
            mul, add = np.array(Fq.mul_t), np.array(Fq.add_t)
            for j in sites:
                val = add[val, mul[int(rng.integers(1, d)), X[:, j]]]
        else:
            for j in sites:
                val = (val + int(rng.integers(1, d)) * X[:, j]) % d
        mask = (val == int(rng.integers(d))).reshape(problem.shape)
        phi = rng.uniform(0.15, 2 * np.pi - 0.15)
        return np.where(mask, psi * np.exp(1j * phi), psi), {"move": "coset", "w": w, "phi": float(phi)}

    def ent_kick(psi):
        e = problem.cut_errors(psi)
        pr = e ** 2 + 1e-12
        ci = int(rng.choice(len(e), p=pr / pr.sum()))
        S, Sc = problem.cuts[ci]
        a, b = int(rng.choice(S)), int(rng.choice(Sc))
        A = rng.normal(size=(d * d, d * d)) + 1j * rng.normal(size=(d * d, d * d))
        H = (A + A.conj().T) / (2 * np.sqrt(2.0) * d)
        w, V = np.linalg.eigh(H)
        t = rng.uniform(0.2, 1.0)
        U = (V * np.exp(1j * t * w)) @ V.conj().T
        return _apply_two(psi, U, a, b, d), {"move": "ent", "cut": ci, "cut_err": float(e[ci]), "a": a, "b": b,
                                              "t": float(t)}

    best, best_err = None, float("inf")
    restart = 0
    n_restarts_target = 3 if L.D ** 2 * len(problem.cuts) > 1e6 else 8

    def consider(psi, tag, hop):
        nonlocal best, best_err
        m = problem.metrics(psi)
        if 1e-13 < m["max_err"] < 1e-4:
            psi = _lm_polish(problem, psi, t_end, log, iters=15)
            psi = psi / np.linalg.norm(psi)
            m = problem.metrics(psi)
            log({**m, "phase": "lm_end", "hop": hop, **tag})
        if m["max_err"] < best_err:
            best, best_err = psi, m["max_err"]
        return psi, m["max_err"]

    while time.time() < t_end:
        nt = max(1, min(NTIER, len(tiers)))
        tier_idx = restart % nt
        eps = EPS_SCHEDULE[(restart // nt) % len(EPS_SCHEDULE)]
        if tiers:
            sc, codes = tiers[tier_idx]
            C, seed_mx, src = codes[int(rng.integers(len(codes)))]
            seed = np.zeros(d ** n, dtype=complex)
            seed[np.ravel_multi_index(C.T, problem.shape)] = 1.0
            seed = seed.reshape(problem.shape) / np.sqrt(len(C))
        else:
            sc, seed_mx, src, seed = float("nan"), float("nan"), "random", problem.random_state(rng)
        psi = seed + eps * problem.random_state(rng)
        psi /= np.linalg.norm(psi)
        tag = {"restart": restart, "tier": tier_idx, "eps": eps}
        log({"phase": "restart", "seed_score": sc, "seed_max_err": seed_mx, "seed_src": src, **tag})
        t_restart = min(t_end, time.time() + max(budget_s / n_restarts_target, 2.0))
        L.pexp = 1
        psi, conv, its, why = _descend(L, psi, t_restart, log, {**tag, "hop": 0, "p": 1})
        log({**L.last, "phase": "descent_end", "converged": conv, "why": why, "it": its, "hop": 0, "p": 1, **tag})
        cur_psi, cur_err = consider(psi, tag, 0)
        rest_err, hop, n_acc = cur_err, 0, 0
        while rest_err >= 1e-12 and time.time() < t_restart:
            hop += 1
            if rng.random() < 0.6:
                trial, info = ent_kick(cur_psi)
            else:
                trial, info = coset_move(cur_psi)
            trial = trial + 0.01 * problem.random_state(rng)
            p = 2 if hop % 2 == 1 else 1
            L.pexp = p
            p2, conv2, its2, why2 = _descend(L, trial, t_restart, log, {**tag, "hop": hop, "p": p})
            last = dict(L.last)
            p2, err2 = consider(p2, tag, hop)
            acc = err2 < cur_err or rng.random() < np.exp(-(err2 - cur_err) / T_ACCEPT)
            log({**last, "max_err": err2, "phase": "hop_end", "converged": conv2, "why": why2, "it": its2,
                 "hop": hop, "p": p, "accepted": bool(acc), "prev_max_err": cur_err, **info, **tag})
            if acc:
                cur_psi, cur_err = p2, err2
                n_acc += 1
            rest_err = min(rest_err, err2)
        log({"phase": "restart_end", "restart_best_max_err": rest_err, "hops": hop, "accepted": n_acc, **tag})
        restart += 1
        if best_err < 1e-12:
            break
    log({"phase": "done", "max_err": best_err, "restarts": restart})
    return best if best is not None else problem.random_state(rng)
