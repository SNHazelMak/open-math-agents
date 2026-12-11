"""Seeded deformation + basin hopping from stabilizer (linear-code) states.

Seeds: codeword states |C> = sum_{c in C}|c>/sqrt|C| of random linear [n,k]_q codes (q = d prime power,
k in {floor(n/2), ceil(n/2)}), ranked by their exact score 2*sum_cuts err^2 computed combinatorially
(rank rho_S = |C| / (|K_S| |K_Sc|), K_S = codewords supported inside S). Restarts alternate between the
best score tier and the next-best (non-optimal) tier, so restarts also test descent from non-AME seeds.
Each restart: seed + eps * random (eps cycles through a schedule -> measures the basin radius), L-BFGS on
the quartic loss f = sum_cuts ||D M M^+ - I||_F^2 with exact gradient (threaded, single-BLAS per cut),
matrix-free LM polish (r1s2) when max_err < 1e-8, then basin hopping: discrete non-local moves (phase
pi or +-pi/2 on a coset {x : a.x = b} of a random GF(q) hyperplane, weight(a) >= 2) + small noise,
re-descent, Metropolis acceptance on f. For d not a prime power, seeds are random states.
"""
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
IDEA = ("Seeds = best-scoring random linear-code (stabilizer) states; eps-perturb (basin-radius schedule), "
        "L-BFGS on quartic loss + LM, basin hopping with coset phase/sign flips.")

EPS_SCHEDULE = [0.05, 0.1, 0.2, 0.35, 0.5, 0.7, 1.0]
PROBE = os.environ.get("R2S3_PROBE") == "1"  # diagnostics: keep restarting after a hit (basin-radius scan)
EPS0 = int(os.environ.get("R2S3_EPS0", "0"))  # diagnostics: first index into EPS_SCHEDULE
NTIER = int(os.environ.get("R2S3_NTIER", "2"))  # number of seed score tiers cycled through
_EX = ThreadPoolExecutor(4)


class _Stop(Exception):
    pass


# ------------------------------------------------------------------ codes over GF(q)
def _codewords(F, G):
    k, n = G.shape
    q = F.q
    mul = np.array(F.mul_t)
    add = np.array(F.add_t)
    msgs = np.array(np.unravel_index(np.arange(q ** k), (q,) * k)).T  # (q^k, k)
    C = np.zeros((q ** k, n), dtype=np.int64)
    for i in range(k):
        C = add[C, mul[msgs[:, i:i + 1], G[i][None, :]]]
    return C


def _code_score(problem, C):
    """Exact 2*sum_cuts err^2 and max err of the codeword state of C (rows = codewords)."""
    n = problem.n
    supp = (C != 0).astype(np.int64) @ (1 << np.arange(n))
    total = len(C)
    errs = []
    for S, Sc in problem.cuts:
        mS = sum(1 << j for j in S)
        mSc = sum(1 << j for j in Sc)
        kS = np.count_nonzero((supp & ~mS) == 0)
        kSc = np.count_nonzero((supp & ~mSc) == 0)
        rank = total / (kS * kSc)
        errs.append(max(problem.D / rank - 1.0, 0.0))
    e2 = np.array(errs)
    return 2 * e2.sum(), float(np.sqrt(e2.max()))


def _seed_pool(problem, F, rng, t_lim, max_codes=4000):
    n, q = problem.n, F.q
    ks = sorted({n // 2, (n + 1) // 2})
    pool = {}
    tried = 0
    while tried < max_codes and (time.time() < t_lim or tried < 20):
        k = ks[tried % len(ks)]
        tried += 1
        if q ** k > 2 ** 16:
            continue
        G = np.concatenate([np.eye(k, dtype=np.int64), rng.integers(q, size=(k, n - k))], axis=1)
        G = G[:, rng.permutation(n)]
        C = _codewords(F, G)
        sc, mx = _code_score(problem, C)
        key = round(sc, 6)
        pool.setdefault(key, []).append((C, mx))
    tiers = sorted(pool)
    return [(t, pool[t]) for t in tiers], tried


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
        self.nfev = 0
        self.last = {}

    def _one(self, args):
        psi, i, nrm2 = args
        D = self.D
        M = psi.transpose(self.perms[i]).reshape(D, -1)
        Gm = M @ M.conj().T
        A = D * Gm - self.eye
        An = (D / nrm2) * Gm - self.eye
        e2 = np.vdot(An, An).real / D
        g = (4 * D * (A @ M)).reshape(self.shape).transpose(self.invs[i])
        return np.vdot(A, A).real, g, e2

    def fg_c(self, psi):
        nrm2 = np.vdot(psi, psi).real
        m = len(self.perms)
        if threadpool_limits is not None:
            with threadpool_limits(1):
                out = list(_EX.map(self._one, [(psi, i, nrm2) for i in range(m)]))
        else:
            out = [self._one((psi, i, nrm2)) for i in range(m)]
        self.nfev += 1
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


def _descend(L, psi, t_stop, t_end, log, tag):
    """L-BFGS to a stationary point. Returns psi, f, converged flag, its."""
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
        if now > t_end or now > t_stop:
            st["why"] = "time_limit"
            raise StopIteration
        if last["grad_norm"] < 1e-7 * max(1.0, last["f"]):
            st["why"] = "grad_tol"
            raise StopIteration
        if len(h) > 60 and h[-60] - h[-1] < 1e-6 * h[-1]:
            st["why"] = "stalled"
            raise StopIteration

    res = minimize(L.fg, L.to_r(psi), jac=True, method="L-BFGS-B", callback=cb,
                   options={"maxiter": 20000, "maxcor": 30, "ftol": 0.0, "gtol": 0.0, "maxfun": 10 ** 6})
    if st["why"] == "maxiter" and res.status == 0:
        st["why"] = "lbfgs_conv"
    psi = L.to_c(res.x)
    f, _ = L.fg_c(psi)
    conv = st["why"] in ("grad_tol", "stalled", "lbfgs_conv", "near_solution")
    return psi, f, conv, st["it"], st["why"]


# ------------------------------------------------------------------ search
def search(problem, rng, budget_s, log):
    t0 = time.time()
    t_end = t0 + budget_s
    n, d = problem.n, problem.d
    L = _Loss(problem)
    pp = _prime_power(d)
    tiers = []
    lin = None
    if pp:
        F = _GF(d)
        tiers, tried = _seed_pool(problem, F, rng, t0 + min(0.05 * budget_s, 5.0))
        log({"phase": "seed_pool", "codes": tried, "tiers": [t for t, _ in tiers[:6]],
             "tier_sizes": [len(c) for _, c in tiers[:6]], "best_seed_max_err": tiers[0][1][0][1]})
        # digits of all basis states, for coset moves a.x = b over GF(q)
        X = np.array(np.unravel_index(np.arange(d ** n), problem.shape)).T
        lin = (F, np.array(F.mul_t), np.array(F.add_t), X)

    best, best_err = None, float("inf")
    restart = 0
    n_restarts_target = 3 if L.D ** 2 * len(problem.cuts) > 1e6 else 8

    def coset_move(psi):
        if lin is None:
            return psi * np.exp(1j * rng.normal(scale=0.3, size=psi.shape))
        F_, mul, add, X = lin
        w = int(rng.integers(2, n + 1))
        sites = rng.choice(n, size=w, replace=False)
        val = np.zeros(len(X), dtype=np.int64)
        for j in sites:
            val = add[val, mul[int(rng.integers(1, d)), X[:, j]]]
        mask = (val == int(rng.integers(d))).reshape(problem.shape)
        phi = rng.choice([np.pi, np.pi / 2, -np.pi / 2])
        return np.where(mask, psi * np.exp(1j * phi), psi)

    while time.time() < t_end:
        nt = max(1, min(NTIER, len(tiers)))
        tier_idx = restart % nt
        eps = EPS_SCHEDULE[(EPS0 + restart // nt) % len(EPS_SCHEDULE)]
        if tiers:
            sc, codes = tiers[tier_idx]
            C, seed_mx = codes[int(rng.integers(len(codes)))]
            seed = np.zeros(d ** n, dtype=complex)
            seed[np.ravel_multi_index(C.T, problem.shape)] = 1.0
            seed = seed.reshape(problem.shape) / np.sqrt(len(C))
        else:
            sc, seed_mx, seed = float("nan"), float("nan"), problem.random_state(rng)
        noise = problem.random_state(rng)
        psi = seed + eps * noise
        psi /= np.linalg.norm(psi)
        tag = {"restart": restart, "tier": tier_idx, "eps": eps}
        log({"phase": "restart", "seed_score": sc, "seed_max_err": seed_mx, **tag})
        t_restart = min(t_end, time.time() + max(budget_s / n_restarts_target, 2.0))
        try:
            psi, f, conv, its, why = _descend(L, psi, t_restart, t_end, log, {**tag, "hop": 0})
            last = dict(L.last)
            log({**last, "phase": "descent_end", "converged": conv, "why": why, "it": its, "hop": 0, **tag})
            cur_psi, cur_f = psi, f
            hop = 0
            rest_err = float("inf")
            while True:
                m = problem.metrics(cur_psi)
                if 1e-13 < m["max_err"] < 1e-4:
                    cur_psi = _lm_polish(problem, cur_psi / np.linalg.norm(cur_psi), t_end, log, iters=15)
                    m = problem.metrics(cur_psi)
                    log({**m, "phase": "lm_end", "hop": hop, **tag})
                rest_err = min(rest_err, m["max_err"])
                if m["max_err"] < best_err:
                    best, best_err = cur_psi / np.linalg.norm(cur_psi), m["max_err"]
                if rest_err < 1e-12 or time.time() > t_restart:
                    break
                hop += 1
                trial = coset_move(cur_psi / np.linalg.norm(cur_psi))
                trial = trial + 0.02 * problem.random_state(rng)
                trial /= np.linalg.norm(trial)
                p2, f2, conv2, its2, why2 = _descend(L, trial, t_restart, t_end, log, {**tag, "hop": hop})
                last = dict(L.last)
                T = 0.02 * cur_f
                acc = f2 < cur_f or rng.random() < np.exp(-(f2 - cur_f) / max(T, 1e-300))
                log({**last, "phase": "hop_end", "converged": conv2, "why": why2, "it": its2, "hop": hop,
                     "accepted": bool(acc), "f_prev": cur_f, **tag})
                if acc:
                    cur_psi, cur_f = p2, f2
                    if last["max_err"] < best_err:
                        best, best_err = p2 / np.linalg.norm(p2), last["max_err"]
                    rest_err = min(rest_err, last["max_err"])
            log({"phase": "restart_end", "restart_best_max_err": rest_err, "hops": hop, **tag})
        except _Stop:
            pass
        restart += 1
        if best_err < 1e-12 and not PROBE:
            break
    log({"phase": "done", "max_err": best_err, "restarts": restart})
    return best if best is not None else problem.random_state(rng)
