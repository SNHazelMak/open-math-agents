"""Code-supported ansatz: psi = sum_{c in C} a_c |c> on a random linear [n, m]_q code C (q = d) of strength
k = n//2 (dual distance >= k+1), m >= k+1 (strictly larger than an MDS code).  Every k-party diagonal is then
uniform when |a_c| is constant, and rho_S only has off-diagonals between x and x + s, s in the subcode of C
supported on S.  The loss sum_cuts ||D rho_S - I||^2 is evaluated sparsely over same-fibre codeword pairs, so
evaluations are cheap and many restarts fit.  With uniform magnitudes each fibre block (codewords sharing the
complement value) must be a complex Hadamard matrix.  Stages per restart (v2): Metropolis annealing over discrete
Z_{2d} phases (exact O(ncut) incremental updates, loss sum_cuts F_c^p), then phase-only L-BFGS from the annealed
configuration, then free complex amplitudes (magnitudes released), then sparse Levenberg-Marquardt polish.
"""
import importlib.util
import itertools
import pathlib
import time

import numpy as np
import scipy.sparse as sp
from scipy.optimize import minimize
from scipy.sparse.linalg import lsmr

NAME = "r2s2"
PARENT = "r1s3"
IDEA = "v2: annealed discrete Z_2d phases, then continuous phases/magnitudes, on a random strength-n/2 linear F_q code [n,n/2+1]: diagonals uniform by construction, fibre blocks must be complex Hadamard; sparse loss sum_c F_c^p, L-BFGS + LM."

try:
    from strategies.r1s3 import _GF, _prime_power
except Exception:  # loaded by path without package context
    _spec = importlib.util.spec_from_file_location("r1s3", pathlib.Path(__file__).with_name("r1s3.py"))
    _m = importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(_m)
    _GF, _prime_power = _m._GF, _m._prime_power

MAX_PAIRS = 2.5e6
POWERS = (2.0, 1.0)  # loss sum_cuts F_c^p; p=2 penalises concentrated (stabilizer-like) defects


# ---------------------------------------------------------------- codes
class _Ring:
    """F_q tables when q is a prime power, else Z_q (generic fallback)."""

    def __init__(self, q):
        if _prime_power(q):
            F = _GF(q)
            self.add = np.array(F.add_t)
            self.mul = np.array(F.mul_t)
        else:
            a = np.arange(q)
            self.add = (a[:, None] + a[None, :]) % q
            self.mul = (a[:, None] * a[None, :]) % q
        self.q = q


def _span(R, G):
    words = np.zeros((1, G.shape[1]), dtype=np.int64)
    for g in G:
        multiples = R.mul[:, g]  # (q, n)
        words = R.add[words[:, None, :], multiples[None, :, :]].reshape(-1, G.shape[1])
    return words


def _strength_ok(W, q, t):
    n = W.shape[1]
    N = W.shape[0]
    if N < q ** t:
        return False
    pw = q ** np.arange(t)
    for S in itertools.combinations(range(n), t):
        cnt = np.bincount(W[:, S] @ pw, minlength=q ** t)
        if cnt.min() != cnt.max():
            return False
    return True


def random_code(n, q, m, t, rng, tries=3000):
    R = _Ring(q)
    for _ in range(tries):
        G = rng.integers(q, size=(m, n))
        W = np.unique(_span(R, G), axis=0)
        if W.shape[0] != q ** m:
            continue
        if _strength_ok(W, q, t):
            return W
    return None


# ---------------------------------------------------------------- sparse structure
class Sparse:
    def __init__(self, problem, W):
        d, D = problem.d, problem.D
        self.N = W.shape[0]
        self.D = D
        ii, jj, ee, cc, tt = [], [], [], [], []
        off = 0
        for ci, (S, Sc) in enumerate(problem.cuts):
            x = W[:, S] @ (d ** np.arange(len(S)))
            y = W[:, Sc] @ (d ** np.arange(len(Sc)))
            order = np.argsort(y, kind="stable")
            ys = y[order]
            brk = np.flatnonzero(np.diff(ys)) + 1
            starts = np.concatenate([[0], brk])
            sizes = np.diff(np.concatenate([starts, [len(ys)]]))
            gid = np.repeat(np.arange(len(starts)), sizes)
            s_el = sizes[gid]
            tot = s_el.sum()
            P_i = np.repeat(np.arange(len(ys)), s_el)
            base = np.repeat(np.cumsum(s_el) - s_el, s_el)
            P_j = np.repeat(starts[gid], s_el) + (np.arange(tot) - base)
            I, J = order[P_i], order[P_j]
            key = x[I] * D + x[J]
            uk, e = np.unique(key, return_inverse=True)
            missing = D - np.count_nonzero((uk // D) == (uk % D))  # diagonal entries with no codeword
            ii.append(I), jj.append(J), ee.append(e + off)
            cc.append(np.full(len(uk), ci)), tt.append(((uk // D) == (uk % D)).astype(float))
            off += len(uk)
            if missing:
                raise ValueError("code does not have strength k")
        self.I, self.J, self.E = np.concatenate(ii), np.concatenate(jj), np.concatenate(ee)
        self.cut_of = np.concatenate(cc)
        self.T = np.concatenate(tt)
        self.ne = off
        self.ncut = len(problem.cuts)
        self.npairs = len(self.I)
        self.cut_of_pair = self.cut_of[self.E]
        # pairs are stored fibre by fibre (all ordered pairs); if all fibres have equal size f use dense blocks
        f = self.npairs // (self.ncut * self.N)
        self.uniform = f > 0 and self.npairs == self.ncut * self.N * f and self.N % f == 0
        if self.uniform:
            nf = self.N // f
            self.Fb = self.I.reshape(self.ncut, nf, f, f)[..., 0]
            self.uniform = bool(np.all(self.J.reshape(self.ncut, nf, f, f) == self.Fb[:, :, None, :]))
            self.Fb_flat = self.Fb.ravel()
            self.shape4 = (self.ncut, nf, f, f)
        if self.uniform and f > 1:
            # per codeword i and cut c: fibre partners j, entry index of (i,j) and of (j,i)
            E4 = self.E.reshape(self.shape4)
            self.PJ = np.empty((self.N, self.ncut, f - 1), dtype=np.int64)
            self.PE = np.empty_like(self.PJ)
            self.PEc = np.empty_like(self.PJ)
            for c in range(self.ncut):
                flat = self.Fb[c].ravel()
                inv = np.empty(self.N, dtype=np.int64)
                inv[flat] = np.arange(self.N)
                g, s0 = inv // f, inv % f
                for r in range(1, f):
                    s1 = (s0 + r) % f
                    self.PJ[:, c, r - 1] = self.Fb[c][g, s1]
                    self.PE[:, c, r - 1] = E4[c][g, s0, s1]
                    self.PEc[:, c, r - 1] = E4[c][g, s1, s0]
            self.f = f
        else:
            self.f = 0

    def _prod(self, a):
        if self.uniform:
            aF = a[self.Fb]
            return (aF[..., :, None] * np.conj(aF[..., None, :])).ravel(), aF
        return a[self.I] * np.conj(a[self.J]), None

    def residual(self, a):
        prod, _ = self._prod(a)
        R = np.bincount(self.E, prod.real, self.ne) + 1j * np.bincount(self.E, prod.imag, self.ne)
        return self.D * R - self.T

    def fg(self, a, p=1.0):
        prod, aF = self._prod(a)
        A = self.D * (np.bincount(self.E, prod.real, self.ne) + 1j * np.bincount(self.E, prod.imag, self.ne)) - self.T
        Fc = np.bincount(self.cut_of, A.real ** 2 + A.imag ** 2, self.ncut)
        if p == 1.0:
            f, Aw = Fc.sum(), A
        else:
            f = np.sum(Fc ** p)
            Aw = A * (p * Fc ** (p - 1))[self.cut_of]
        if self.uniform:
            AM = np.einsum("cnij,cnj->cni", Aw[self.E].reshape(self.shape4), aF).ravel()
            g = np.bincount(self.Fb_flat, AM.real, self.N) + 1j * np.bincount(self.Fb_flat, AM.imag, self.N)
        else:
            h = Aw[self.E] * a[self.J]
            g = np.bincount(self.I, h.real, self.N) + 1j * np.bincount(self.I, h.imag, self.N)
        return f, 4 * self.D * g  # complex gradient: real part = d/dRe, imag part = d/dIm

    def cut_errs(self, a):
        a = a / np.linalg.norm(a)
        A = self.residual(a)
        return np.sqrt(np.bincount(self.cut_of, np.abs(A) ** 2, self.ncut) / self.D)

    def jac(self, a):
        """Sparse real Jacobian of [Re A; Im A] w.r.t. [Re a; Im a]."""
        D, N, ne = self.D, self.N, self.ne
        cj = D * np.conj(a[self.J])  # d(a_i conj a_j)/dRe a_i
        ai = D * a[self.I]           # d/dRe a_j
        rows = np.concatenate([self.E] * 4)
        cols = np.concatenate([self.I, self.I + N, self.J, self.J + N])
        vals = np.concatenate([cj, 1j * cj, ai, -1j * ai])
        Jc = sp.coo_matrix((vals.real, (rows, cols)), shape=(ne, 2 * N))
        Js = sp.coo_matrix((vals.imag, (rows, cols)), shape=(ne, 2 * N))
        return sp.vstack([Jc, Js]).tocsr()


# ---------------------------------------------------------------- discrete annealing
def _anneal(sps, L, p, t_stop, max_moves, rng, log, restart, m):
    """Metropolis over phases a_i = r0 w^{k_i}, w = exp(2 pi i / L), loss sum_c F_c^p with exact O(ncut f) updates."""
    N, D = sps.N, sps.D
    r0 = 1.0 / np.sqrt(N)
    w = np.exp(2j * np.pi / L)
    U = w ** np.arange(1, L) - 1.0
    U2 = np.abs(U) ** 2
    s = (sps.f - 1) * D ** 2 * r0 ** 4
    k = rng.integers(L, size=N)

    def full(k):
        a = r0 * w ** k
        A = sps.residual(a)
        F = np.bincount(sps.cut_of, A.real ** 2 + A.imag ** 2, sps.ncut)
        return a, A, F

    def loss(F):
        return float(np.sum(F ** p))

    a, A, F = full(k)
    # temperature scale from random single moves at the start
    probe = []
    for i in rng.integers(N, size=64):
        t = D * a[i] * np.conj(a[sps.PJ[i]])
        z = (np.conj(A[sps.PE[i]]) * t).sum(1)
        dF = 4 * (U[:, None] * z[None, :]).real + 2 * U2[:, None] * s
        probe.append(np.abs(dF.sum(1) if p == 1 else (2 * F * dF + dF ** 2).sum(1)).mean())
    T0 = 0.3 * float(np.median(probe)) + 1e-300
    best_k, best_L = k.copy(), loss(F)
    moves, acc = 0, 0
    t_start = time.time()
    tlog = t_start
    total = max(1.0, t_stop - t_start)
    T = T0
    chunk = 512
    while moves < max_moves:
        now = time.time()
        frac = min(1.0, max((now - t_start) / total, moves / max_moves))
        if frac >= 1.0:
            break
        T = T0 * (1e-4 ** frac) if frac < 0.9 else 0.0  # final 10%: greedy quench
        idx = rng.integers(N, size=chunk)
        opt = rng.integers(L - 1, size=chunk)
        lu = np.log(rng.random(chunk))
        for q in range(chunk):
            i, o = idx[q], opt[q]
            Ji, Ei = sps.PJ[i], sps.PE[i]
            t = D * a[i] * np.conj(a[Ji])
            z = (np.conj(A[Ei]) * t).sum(1)
            dF = 4 * (U[o] * z).real + 2 * U2[o] * s
            dL = dF.sum() if p == 1 else float(np.sum(2 * F * dF + dF ** 2))
            if dL < 0 or (T > 0 and lu[q] < -dL / T):
                A[Ei] += U[o] * t
                A[sps.PEc[i]] = np.conj(A[Ei])
                F += dF
                a[i] *= U[o] + 1.0
                k[i] = (k[i] + o + 1) % L
                acc += 1
        moves += chunk
        a, A, F = full(k)  # drift control
        cur = loss(F)
        if cur < best_L:
            best_L, best_k = cur, k.copy()
        if time.time() - tlog > 1.0:
            tlog = time.time()
            e = np.sqrt(F / D)
            log({"max_err": float(e.max()), "A4_proxy": float(2 * np.sum(e ** 2)), "loss": cur,
                 "grad_norm": None, "restart": restart, "stage": "anneal", "T_rel": T / T0, "moves": moves,
                 "acc": acc / moves, "code_dim": m, "p": p, "L": L})
    return best_k, moves, acc


# ---------------------------------------------------------------- search
def _lm(sps, a, t_end, log, restart, iters=60):
    lam = 1e-4
    A = sps.residual(a)
    f = np.vdot(A, A).real
    for it in range(iters):
        if time.time() > t_end or f < 1e-26:
            break
        Jm = sps.jac(a)
        r = np.concatenate([A.real, A.imag])
        delta = lsmr(Jm, -r, damp=np.sqrt(lam), atol=1e-14, btol=1e-14, maxiter=2000)[0]
        cand = a + delta[:sps.N] + 1j * delta[sps.N:]
        Ac = sps.residual(cand)
        fc = np.vdot(Ac, Ac).real
        if fc < f:
            a, A, f, lam = cand, Ac, fc, max(lam / 10, 1e-14)
        else:
            lam *= 10
            if lam > 1e8:
                break
        log({"max_err": float(sps.cut_errs(a).max()), "loss": f, "stage": "lm", "it": it, "lam": lam,
             "restart": restart})
    return a


def search(problem, rng, budget_s, log):
    t0 = time.time()
    t_end = t0 + budget_s
    n, d, k = problem.n, problem.d, problem.k
    ncut = len(problem.cuts)

    # admissible code dimensions m >= k+1 whose fibre-pair count fits the budget
    dims = []
    for m in range(k + 1, n + 1):
        fibre = max(1, d ** m // d ** (n - k))
        if ncut * d ** m * fibre <= MAX_PAIRS:
            dims.append(m)
    if not dims:
        dims = [k + 1]
    best, best_err = None, float("inf")
    restart = 0
    code_cache = {}
    while time.time() < t_end:
        m = dims[0]
        W = None
        while W is None and m <= n:
            W = random_code(n, d, m, k, rng, tries=300 if m in code_cache else 3000)
            if W is None:
                if m in code_cache:
                    W = code_cache[m]
                else:
                    m += 1
        if W is None:
            break
        code_cache[m] = W
        restart += 1
        sps = Sparse(problem, W)
        pw = POWERS[(restart - 1) % len(POWERS)]
        N = sps.N
        tlog = [time.time()]
        stage_end = min(t_end, time.time() + max(budget_s / 6, 4.0))

        def logger(f, a, g, stage, it):
            now = time.time()
            if now - tlog[0] > 1.0:
                tlog[0] = now
                e = sps.cut_errs(a)
                log({"max_err": float(e.max()), "A4_proxy": float(2 * np.sum(e ** 2)), "loss": float(f),
                     "grad_norm": float(np.linalg.norm(g)), "restart": restart, "stage": stage, "it": it,
                     "code_dim": m, "p": pw})
            if now > stage_end:
                raise StopIteration

        # stage 0: discrete Z_{2d} phase annealing
        r0 = 1.0 / np.sqrt(N)
        L = 2 * d
        if sps.f > 1:
            t_ann = min(t_end, time.time() + max(budget_s / 10, 2.0))
            kd, mv, ac = _anneal(sps, L, pw, t_ann, 300 * N, rng, log, restart, m)
            th0 = 2 * np.pi * kd / L
            ea = sps.cut_errs(r0 * np.exp(1j * th0))
            log({"max_err": float(ea.max()), "A4_proxy": float(2 * np.sum(ea ** 2)), "grad_norm": None,
                 "restart": restart, "stage": "anneal_end", "moves": mv, "acc": ac / max(mv, 1), "code_dim": m,
                 "p": pw, "L": L})
        else:
            th0 = rng.uniform(0, 2 * np.pi, N)
        stage_end = min(t_end, time.time() + max(budget_s / 8, 3.0))

        # stage 1: phases only, uniform magnitudes 1/sqrt(N)
        cnt = [0]
        last = {}

        def fph(th):
            a = r0 * np.exp(1j * th)
            f, g = sps.fg(a, pw)
            gth = -np.imag(np.conj(g) * a)
            last.update(f=f, a=a, g=gth)
            return f, gth

        def cb1(xk):
            cnt[0] += 1
            logger(last["f"], last["a"], last["g"], "phase", cnt[0])

        try:
            res = minimize(fph, th0, jac=True, method="L-BFGS-B", callback=cb1,
                           options={"maxiter": 3000, "maxcor": 30, "gtol": 1e-10, "ftol": 1e-15})
            th = res.x
            conv1 = bool(res.success)
        except StopIteration:
            th = np.angle(last["a"])
            conv1 = False
        a = r0 * np.exp(1j * th)
        e1 = sps.cut_errs(a)
        f1, g1 = sps.fg(a, pw)
        a_phase = a.copy()
        log({"max_err": float(e1.max()), "A4_proxy": float(2 * np.sum(e1 ** 2)), "loss": float(f1),
             "grad_norm": float(np.linalg.norm(-np.imag(np.conj(g1) * a))), "restart": restart,
             "stage": "phase_end", "converged": conv1, "code_dim": m, "p": pw})

        # stage 2: free complex amplitudes (magnitudes released)
        stage_end = min(t_end, time.time() + max(budget_s / 12, 3.0))
        cnt[0] = 0

        def fc(x):
            a = x[:N] + 1j * x[N:]
            f, g = sps.fg(a, pw)
            last.update(f=f, a=a, g=g)
            return f, np.concatenate([g.real, g.imag])

        def cb2(xk):
            cnt[0] += 1
            logger(last["f"], last["a"], last["g"], "free", cnt[0])

        x0 = np.concatenate([a.real, a.imag])
        try:
            res = minimize(fc, x0, jac=True, method="L-BFGS-B", callback=cb2,
                           options={"maxiter": 5000, "maxcor": 30, "gtol": 1e-12, "ftol": 1e-16})
            a = res.x[:N] + 1j * res.x[N:]
            conv2 = bool(res.success)
        except StopIteration:
            a = last["a"]
            conv2 = False
        e2 = sps.cut_errs(a)
        f2, g2 = sps.fg(a, pw)
        log({"max_err": float(e2.max()), "A4_proxy": float(2 * np.sum(e2 ** 2)), "loss": float(f2),
             "grad_norm": float(np.linalg.norm(g2)), "restart": restart, "stage": "free_end",
             "converged": conv2, "code_dim": m, "p": pw, "support": int(np.sum(np.abs(a) ** 2 > 1e-6 / N))})
        err = float(e2.max())
        if float(e1.max()) < err:
            a, err = a_phase, float(e1.max())
        if 1e-13 < err < 0.05:
            a = _lm(sps, a, t_end, log, restart)
            err = float(sps.cut_errs(a).max())
        if err < best_err:
            psi = np.zeros(problem.shape, dtype=complex)
            psi[tuple(W.T)] = a
            best, best_err = psi / np.linalg.norm(psi), err
        if best_err < 1e-12:
            break
    return best if best is not None else problem.random_state(rng)
