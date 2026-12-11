"""Smooth optimization of sum_cuts ||D M M^dagger - I||_F^2 (L-BFGS), warm-started by projection sweeps,
polished with matrix-free Levenberg-Marquardt (CG on the Gauss-Newton normal equations)."""
import time

import numpy as np
from scipy.optimize import minimize
from scipy.sparse.linalg import LinearOperator, cg

NAME = "r1s2"
PARENT = "ap_polar"
OBJ = "quartic"
STALL = 0.999
REAL_EVERY = 2
PHASE_EVERY = 1
IDEA = "L-BFGS on sum_cuts ||D MM^+ - I||_F^2 (unnormalized, real params) after a few polar sweeps; matrix-free LM polish to 1e-12."


def _flat_ops(problem):
    perms, invs = [], []
    for S, Sc in problem.cuts:
        p = S + Sc
        perms.append(p)
        invs.append(list(np.argsort(p)))
    return perms, invs


def _make(problem):
    D, shape = problem.D, problem.shape
    N = int(np.prod(shape))
    perms, invs = _flat_ops(problem)
    eye = np.eye(D)

    def to_c(x):
        return (x[:N] + 1j * x[N:]).reshape(shape)

    def to_r(z):
        z = z.ravel()
        return np.concatenate([z.real, z.imag])

    def fg(x):
        psi = to_c(x)
        f = 0.0
        g = np.zeros(shape, dtype=complex)
        for p, ip in zip(perms, invs):
            M = psi.transpose(p).reshape(D, -1)
            A = D * (M @ M.conj().T) - eye
            f += np.vdot(A, A).real
            g += (4 * D * (A @ M)).reshape(shape).transpose(ip)
        return f, to_r(g)

    ncut = len(perms)

    def fg_logdet(x):
        psi = to_c(x)
        nrm2 = float(x @ x)
        f = ncut * D * (np.log(nrm2) - np.log(D))
        g = np.zeros(shape, dtype=complex)
        for p, ip in zip(perms, invs):
            M = psi.transpose(p).reshape(D, -1)
            G = M @ M.conj().T
            sign, ld = np.linalg.slogdet(G)
            if sign.real <= 0 or not np.isfinite(ld):
                return 1e30, np.zeros_like(x)
            f -= ld
            g -= (2 * np.linalg.solve(G, M)).reshape(shape).transpose(ip)
        return float(f), to_r(g) + (2 * ncut * D / nrm2) * x

    def residual_ops(psi):
        Ms = [psi.transpose(p).reshape(D, -1) for p in perms]
        Rs = [D * (M @ M.conj().T) - eye for M in Ms]

        def JTJ(v):  # v complex tensor -> J^T J v
            out = np.zeros(shape, dtype=complex)
            for M, ip, p in zip(Ms, invs, perms):
                V = v.transpose(p).reshape(D, -1)
                W = V @ M.conj().T
                JV = D * (W + W.conj().T)
                out += (2 * D * (JV @ M)).reshape(shape).transpose(ip)
            return out

        def JTr():
            out = np.zeros(shape, dtype=complex)
            for M, R, ip in zip(Ms, Rs, invs):
                out += (2 * D * (R @ M)).reshape(shape).transpose(ip)
            return out

        return JTJ, JTr, Rs

    return N, to_c, to_r, fg, residual_ops, fg_logdet


def _lm_polish(problem, psi, t_end, log, iters=40):
    N, to_c, to_r, fg, residual_ops, _ = _make(problem)
    lam = 1e-6
    f = fg(to_r(psi))[0]
    for it in range(iters):
        if time.time() > t_end:
            break
        JTJ, JTr, _ = residual_ops(psi)
        b = -to_r(JTr())
        mv = lambda v: to_r(JTJ(to_c(v))) + lam * v
        op = LinearOperator((2 * N, 2 * N), matvec=mv, dtype=float)
        delta, _ = cg(op, b, maxiter=200, rtol=1e-10)
        cand = psi + to_c(delta)
        fc = fg(to_r(cand))[0]
        if fc < f:
            psi, f, lam = cand, fc, max(lam / 10, 1e-15)
        else:
            lam *= 10
        m = problem.metrics(psi)
        log({**m, "phase": "lm", "it": it, "lam": lam, "f": f})
        if m["max_err"] < 1e-13:
            break
    return psi


def search(problem, rng, budget_s, log):
    t_end = time.time() + budget_s
    N, to_c, to_r, fg, _, fg_ld = _make(problem)
    obj_c = fg_ld if OBJ == "logdet" else fg

    sN = 1.0 / np.sqrt(N)

    def phase_psi(th):
        return (np.exp(1j * th) * sN).reshape(problem.shape)

    def obj_p(th):
        z = np.exp(1j * th) * sN
        f, g = fg(np.concatenate([z.real, z.imag]))
        G = g[:N] + 1j * g[N:]
        return f, -np.imag(np.conj(G) * z)

    def obj_r(xr):
        f, g = obj_c(np.concatenate([xr, np.zeros(N)]))
        return f, g[:N]
    best, best_err = None, float("inf")
    restart = 0
    while time.time() < t_end:
        real = restart % REAL_EVERY != REAL_EVERY - 1
        phase = restart % PHASE_EVERY != PHASE_EVERY - 1
        psi = problem.random_state(rng)
        if real:
            psi = psi.real / np.linalg.norm(psi.real)
        for _ in range(3):
            for c in rng.permutation(len(problem.cuts)):
                psi = problem.project_cut(psi, problem.cuts[c])
        obj = obj_r if real else obj_c
        x = psi.real.ravel().copy() if real else to_r(psi)
        if phase:
            real, obj = False, obj_p
            x = rng.uniform(0, 2 * np.pi, N)
        stall_prev = float("inf")
        while time.time() < t_end:
            res = minimize(obj, x, jac=True, method="L-BFGS-B",
                           options={"maxiter": 200, "maxcor": 30, "gtol": 1e-14, "ftol": 1e-16})
            x = res.x
            if phase:
                psi = phase_psi(x)
            else:
                psi = x.reshape(problem.shape).astype(complex) if real else to_c(x)
            m = problem.metrics(psi)
            log({**m, "phase": "lbfgs", "restart": restart, "real": real, "phase_ansatz": phase, "f": float(res.fun)})
            if m["max_err"] < best_err:
                best, best_err = psi / np.linalg.norm(psi), m["max_err"]
            if m["max_err"] < 1e-3:
                psi = _lm_polish(problem, psi, t_end, log)
                m = problem.metrics(psi)
                if m["max_err"] < best_err:
                    best, best_err = psi / np.linalg.norm(psi), m["max_err"]
                if best_err < 1e-12:
                    return best
                real, phase, obj = False, False, obj_c
                x = to_r(psi)
            if res.fun > STALL * stall_prev:
                break
            stall_prev = res.fun
        restart += 1
    return best
