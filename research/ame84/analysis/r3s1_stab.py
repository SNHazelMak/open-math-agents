"""[r3s1] Full monomial stabilizer of a saved state: all U = (L_0 (x) ... (x) L_{n-1}) o P(pi), L_j monomial
(level perm p_j x diagonal phases), with U psi = lam psi.  Backtracking over (pi, p_j) pruned by 1- and 2-site
moment invariants of |psi|^4, |psi|^6; then exact modulus check and a product-phase fit.
Usage: py analysis/r3s1_stab.py runs/<run>/state_n8_d4_s1.npy
"""
import itertools
import sys
import time

import numpy as np


def stabilizer(psi, tol=1e-6, max_out=20000, t_lim=20, fixed_pi=None):
    n, d = psi.ndim, psi.shape[0]
    psi = psi / np.linalg.norm(psi)
    a = np.abs(psi)
    invs1, invs2 = [], []
    for pw in (4, 6):
        A = a ** pw * d ** n
        f = np.array([[A.take(v, axis=j).sum() for v in range(d)] for j in range(n)])
        g = {}
        for j, k in itertools.combinations(range(n), 2):
            ax = tuple(x for x in range(n) if x not in (j, k))
            g[(j, k)] = A.sum(axis=ax)
            g[(k, j)] = g[(j, k)].T
        invs1.append(f)
        invs2.append(g)
    perms = list(itertools.permutations(range(d)))
    t0 = time.time()
    found = []

    def close(x, y):
        return np.allclose(x, y, rtol=tol, atol=tol * np.abs(y).max())

    def rec(j, pi, ps):
        if time.time() - t0 > t_lim or len(found) >= max_out:
            return
        if j == n:
            found.append((tuple(pi), tuple(ps)))
            return
        for tj in (range(n) if fixed_pi is None else [fixed_pi[j]]):
            if tj in pi:
                continue
            for p in perms:
                p = np.array(p)
                if not all(close(f[tj][p], f[j]) for f in invs1):
                    continue
                ok = True
                for i in range(j):
                    for g in invs2:
                        if not close(g[(pi[i], tj)][np.ix_(ps[i], p)], g[(i, j)]):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    rec(j + 1, pi + [tj], ps + [p])

    rec(0, [], [])
    t_bt = time.time() - t0
    # exact checks
    N = d ** n
    dig = np.indices(psi.shape).reshape(n, N)
    w = d ** np.arange(n - 1, -1, -1)
    flat = psi.ravel()
    x0 = int(np.argmax(np.abs(flat)))
    out = []
    for pi, ps in found:
        y = np.zeros(N, np.int64)
        for j in range(n):
            y += ps[j][dig[j]] * w[pi[j]]
        if not np.allclose(np.abs(flat[y]), np.abs(flat), atol=1e-7):
            continue
        r = flat[y] / flat  # U psi = lam psi:  (U psi)[y(x)] = ph(x) psi(x)  =>  need psi[y]/psi = lam / ph(x)
        r = r / np.abs(r)
        # product-structure test around base point x0
        xb = dig[:, x0]
        pred = np.full(N, r[x0])
        for j in range(n):
            rj = np.empty(d, complex)
            for v in range(d):
                xx = xb.copy()
                xx[j] = v
                rj[v] = r[int((xx * w).sum())] / r[x0]
            pred = pred * rj[dig[j]]
        dev = np.abs(pred - r).max()
        out.append((pi, tuple(tuple(int(t) for t in p) for p in ps), dev))
    return found, out, t_bt


if __name__ == "__main__":
    psi = np.load(sys.argv[1])
    n = psi.ndim
    if len(sys.argv) > 2 and sys.argv[2] == "cosets":
        sys.path.insert(0, ".")
        from strategies.r1s3 import _psl
        P = set(_psl(n - 1))
        reps, seen = [], set()
        for s_ in itertools.permutations(range(n)):
            if s_ in seen:
                continue
            reps.append(s_)
            for h in P:
                seen.add(tuple(s_[h[i]] for i in range(n)))
        print("cosets of PSL:", len(reps))
        for s_ in reps:
            fnd, out, tb = stabilizer(psi, fixed_pi=s_, t_lim=2)
            good = [o for o in out if o[2] < 1e-5]
            if fnd:
                print(s_, "cand", len(fnd), "modexact", len(out), "good", len(good), f"{tb:.2f}s",
                      "min dev", min([o[2] for o in out], default=None))
        sys.exit()
    found, out, t_bt = stabilizer(psi, fixed_pi=tuple(range(n)))
    good = [o for o in out if o[2] < 1e-5]
    print(f"modulus-candidates after invariants: {len(found)} (backtrack {t_bt:.1f}s); "
          f"modulus-exact: {len(out)}; with product phases: {len(good)}")
    pis = sorted({o[0] for o in good})
    print("distinct party perms:", len(pis))
    kern = [o for o in good if o[0] == tuple(range(psi.ndim))]
    print("pure local (pi = id) symmetries:", len(kern))
    for o in kern[:20]:
        print("  ", o[1], f"dev={o[2]:.1e}")
    devs = sorted(o[2] for o in out)
    print("phase-fit deviations (smallest 10):", [f"{x:.1e}" for x in devs[:10]])
    # level-perm content of the non-identity perms (first few)
    for o in good[:10]:
        print(o[0], o[1])
