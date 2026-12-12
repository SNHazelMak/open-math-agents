"""Leave the Moebius-Kantor fingerprint class of AME(8,4) states.

Usage (from research/ame84): python -B <team>/symmetry/leave.py BUDGET_S SEED [SMOKE]

For each target triple-defect pattern C (the set of triples allowed to stay non-maximal):
  1. relabel the warm start so that as many of its non-maximal triples as possible fall in C;
  2. optionally descend inside a plain permutation-symmetric subspace V(pi, mu) for pi in Aut(C);
  3. "steer": minimax over 35 cut errors + w * (excess of triples outside C) (full space);
  4. "release": pure 35-cut minimax in the full space;
  5. fingerprint the result (non-maximal triples, excesses, automorphism group of the defect set).
Improvements in the true objective (Problem(8,4).metrics max_err) are saved atomically to best_state.npy.
Log: leave_log_<SEED>.jsonl in this folder (nothing on stdout).
"""
from __future__ import annotations

import itertools
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from twist import PB, SHAPE, DIM, Orbits, apply_perm, lemma11_violations, cycles  # noqa: E402
import opt as OPT  # noqa: E402

import numpy as np  # noqa: E402
from scipy.optimize import minimize  # noqa: E402

BUDGET = float(sys.argv[1]) if len(sys.argv) > 1 else 2580
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
SMOKE = len(sys.argv) > 3 and sys.argv[3] == "SMOKE"
T0 = time.time()
END = T0 + BUDGET
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
WARM = [os.path.join(ROOT, "evo", "best_state.npy"), os.path.join(HERE, "..", "shared_best.npy")]
LOGF = open(os.path.join(HERE, f"leave_log_{SEED}{'_smoke' if SMOKE else ''}.jsonl"), "a")
RNG = np.random.default_rng(SEED)
FLOOR = 2 * math.sqrt(3) - 3


def log(d):
    d = dict(d)
    d["t"] = round(time.time() - T0, 1)
    LOGF.write(json.dumps(d, default=float) + "\n")
    LOGF.flush()


TRIPLES = list(itertools.combinations(range(8), 3))
QUADS = list(itertools.combinations(range(8), 4))
MK = [(1, 2, 3), (0, 3, 4), (1, 4, 5), (0, 1, 6), (2, 5, 6), (2, 4, 7), (0, 5, 7), (3, 6, 7)]
FANO = [tuple(sorted(((i) % 7, (i + 1) % 7, (i + 3) % 7))) for i in range(7)]
BLK0 = list(itertools.combinations((0, 1, 2, 3), 3))
BLK1 = list(itertools.combinations((4, 5, 6, 7), 3))
PERMS = list(itertools.permutations(range(8)))


def img(p, t):
    return tuple(sorted(p[x] for x in t))


def aut(C):
    S = set(map(tuple, C))
    return [list(p) for p in PERMS if all(img(p, t) in S for t in S)]


# ---------------------------------------------------------------- state io / scoring
best_val, best_psi, last_save = math.inf, None, 0.0
pending = None


def true_err(psi):
    return PB.metrics(psi.reshape(SHAPE))["max_err"]


def offer(psi, val_hint, force=False):
    """Record a candidate; re-score with Problem.metrics and save atomically (throttled)."""
    global best_val, best_psi, last_save, pending
    if val_hint < best_val - 1e-13:
        pending = (psi.copy(), val_hint)
    if pending is not None and (force or time.time() - last_save > 20):
        p, _ = pending
        pending = None
        p = p / np.linalg.norm(p)
        v = true_err(p)
        if v < best_val - 1e-13:
            best_val, best_psi = v, p.copy()
            tmp = os.path.join(HERE, "best_state.tmp.npy")
            np.save(tmp, p.reshape(SHAPE).astype(np.complex128))
            os.replace(tmp, os.path.join(HERE, "best_state.npy"))
            log({"event": "saved", "max_err": v, "below_floor": v < FLOOR - 1e-9})
        last_save = time.time()


# ---------------------------------------------------------------- weighted terms (cuts + triples)
class Terms:
    def __init__(self, trip_w):
        self.items = [(S, Sc, 256, 1.0) for S, Sc in PB.cuts]
        for t, w in trip_w.items():
            if w > 0:
                self.items.append((list(t), [j for j in range(8) if j not in t], 64, float(w)))
        self.w = np.array([it[3] for it in self.items])
        self.ncut = len(PB.cuts)

    def eval(self, psi, need_grad=True):
        x = psi.reshape(SHAPE)
        u = np.empty(len(self.items))
        g = []
        for i, (S, Sc, D, w) in enumerate(self.items):
            m = np.ascontiguousarray(x.transpose(S + Sc).reshape(D, -1))
            c = D * (m @ m.conj().T)
            c[np.diag_indices(D)] -= 1
            u[i] = np.vdot(c, c).real / D
            if need_grad:
                gm = 4 * w * (c @ m)
                g.append(gm.reshape((4,) * 8).transpose(np.argsort(S + Sc)).ravel())
        return u, (np.array(g) if need_grad else None)


class FullOpt:
    def __init__(self, terms):
        self.T = terms
        self.nev = 0
        self.best_obj, self.best_c = math.inf, None

    def eval(self, c, grad=True):
        nc = np.linalg.norm(c)
        ch = c / nc
        u, G = self.T.eval(ch, grad)
        self.nev += 1
        cut = math.sqrt(u[: self.T.ncut].max())
        offer(ch, cut)
        uw = u * self.T.w
        if uw.max() < self.best_obj:
            self.best_obj, self.best_c = uw.max(), ch.copy()
        if not grad:
            return uw, None, cut
        G = (G - np.outer((G @ ch.conj()).real, ch)) / nc
        return uw, G, cut

    def smooth(self, c, tau, maxiter, deadline):
        n = len(c)

        def f(xv):
            if time.time() > deadline:
                raise TimeoutError
            cc = xv[:n] + 1j * xv[n:]
            u, G, _ = self.eval(cc)
            z = np.exp((u - u.max()) / tau)
            F = u.max() + tau * math.log(z.sum())
            gc = (z / z.sum()) @ G
            return F, np.concatenate([gc.real, gc.imag])

        try:
            r = minimize(f, np.concatenate([c.real, c.imag]), jac=True, method="L-BFGS-B",
                         options={"maxiter": maxiter, "maxcor": 30, "gtol": 1e-12, "ftol": 1e-15})
            cc = r.x[:n] + 1j * r.x[n:]
        except TimeoutError:
            cc = self.best_c
        return cc / np.linalg.norm(cc)

    def minimax(self, c, iters, deadline):
        u, G, _ = self.eval(c)
        lam = None
        for it in range(iters):
            if time.time() > deadline:
                break
            Q = (G.conj() @ G.T).real
            if lam is None:
                lam = 10 * np.sqrt(np.trace(Q) / len(u)) / max(u.max(), 1e-12)
            ok = False
            for _ in range(12):
                w = OPT._dual_simplex(u, Q, lam)
                d = -(w @ G) / lam
                cn = c + d
                cn /= np.linalg.norm(cn)
                un, Gn, _ = self.eval(cn)
                if un.max() < u.max() - 1e-14:
                    c, u, G = cn, un, Gn
                    lam *= 0.5
                    ok = True
                    break
                lam *= 4
            if not ok:
                break
        return c


def descend(psi, trip_w, budget, taus, tag):
    deadline = min(END - 5, time.time() + budget)
    op = FullOpt(Terms(trip_w))
    c = psi.ravel().astype(complex)
    c /= np.linalg.norm(c)
    u, _, cut = op.eval(c, False)
    log({"tag": tag, "stage": "start", "obj": math.sqrt(u.max()), "cut": cut})
    for tau in taus:
        if time.time() > deadline:
            break
        c = op.smooth(c, tau, 400, deadline)
        u, _, cut = op.eval(c, False)
        log({"tag": tag, "stage": "smooth", "tau": tau, "obj": math.sqrt(u.max()), "cut": cut, "nev": op.nev})
    while time.time() < deadline:
        c2 = op.minimax(c, 100, deadline)
        u, _, cut = op.eval(c2, False)
        log({"tag": tag, "stage": "minimax", "obj": math.sqrt(u.max()), "cut": cut, "nev": op.nev})
        if np.linalg.norm(c2 - c) < 1e-12:
            break
        c = c2
    c = op.best_c
    offer(c, math.inf, force=True)
    return c


# ---------------------------------------------------------------- fingerprint
def excess(psi, S):
    Sc = [j for j in range(8) if j not in S]
    D = 4 ** len(S)
    m = psi.reshape(SHAPE).transpose(list(S) + Sc).reshape(D, -1)
    r = m @ m.conj().T
    return D * np.vdot(r, r).real - 1


def fingerprint(psi, tag):
    psi = psi / np.linalg.norm(psi)
    pairs = [excess(psi, p) for p in itertools.combinations(range(8), 2)]
    tri = np.array([excess(psi, t) for t in TRIPLES])
    quad = np.array([excess(psi, q) for q in QUADS])
    thr = 1e-6
    bad = [TRIPLES[i] for i in np.nonzero(tri > thr)[0]]
    d = {"tag": tag, "stage": "fingerprint", "max_err": true_err(psi), "pair_max_excess": max(pairs),
         "n_bad_triples": len(bad), "bad_triples": ["".join(map(str, t)) for t in bad],
         "bad_excess": sorted(np.round(tri[tri > thr], 7).tolist()), "quad_excess_min": quad.min(),
         "quad_excess_max": quad.max(), "is_MK": sorted(bad) == sorted(MK) or len(bad) == 8 and _iso_mk(bad)}
    if 0 < len(bad) <= 28:
        d["aut_order"] = len(aut(bad))
    log(d)
    return d


_MKS = None


def _iso_mk(bad):
    global _MKS
    if _MKS is None:
        _MKS = {frozenset(img(p, t) for t in MK) for p in PERMS}
    return frozenset(bad) in _MKS


def defect_set(psi, thr=1e-6):
    return [t for t in TRIPLES if excess(psi, t) > thr]


def relabel_into(psi, C):
    """Party relabelling of psi maximising |p(defects) & C| (max_err is relabel-invariant)."""
    bad = defect_set(psi)
    S = set(map(tuple, C))
    best, bp = -1, list(range(8))
    for p in PERMS:
        k = sum(img(p, t) in S for t in bad)
        if k > best:
            best, bp = k, list(p)
            if k == len(bad):
                break
    return apply_perm(psi, bp).ravel(), bp, best


# ---------------------------------------------------------------- symmetric subspace seeds
PLAIN_OK = {(8,), (6, 2), (4, 4), (3, 3, 1, 1), (2, 2, 2, 2)}


def ctype(p):
    return tuple(sorted((len(c) for c in cycles(p)), reverse=True))


def sub_descend(psi, C, budget, tag):
    """Plain-permutation eigenspaces V(pi, mu) for pi in Aut(C) of a Theorem-1-admissible type.
    Pick the (pi, mu) with the largest excess projection weight of psi, descend there with cut loss."""
    G = aut(C)
    cands = {}
    for p in G:
        ct = ctype(p)
        if ct in PLAIN_OK and ct not in cands:
            cands[ct] = p
    best = None
    for ct, p in cands.items():
        order = math.lcm(*[len(c) for c in cycles(p)])
        orb = Orbits(p, {})
        for k in range(order):
            mu = np.exp(2j * np.pi * k / order)
            if lemma11_violations(p, {}, mu):
                continue
            sp = orb.subspace(mu)
            if sp.dim == 0:
                continue
            w = np.linalg.norm(sp.reduce(psi)) ** 2 - sp.dim / DIM
            if best is None or w > best[0]:
                best = (w, p, mu, sp, ct)
        if time.time() > END - 60:
            break
    if best is None:
        log({"tag": tag, "stage": "sub", "note": "no admissible (pi,mu)"})
        return psi
    w, p, mu, sp, ct = best
    c0 = sp.reduce(psi)
    if np.linalg.norm(c0) < 1e-8:
        c0 = RNG.normal(size=sp.dim) + 1j * RNG.normal(size=sp.dim)
    log({"tag": tag, "stage": "sub_pick", "pi": p, "type": ct, "mu_angle": float(np.angle(mu) / (2 * np.pi)),
         "dim": sp.dim, "w_excess": w})
    c, e = OPT.run(sp, [p], c0, min(budget, END - time.time() - 30),
                   log=lambda d: log({**d, "tag": tag, "stage": "sub_" + d.get("stage", "")}),
                   taus=(1e-2, 3e-3, 1e-3, 3e-4), per=300)
    out = sp.expand(c)
    offer(out, e, force=True)
    log({"tag": tag, "stage": "sub_done", "max_err": e})
    return out


# ---------------------------------------------------------------- variants
def outside(C, w):
    S = set(map(tuple, C))
    return {t: w for t in TRIPLES if t not in S}


VARIANTS = [
    # name, target set C (None = no relabel), triple weights, use subspace
    ("hered_all_1.5", None, {t: 1.5 for t in TRIPLES}, False),
    ("MK_half_2.0", None, {t: 2.0 for t in MK[:4]}, False),
    ("two_blocks", BLK0 + BLK1, outside(BLK0 + BLK1, 1.6), False),
    ("fano+pt", FANO, outside(FANO, 1.6), False),
    ("two_blocks_sub", BLK0 + BLK1, outside(BLK0 + BLK1, 1.6), True),
    ("MK_minus1_sub", MK[1:], outside(MK[1:], 1.6), True),
    ("one_block", BLK0, outside(BLK0, 1.6), False),
    ("MK_all_1.5", None, {t: 1.5 for t in MK}, False),
    ("fano+pt_sub", FANO, outside(FANO, 1.6), True),
]


def run_variant(name, C, tw, use_sub, psi0, b_steer, b_rel, b_sub, kick=0.0):
    tag = name + (f"_k{kick:g}" if kick else "")
    psi = psi0.copy()
    if C is not None:
        psi, p, k = relabel_into(psi, C)
        log({"tag": tag, "stage": "relabel", "perm": p, "defects_in_C": k})
    if kick:
        psi = psi + kick * (RNG.normal(size=DIM) + 1j * RNG.normal(size=DIM)) / math.sqrt(2 * DIM)
        psi /= np.linalg.norm(psi)
    if use_sub:
        psi = sub_descend(psi, C, b_sub, tag)
        fingerprint(psi, tag + ":sub")
    psi = descend(psi, tw, b_steer, (1e-2, 3e-3, 1e-3), tag + ":steer")
    fingerprint(psi, tag + ":steer")
    psi = descend(psi, {}, b_rel, (1e-3, 3e-4), tag + ":release")
    fp = fingerprint(psi, tag + ":release")
    log({"tag": tag, "stage": "variant_done", "max_err": fp["max_err"], "n_bad": fp["n_bad_triples"],
         "is_MK": fp["is_MK"], "best_so_far": best_val})
    return psi, fp


def main():
    global best_val, best_psi
    warm = []
    for f in WARM:
        if os.path.exists(f):
            p = np.load(f).astype(complex).ravel()
            p /= np.linalg.norm(p)
            warm.append((true_err(p), f, p))
    warm.sort(key=lambda z: z[0])
    v0, f0, psi0 = warm[0]
    best_val, best_psi = v0, psi0.copy()
    log({"event": "start", "warm": f0, "max_err": v0, "budget": BUDGET, "seed": SEED, "smoke": SMOKE})
    fingerprint(psi0, "warm")
    if SMOKE:
        bs, br, bb = 25, 20, 25
        todo = [VARIANTS[int(sys.argv[4])]] if len(sys.argv) > 4 else VARIANTS[:1]
    else:
        bs, br, bb = 130, 130, 110
        todo = VARIANTS
    results = []
    for v in todo:
        if time.time() > END - 60:
            break
        try:
            _, fp = run_variant(*v, psi0, bs, br, bb)
            results.append((fp["max_err"], v))
        except Exception as ex:  # keep going on any variant failure
            log({"tag": v[0], "error": repr(ex)})
    # remaining time: kicked repeats of the most promising variants
    results.sort(key=lambda z: z[0])
    i = 0
    while not SMOKE and results and time.time() < END - 200:
        _, v = results[i % min(3, len(results))]
        try:
            run_variant(*v, psi0, bs, br, bb, kick=float(RNG.choice([0.05, 0.1, 0.2])))
        except Exception as ex:
            log({"tag": v[0], "error": repr(ex)})
        i += 1
    offer(best_psi, math.inf, force=True)
    log({"event": "end", "best": best_val, "below_floor": best_val < FLOOR - 1e-9})


if __name__ == "__main__":
    main()
