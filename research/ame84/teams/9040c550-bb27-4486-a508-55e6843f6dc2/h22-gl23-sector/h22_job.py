"""H22: GL(2,3)-invariant sector of AME(8,4) (parties = nonzero vectors of F_3^2, digits = points of P^1(F_3)).

Unattended job. Phases (wall-clock budgeted by --minutes):
  0. build the group action, word orbits, cut orbits for chi in {trivial, det}; verify invariance.
  1. record projections: evo/best_state.npy (and its complex conjugate) relabelled by every bijection that carries the
     GL(2,3) party action onto the automorphism group of the record's Moebius-Kantor triple set, times 24 uniform digit
     permutations; best ones are LU-aligned (alternating per-site Procrustes) to maximise the sector weight.
  2. multistart floor study inside each sector: random Gaussian, flat random phase, graph-phase and record-projection
     starts; smooth-max (increasing beta) on the 3 orbit squared errors, L-BFGS.
  3. release the best distinct endpoints to the full 4^8 space (smooth-max over all 35 cuts).
  4. final verification with engine.core.Problem(8,4).metrics and generator residuals; summary.json.
Writes only into the folder containing this script. Logs to job_log.txt.
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))  # research/ame84
sys.path.insert(0, ROOT)
from engine.core import Problem  # noqa: E402

INCUMBENT = 2 * np.sqrt(3) - 3
N, D = 8, 4
DIM = D ** N
T0 = time.time()
LOG = None


def log(msg):
    line = f"[{time.time() - T0:8.1f}s] {msg}"
    LOG.write(line + "\n")
    LOG.flush()


def elapsed_min():
    return (time.time() - T0) / 60


# ----------------------------------------------------------------------------------------------------------------------
# Group action
# ----------------------------------------------------------------------------------------------------------------------
VECS = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]  # lexicographic: party p <-> VECS[p]
LINES = [(1, 0), (0, 1), (1, 1), (1, 2)]  # digit j <-> line spanned by LINES[j]


def line_index(v):
    a, b = v[0] % 3, v[1] % 3
    if a == 0:
        return 1
    inv = 1 if a == 1 else 2
    return LINES.index((1, (b * inv) % 3))


def gl23():
    mats = []
    for a, b, c, d in itertools.product(range(3), repeat=4):
        if (a * d - b * c) % 3:
            mats.append(((a, b), (c, d)))
    return mats


def apply(m, v):
    return ((m[0][0] * v[0] + m[0][1] * v[1]) % 3, (m[1][0] * v[0] + m[1][1] * v[1]) % 3)


def build_group():
    G = []
    for m in gl23():
        sigma = np.array([VECS.index(apply(m, v)) for v in VECS])
        lam = np.array([line_index(apply(m, l)) for l in LINES])
        det = (m[0][0] * m[1][1] - m[0][1] * m[1][0]) % 3
        G.append({"m": m, "sigma": sigma, "lam": lam, "det": 1 if det == 1 else -1})
    return G


WORDS = np.array(list(itertools.product(range(D), repeat=N)), dtype=np.int64)  # row = flat index (C order)
POW = D ** np.arange(N - 1, -1, -1)


def word_perm(g):
    """P[idx(x)] = idx(g.x) with (g.x)_{sigma(p)} = lam(x_p)."""
    Y = np.empty_like(WORDS)
    Y[:, g["sigma"]] = g["lam"][WORDS]
    return Y @ POW


class Sector:
    def __init__(self, G, chi_name):
        self.chi_name = chi_name
        self.G = G
        self.chi = np.array([1 if chi_name == "triv" else g["det"] for g in G], dtype=float)
        self.P = np.stack([word_perm(g) for g in G])  # (48, 65536)
        rep = self.P.min(axis=0)  # least word in orbit
        reps, orb_all = np.unique(rep, return_inverse=True)
        self.n_orbits_total = len(reps)
        # stabiliser check: orbit valid iff chi(g)=1 for all g fixing its rep
        valid = np.ones(len(reps), bool)
        for gi in range(len(G)):
            if self.chi[gi] != 1:
                fixed = self.P[gi][reps] == reps
                valid[fixed] = False
        phase = np.zeros(DIM)
        for gi in range(len(G)):
            phase[self.P[gi][reps]] = self.chi[gi]
        sizes_all = np.bincount(orb_all)
        cid = -np.ones(len(reps), np.int64)
        cid[valid] = np.arange(valid.sum())
        self.reps = reps[valid]
        self.sizes = sizes_all[valid]
        self.m = int(valid.sum())
        self.orb = cid[orb_all]
        ok = self.orb >= 0
        self.coef = np.where(ok, phase / np.sqrt(sizes_all[orb_all]), 0.0)
        self.orb_safe = np.where(ok, self.orb, 0)
        # cut orbits
        cuts = Problem(N, D).cuts
        canon = {}
        for i, (S, _) in enumerate(cuts):
            canon[frozenset(S)] = i
        seen, corbits = set(), []
        for i, (S, _) in enumerate(cuts):
            if i in seen:
                continue
            orbit = set()
            for g in G:
                img = frozenset(int(g["sigma"][p]) for p in S)
                if 0 not in img:
                    img = frozenset(set(range(N)) - img)
                orbit.add(canon[img])
            seen |= orbit
            corbits.append(sorted(orbit))
        self.cut_orbits = corbits
        self.rep_cuts = [cuts[o[0]] for o in corbits]

    def state(self, c):
        return (c[self.orb_safe] * self.coef).reshape((D,) * N)

    def project(self, psi):
        f = np.conj(self.coef) * psi.reshape(-1)
        re = np.bincount(self.orb_safe, weights=f.real, minlength=self.m)
        im = np.bincount(self.orb_safe, weights=f.imag, minlength=self.m)
        return re + 1j * im

    def residual(self, psi):
        a = psi.reshape(-1) / np.linalg.norm(psi)
        return max(np.linalg.norm(a[self.P[gi]] - self.chi[gi] * a) for gi in range(len(self.G)))


# ----------------------------------------------------------------------------------------------------------------------
# Cut errors and gradients
# ----------------------------------------------------------------------------------------------------------------------
KD = 256


def cut_F_grad(psi, cut, n):
    """F = ||256 MM^+/n - I||^2/256 (=err^2) and Wirtinger-type gradient g with dF = Re<g, dpsi>."""
    S, Sc = cut
    perm = list(S) + list(Sc)
    M = psi.transpose(perm).reshape(KD, -1)
    R = M @ M.conj().T
    E = (KD / n) * R - np.eye(KD)
    F = float(np.sum(np.abs(E) ** 2).real) / KD
    trERR = float(np.real(np.sum(E * R.T)))  # tr(E R)
    GM = (4.0 / n) * (E @ M)
    g = GM.reshape((D,) * N).transpose(np.argsort(perm)) - (4.0 * trERR / n ** 2) * psi
    return F, g


def smoothmax(Fs, beta):
    Fs = np.asarray(Fs)
    mx = Fs.max()
    w = np.exp(beta * (Fs - mx))
    s = w.sum()
    return mx + np.log(s) / beta, w / s


def sector_objective(sec, beta):
    def fun(x):
        c = x[: sec.m] + 1j * x[sec.m:]
        psi = sec.state(c)
        n = float(np.vdot(c, c).real)
        Fs, gs = zip(*(cut_F_grad(psi, cut, n) for cut in sec.rep_cuts))
        val, w = smoothmax(Fs, beta)
        g = sum(wi * gi for wi, gi in zip(w, gs))
        gc = sec.project(g)  # B^H g
        return val, np.concatenate([gc.real, gc.imag])
    return fun


def sector_errors(sec, c):
    psi = sec.state(c)
    n = float(np.vdot(c, c).real)
    return np.sqrt([cut_F_grad(psi, cut, n)[0] for cut in sec.rep_cuts])


BETAS = [30.0, 300.0, 3000.0, 3e4, 3e5]
ITERS = [120, 120, 200, 200, 150]


def sector_descent(sec, c0, betas=BETAS, iters=ITERS):
    x = np.concatenate([c0.real, c0.imag])
    x /= np.linalg.norm(x)
    nev = 0
    for beta, it in zip(betas, iters):
        r = minimize(sector_objective(sec, beta), x, jac=True, method="L-BFGS-B",
                     options={"maxiter": it, "maxcor": 30, "gtol": 1e-12, "ftol": 1e-15})
        x = r.x / np.linalg.norm(r.x)
        nev += r.nfev
    c = x[: sec.m] + 1j * x[sec.m:]
    return c, sector_errors(sec, c), nev


PROB = Problem(N, D)


def full_objective(beta):
    def fun(x):
        psi = (x[:DIM] + 1j * x[DIM:]).reshape((D,) * N)
        n = float(np.vdot(psi, psi).real)
        Fs, gs = zip(*(cut_F_grad(psi, cut, n) for cut in PROB.cuts))
        val, w = smoothmax(Fs, beta)
        g = sum(wi * gi for wi, gi in zip(w, gs)).reshape(-1)
        return val, np.concatenate([g.real, g.imag])
    return fun


def full_release(psi0, deadline, betas=(3000.0, 3e4, 3e5), iters=(150, 200, 200)):
    x = np.concatenate([psi0.real.reshape(-1), psi0.imag.reshape(-1)])
    x /= np.linalg.norm(x)
    for beta, it in zip(betas, iters):
        if time.time() > deadline:
            break
        r = minimize(full_objective(beta), x, jac=True, method="L-BFGS-B",
                     options={"maxiter": it, "maxcor": 20, "gtol": 1e-12, "ftol": 1e-15})
        x = r.x / np.linalg.norm(r.x)
    return (x[:DIM] + 1j * x[DIM:]).reshape((D,) * N)


# ----------------------------------------------------------------------------------------------------------------------
# Fingerprints
# ----------------------------------------------------------------------------------------------------------------------
TRIPLES = list(itertools.combinations(range(N), 3))


def fingerprint(psi):
    psi = psi / np.linalg.norm(psi)
    e = PROB.cut_errors(psi)
    mx = e.max()
    ex = []
    for T in TRIPLES:
        rest = [p for p in range(N) if p not in T]
        M = psi.transpose(list(T) + rest).reshape(64, -1)
        R = M @ M.conj().T
        ex.append(float(np.real(np.sum(np.abs(R) ** 2))) - 1 / 64)
    ex = np.array(ex)
    bad = [T for T, v in zip(TRIPLES, ex) if v > 1e-6]
    pair_ex = []
    for P in itertools.combinations(range(N), 2):
        rest = [p for p in range(N) if p not in P]
        M = psi.transpose(list(P) + rest).reshape(16, -1)
        R = M @ M.conj().T
        pair_ex.append(float(np.real(np.sum(np.abs(R) ** 2))) - 1 / 16)
    return {
        "max_err": float(mx),
        "n_active_1e-6": int(np.sum(e > mx - 1e-6)),
        "cut_err_levels": sorted({round(float(v), 6) for v in e}),
        "n_nonmax_triples": len(bad),
        "triple_excess_levels": sorted({round(float(v), 6) for v in ex}),
        "max_pair_excess": float(max(pair_ex)),
        "nonmax_triples": ["".join(map(str, T)) for T in bad] if len(bad) <= 12 else "many",
    }


# ----------------------------------------------------------------------------------------------------------------------
# Record relabellings
# ----------------------------------------------------------------------------------------------------------------------
MK = [(1, 2, 3), (0, 3, 4), (1, 4, 5), (0, 1, 6), (2, 5, 6), (2, 4, 7), (0, 5, 7), (3, 6, 7)]


def relabel(psi, phi):
    """Party relabelling: new party phi[p] carries old party p."""
    return psi.transpose(np.argsort(phi))


def mk_bijections(G):
    mkset = {frozenset(t) for t in MK}
    aut = []
    for perm in itertools.permutations(range(N)):
        if all(frozenset(perm[i] for i in t) in mkset for t in MK):
            aut.append(perm)
    autset = set(aut)
    gens = [tuple(int(s) for s in g["sigma"]) for g in G]
    phis = []
    for phi in itertools.permutations(range(N)):
        # record party r <-> sector party phi[r]; need phi^-1 sigma phi in Aut(MK) for all sigma
        inv = np.argsort(phi)
        if all(tuple(int(inv[s[phi[r]]]) for r in range(N)) in autset for s in gens):
            phis.append(phi)
    return aut, phis


def lu_align(sec, psi, iters=40):
    """Alternating per-site unitaries maximising the sector weight ||P(U psi)||^2 (local Procrustes)."""
    psi = psi / np.linalg.norm(psi)
    Us = [np.eye(D, dtype=complex) for _ in range(N)]
    cur = psi.copy()
    w = None
    for _ in range(iters):
        for p in range(N):
            proj = sec.state(sec.project(cur))
            # overlap <proj, U_p cur>: maximise over U_p -> polar of K = cur_p proj_p^+
            A = np.moveaxis(cur, p, 0).reshape(D, -1)
            B = np.moveaxis(proj, p, 0).reshape(D, -1)
            K = B @ A.conj().T
            u, _, vh = np.linalg.svd(K)
            V = u @ vh
            cur = np.moveaxis(np.tensordot(V, np.moveaxis(cur, p, 0), axes=(1, 0)), 0, p)
            Us[p] = V @ Us[p]
        w = float(np.linalg.norm(sec.project(cur)) ** 2)
    return cur, w


# ----------------------------------------------------------------------------------------------------------------------
# Starts
# ----------------------------------------------------------------------------------------------------------------------
def graph_phase_state(rng):
    G = rng.integers(0, 4, size=(N, N))
    G = np.triu(G, 1)
    gam = rng.integers(0, 4, size=N)
    X = WORDS
    q = np.einsum("ip,pq,iq->i", X, G, X) + (X ** 2) @ gam
    return (1j ** (q % 4)).reshape((D,) * N) / 256


def make_start(sec, kind, rng):
    if kind == "gauss":
        return rng.normal(size=sec.m) + 1j * rng.normal(size=sec.m)
    if kind == "flatphase":
        return np.sqrt(sec.sizes) * np.exp(2j * np.pi * rng.random(sec.m))
    if kind == "graph":
        psi = graph_phase_state(rng)
        c = sec.project(psi)
        if np.linalg.norm(c) < 1e-3:
            c = np.sqrt(sec.sizes) * psi.reshape(-1)[sec.reps] * 256
        return c + 0.05 * np.linalg.norm(c) / np.sqrt(sec.m) * (rng.normal(size=sec.m) + 1j * rng.normal(size=sec.m))
    raise ValueError(kind)


# ----------------------------------------------------------------------------------------------------------------------
class Saver:
    def __init__(self):
        self.best = np.inf
        self.path = os.path.join(HERE, "best_state.npy")

    def offer(self, psi, label):
        psi = psi / np.linalg.norm(psi)
        v = PROB.metrics(psi)["max_err"]
        if v < self.best - 1e-13:
            self.best = v
            tmp = os.path.join(HERE, "best_state.tmp.npy")
            with open(tmp, "wb") as f:
                np.save(f, psi.astype(np.complex128).reshape((D,) * N))
            os.replace(tmp, self.path)
            log(f"SAVED best_state.npy max_err={v:.13f} ({label}){'  *** BELOW INCUMBENT ***' if v < INCUMBENT - 1e-9 else ''}")
        return v


def main():
    global LOG
    ap = argparse.ArgumentParser()
    ap.add_argument("--minutes", type=float, default=43.0)
    ap.add_argument("--seed", type=int, default=2212)
    ap.add_argument("--release", type=int, default=8)
    ap.add_argument("--smoke", action="store_true")
    a = ap.parse_args()
    LOG = open(os.path.join(HERE, "job_log.txt" if not a.smoke else "smoke_log.txt"), "a", encoding="utf8")
    rng = np.random.default_rng(a.seed)
    if a.smoke:
        ITERS[:] = [5] * 5
    budget = a.minutes * 60
    summary = {"args": vars(a), "incumbent": INCUMBENT}
    saver = Saver()

    def dump():
        tmp = os.path.join(HERE, "summary.tmp.json")
        with open(tmp, "w", encoding="utf8") as f:
            json.dump(summary, f, indent=1, default=lambda o: o.tolist() if hasattr(o, "tolist") else str(o))
        os.replace(tmp, os.path.join(HERE, "summary.json" if not a.smoke else "smoke_summary.json"))

    # ---------------- phase 0
    G = build_group()
    assert len(G) == 48
    secs = {}
    for chi in ("triv", "det"):
        sec = Sector(G, chi)
        secs[chi] = sec
        c = rng.normal(size=sec.m) + 1j * rng.normal(size=sec.m)
        res = sec.residual(sec.state(c))
        info = {"word_orbits_total": sec.n_orbits_total, "coords": sec.m,
                "cut_orbit_sizes": [len(o) for o in sec.cut_orbits],
                "rep_cuts": [r[0] for r in sec.rep_cuts], "random_state_residual": res}
        # check orbit errors of a random sector state are constant on cut orbits
        psi = sec.state(c)
        e = PROB.cut_errors(psi)
        info["max_within_orbit_spread"] = max(float(np.ptp(e[o])) for o in sec.cut_orbits)
        summary[f"sector_{chi}"] = info
        log(f"sector {chi}: {info}")
    dump()

    rec = np.load(os.path.join(ROOT, "evo", "best_state.npy"))
    rec = rec / np.linalg.norm(rec)
    log(f"record max_err {PROB.metrics(rec)['max_err']:.16f}")
    shared = os.path.join(HERE, "..", "shared_best.npy")
    warm = [("record", rec), ("record_conj", rec.conj())]
    if os.path.exists(shared):
        s = np.load(shared)
        s = s / np.linalg.norm(s)
        warm += [("shared", s), ("shared_conj", s.conj())]
        log(f"shared_best present, max_err {PROB.metrics(s)['max_err']:.16f}")

    # ---------------- phase 1: record projections
    aut, phis = mk_bijections(G)
    log(f"|Aut(MK)| = {len(aut)}; MK-compatible bijections = {len(phis)}")
    summary["mk"] = {"aut": len(aut), "bijections": len(phis)}
    if not phis:
        phis = [tuple(range(N))]
    digit_perms = list(itertools.permutations(range(D)))
    proj_rows = []
    t1 = time.time()
    for pi, phi in enumerate(phis):
        if time.time() - t1 > 0.04 * budget:
            log(f"projection screen truncated by time at phi {pi}")
            break
        for wname, w in warm:
            base = relabel(w, phi)
            for di, dp in enumerate(digit_perms):
                st = base
                idx = np.array(dp)
                for p in range(N):
                    st = np.take(st, idx, axis=p)
                for chi, sec in secs.items():
                    c = sec.project(st)
                    wt = float(np.linalg.norm(c) ** 2)
                    if wt < 1e-12:
                        continue
                    e = sector_errors(sec, c).max()
                    proj_rows.append((float(e), wt, wname, pi, di, chi))
    proj_rows.sort()
    summary["projection_screen"] = {"n": len(proj_rows), "best_by_err": proj_rows[:10],
                                    "best_by_weight": sorted(proj_rows, key=lambda r: -r[1])[:10]}
    log(f"projection screen n={len(proj_rows)} best by err: {proj_rows[:5]}")
    log(f"best by weight: {summary['projection_screen']['best_by_weight'][:5]}")
    dump()

    # choose distinct seeds: top by err and top by weight, then LU-align
    chosen, keys = [], set()
    for r in proj_rows[:6] + sorted(proj_rows, key=lambda r: -r[1])[:6]:
        k = (round(r[0], 7), round(r[1], 7), r[5])
        if k not in keys:
            keys.add(k)
            chosen.append(r)
    record_starts = {"triv": [], "det": []}
    for r in chosen:
        if elapsed_min() * 60 > 0.15 * budget:
            break
        e, wt, wname, pi, di, chi = r
        st = relabel(dict(warm)[wname], phis[pi])
        idx = np.array(digit_perms[di])
        for p in range(N):
            st = np.take(st, idx, axis=p)
        sec = secs[chi]
        record_starts[chi].append((f"proj:{wname}:phi{pi}:dp{di}", sec.project(st)))
        al, wal = lu_align(sec, st, iters=15 if not a.smoke else 2)
        ca = sec.project(al)
        ea = sector_errors(sec, ca).max()
        record_starts[chi].append((f"lualign:{wname}:phi{pi}:dp{di}", ca))
        log(f"seed {wname} phi{pi} dp{di} {chi}: proj err {e:.4f} w {wt:.4f} -> LU-aligned w {wal:.4f} err {ea:.4f}")

    # random-LU restarts of the alignment: how much sector weight can any LU image of the record carry?
    lu_best = {}
    for chi, sec in secs.items():
        for j in range(6 if not a.smoke else 1):
            if elapsed_min() * 60 > 0.17 * budget:
                break
            st = rec
            for p in range(N):
                Z = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
                Q, _ = np.linalg.qr(Z)
                st = np.moveaxis(np.tensordot(Q, np.moveaxis(st, p, 0), axes=(1, 0)), 0, p)
            al, wal = lu_align(sec, st, iters=15 if not a.smoke else 2)
            ca = sec.project(al)
            ea = sector_errors(sec, ca).max()
            lu_best[chi] = max(lu_best.get(chi, 0.0), wal)
            record_starts[chi].append((f"lurand{j}:record", ca))
            log(f"random-LU align {chi} #{j}: weight {wal:.4f} err {ea:.4f} (generic weight {sec.m / DIM:.4f})")
    summary["record_lu_aligned_max_weight"] = lu_best

    # ---------------- phase 2: multistart floor study
    endpoints = []  # (max_err_sector, chi, kind, c)
    t2_end = T0 + 0.78 * budget
    kinds = ["gauss", "flatphase", "graph"]
    queue = []
    for chi in ("triv", "det"):
        for lab, c in record_starts[chi]:
            queue.append((chi, lab, c))
    k = 0
    best_sector = {"triv": np.inf, "det": np.inf}
    while time.time() < t2_end:
        if queue:
            chi, lab, c0 = queue.pop(0)
        else:
            chi = "triv" if (k % 3) != 2 else "det"
            lab = kinds[(k // 3) % 3] if chi == "triv" else kinds[k % 3]
            c0 = make_start(secs[chi], lab, rng)
            k += 1
        sec = secs[chi]
        ts = time.time()
        c, errs, nev = sector_descent(sec, c0)
        mx = float(errs.max())
        endpoints.append((mx, chi, lab, c, errs))
        log(f"end #{len(endpoints)} {chi} {lab}: max {mx:.10f} orbit errs {np.round(errs, 8).tolist()} nfev {nev} {time.time() - ts:.1f}s")
        if mx < best_sector[chi] - 1e-12:
            best_sector[chi] = mx
            saver.offer(sec.state(c), f"sector {chi} {lab}")
        if len(endpoints) % 10 == 0:
            vals = {ch: sorted(round(e[0], 6) for e in endpoints if e[1] == ch) for ch in secs}
            summary["sector_endpoints"] = {ch: {"n": len(v), "min": v[:1], "lowest10": v[:10],
                                                "hist_0.01": np.unique(np.floor(np.array(v) * 100) / 100, return_counts=True)
                                                if v else []} for ch, v in vals.items()}
            dump()
            np.savez_compressed(os.path.join(HERE, "endpoints_tmp.npz"),
                                **{f"{i}_{e[1]}_{e[2].replace(':', '_')}": e[3] for i, e in enumerate(endpoints)})
            os.replace(os.path.join(HERE, "endpoints_tmp.npz"), os.path.join(HERE, "sector_endpoints.npz"))
        if a.smoke and len(endpoints) >= 3:
            break

    # floor statistics
    fl = {}
    for ch in secs:
        v = np.array(sorted(e[0] for e in endpoints if e[1] == ch))
        if len(v) == 0:
            continue
        fl[ch] = {"n": int(len(v)), "min": float(v[0]),
                  "n_within_1e-6_of_min": int(np.sum(v < v[0] + 1e-6)),
                  "n_within_1e-3_of_min": int(np.sum(v < v[0] + 1e-3)),
                  "quantiles_10_50_90": np.quantile(v, [0.1, 0.5, 0.9]).tolist(),
                  "by_kind": {kd: float(min(e[0] for e in endpoints if e[1] == ch and e[2].split(':')[0] == kd))
                              for kd in {e[2].split(':')[0] for e in endpoints if e[1] == ch}}}
    summary["sector_floor"] = fl
    log(f"SECTOR FLOOR: {fl}")
    dump()
    np.savez_compressed(os.path.join(HERE, "endpoints_tmp.npz"),
                        **{f"{i}_{e[1]}_{e[2].replace(':', '_')}": e[3] for i, e in enumerate(endpoints)})
    os.replace(os.path.join(HERE, "endpoints_tmp.npz"), os.path.join(HERE, "sector_endpoints.npz"))

    # ---------------- phase 3: fingerprints + release
    endpoints.sort(key=lambda e: e[0])
    distinct = []
    for e in endpoints:
        if all(abs(e[0] - d[0]) > 1e-5 or e[1] != d[1] for d in distinct):
            distinct.append(e)
    rel = []
    deadline = T0 + 0.96 * budget
    for i, e in enumerate(distinct[: a.release]):
        if time.time() > deadline - 30:
            break
        sec = secs[e[1]]
        psi = sec.state(e[3])
        psi = psi / np.linalg.norm(psi)
        fp = fingerprint(psi)
        fp["residual"] = sec.residual(psi)
        row = {"chi": e[1], "kind": e[2], "sector_max": e[0], "fingerprint_sector": fp}
        log(f"distinct #{i} {e[1]} {e[2]} sector max {e[0]:.10f} fp {fp}")
        per_release = max(30.0, (deadline - time.time()) / max(1, min(a.release, len(distinct)) - i))
        psi_r = full_release(psi, min(deadline, time.time() + per_release),
                             iters=(150, 200, 200) if not a.smoke else (5, 5, 5))
        v = saver.offer(psi_r, f"release of {e[1]} {e[2]}")
        fpr = fingerprint(psi_r)
        fpr["residual_after_release"] = sec.residual(psi_r)
        row["released"] = fpr
        log(f"  released -> {v:.10f} fp {fpr}")
        rel.append(row)
        summary["releases"] = rel
        dump()

    # ---------------- phase 4: final verification
    if os.path.exists(saver.path):
        b = np.load(saver.path)
        summary["final_best"] = {"max_err_engine": PROB.metrics(b)["max_err"], "shape": list(b.shape),
                                 "norm": float(np.linalg.norm(b)),
                                 "below_incumbent": bool(PROB.metrics(b)["max_err"] < INCUMBENT - 1e-8)}
    summary["elapsed_min"] = elapsed_min()
    dump()
    log(f"DONE {summary.get('final_best')}")


if __name__ == "__main__":
    main()
