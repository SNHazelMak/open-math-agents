"""Session-3 job: SECTOR SCAN. Twist fits are made on the 0.4771 evo incumbent (fresh polar-fit seeds per round),
and instead of descending only in the single best (grid, mu) eigenspace, every sector with excess projection weight
>= MINEX (grids 6 and 12) is descended (early abandonment; release only for new values < 0.4771 that are not the
known 2*sqrt(3)-3 attractor). Saves improvements over the best allowed warm start (shared_best 0.4641) atomically.
usage: python -B teams/<id>/symmetry/symfit3.py WALL SEED [SMOKE]
Session-2 docstring follows (rounds of A/B/C from the best allowed warm start; adapted from symfit.py).
Session-1 docstring follows. new symmetry fits of the 0.4771070 incumbent, then project/descend/release.

Phase A  purity fingerprint P(T) = tr rho_T^2 over all 256 subsets T (LU-invariant); score every party permutation
         by rms |P(T) - P(pi T)|; keep the best few per admissible cycle type (draft_2 Theorem 1:
         (8),(7,1),(6,2),(5,1^3),(4,4),(3,3,1,1),(2^4)).
Phase B  polar-ascent fit of an LU twist (x)U_i P_pi for each candidate (overlap |<psi,T psi>|); gauge to
         D P_pi (D diagonal on cycle starts), round monodromy phases to a grid, scan the eigenvalue mu, keep the
         (grid, mu) with the largest projection weight of the gauged state.
Phase C  for the best candidates by weight: project the gauged state onto V(T, mu), annealed smooth-max + minimax
         there, then release to the full space (no kick, then small kicks). Improvements over the start state are
         re-scored with Problem(8,4).metrics and saved atomically to best_state.npy.

usage (from research/ame84): python -B teams/<id>/symmetry/symfit.py WALL_SECONDS SEED
"""
import itertools
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from twist import *  # noqa: E402,F401,F403
import opt  # noqa: E402
from fit_lu import polar_fit, gauge  # noqa: E402

WALL = float(sys.argv[1]) if len(sys.argv) > 1 else 2580.0
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
SMOKE = len(sys.argv) > 3 and sys.argv[3] == "SMOKE"
PHASES = "ABC"
T0 = time.time()
DEADLINE = T0 + WALL
LOGF = open(os.path.join(HERE, f"symfit3_log_{SEED}{'_smoke' if SMOKE else ''}.jsonl"), "a")
ATTRACTOR = 2 * math.sqrt(3) - 3
SEEN_VALUES = []
ID = list(range(N))
ADMISSIBLE = [(8,), (7, 1), (6, 2), (5, 1, 1, 1), (4, 4), (3, 3, 1, 1), (2, 2, 2, 2)]


def log(d):
    d["t"] = round(time.time() - T0, 1)
    LOGF.write(json.dumps(d, default=lambda o: o.tolist() if hasattr(o, "tolist") else float(o)) + "\n")
    LOGF.flush()


EVO_PSI = None


def load_start():
    global EVO_PSI
    best, src = None, None
    for p in [os.path.join(HERE, "..", "shared_best.npy"),
              os.path.join(HERE, "..", "..", "..", "evo", "best_state.npy")]:
        if not os.path.exists(p):
            continue
        try:
            psi = np.load(p).astype(complex).ravel()
            psi /= np.linalg.norm(psi)
            e = PB.metrics(psi.reshape(SHAPE))["max_err"]
        except Exception as ex:  # noqa: BLE001
            log({"load_fail": p, "err": str(ex)})
            continue
        log({"start_candidate": p, "max_err": e})
        if p.endswith(os.path.join("evo", "best_state.npy")):
            EVO_PSI = psi
        if best is None or e < best[0]:
            best, src = (e, psi), p
    return best[0], best[1], src


BEST_E, BEST_PSI, SRC = load_start()
log({"start": SRC, "max_err": BEST_E, "seed": SEED, "wall": WALL})


def save(psi, tag):
    global BEST_E, BEST_PSI
    psi = psi / np.linalg.norm(psi)
    e = PB.metrics(psi.reshape(SHAPE))["max_err"]
    if e < BEST_E - 1e-13:
        BEST_E, BEST_PSI = e, psi
        tmp = os.path.join(HERE, "best_state.tmp.npy")
        np.save(tmp, psi.reshape(SHAPE))
        os.replace(tmp, os.path.join(HERE, "best_state.npy"))
        log({"SAVED": e, "tag": tag})
    return e


# ---------------- Phase A: fingerprint ----------------
def purities(psi):
    x = psi.reshape(SHAPE)
    P = np.empty(256)
    for m in range(256):
        S = [j for j in range(N) if m >> j & 1]
        Sc = [j for j in range(N) if not m >> j & 1]
        if len(S) > 4:
            S, Sc = Sc, S
        M = x.transpose(S + Sc).reshape(4 ** len(S), -1)
        r = M @ M.conj().T
        P[m] = np.vdot(r, r).real
    return P


def cycle_type(p):
    return tuple(sorted((len(c) for c in cycles(list(p))), reverse=True))


def perm_scores(P):
    perms = np.array(list(itertools.permutations(range(N))))
    bits = (np.arange(256)[:, None] >> np.arange(N)[None, :]) & 1
    img = bits @ (1 << perms).T                     # (256, nperm): image mask of each subset
    lp = np.log(P)
    sc = np.sqrt(((lp[img] - lp[:, None]) ** 2).mean(0))
    return perms, sc


def phase_a(psi, per_type=3, gtol=1e-5):
    P = purities(psi)
    perms, sc = perm_scores(P)
    types = [cycle_type(p) for p in perms]
    sz = np.array([bin(m).count("1") for m in range(256)])
    bad = [[j for j in range(N) if m >> j & 1] for m in range(256) if sz[m] == 3 and P[m] * 64 > 1 + 1e-3]
    G = [i for i in np.argsort(sc) if sc[i] < gtol]
    log({"phaseA": "nonmax_triples", "triples": bad, "group_order": len(G),
         "group_types": sorted({str(types[i]) for i in G})})
    out, seen = {}, set()
    for i in G + [int(i) for i in np.argsort(sc)]:
        t = types[i]
        if t not in ADMISSIBLE:
            continue
        p = [int(v) for v in perms[i]]
        cyc = frozenset(tuple(pw(p, k)) for k in range(1, 9))
        if cyc in seen:
            continue
        lst = out.setdefault(t, [])
        if len(lst) < (per_type if sc[i] < gtol else 1) and (sc[i] < gtol or not lst):
            seen.add(cyc)
            lst.append((float(sc[i]), p))
    log({"phaseA": "purity_range", "min": P[1:255].min(), "max": P[1:255].max()})
    for t, lst in out.items():
        log({"phaseA": "type", "type": t, "top": lst})
    return out


def pw(p, s):
    q = list(range(N))
    for _ in range(s):
        q = compose(p, q)
    return q


# ---------------- Phase B: LU twist fit + gauge + eigenspace ----------------
def apply_A(psi, A):
    return apply_local(psi, {j: A[j] for j in range(N)}).ravel()


def eig_space(psi_g, pi, diag, grid):
    """Round monodromy phases (normalised so the first eigenvalue of each cycle start is 1) to 2pi/grid,
    scan mu, return best (weight, mu, Orbits, rounded diag)."""
    rd = {}
    for a, lam in diag.items():
        ang = np.angle(np.asarray(lam) / lam[0]) / (2 * np.pi)
        k = np.round(ang * grid) % grid
        rd[a] = np.exp(2j * np.pi * k / grid)
    orb = Orbits(pi, rd)
    L = int(np.lcm.reduce([len(c) for c in cycles(pi)]))
    best = (-1.0, None, 0)
    for k in range(grid * L):
        mu = np.exp(2j * np.pi * k / (grid * L))
        sp = orb.subspace(mu)
        if sp.dim == 0:
            continue
        w = np.linalg.norm(sp.reduce(psi_g)) ** 2
        if w - sp.dim / DIM > best[0] - best[2] / DIM:
            best = (w, mu, sp.dim)
    return best[0], best[1], best[2], orb, rd


def phase_b(psi, cands, rng, restarts=10, sweeps=25, budget=600):
    dl = time.time() + budget
    res = []
    flat = sorted([(s, p, t) for t, lst in cands.items() for s, p in lst])
    for s, pi, t in flat:
        if time.time() > dl:
            break
        best = None
        for r in range(restarts):
            a, f, Us = polar_fit(psi, pi, rng, sweeps=sweeps)
            if best is None or a > best[0]:
                best = (a, f, Us)
        a, f, Us = polar_fit(psi, pi, rng, sweeps=40, Us=best[2])
        A, diag = gauge(Us, pi)
        psi_g = apply_A(psi, A)
        Tg = apply_local(apply_perm(psi_g, pi), {k: np.diag(v) for k, v in diag.items()}).ravel()
        chk = abs(np.vdot(psi_g, Tg))
        info = {"phaseB": "fit", "type": t, "pi": pi, "fp_score": s, "overlap": a, "gauge_check": chk}
        bestg = None
        for grid in (6, 12, 24):
            w, mu, dim, orb, rd = eig_space(psi_g, pi, diag, grid)
            info[f"w{grid}"] = w
            info[f"dim{grid}"] = dim
            if bestg is None or w - dim / DIM > bestg[0] - bestg[2] / DIM:
                bestg = (w, mu, dim, grid, rd)
        log(info)
        res.append({"w": bestg[0], "mu": bestg[1], "dim": bestg[2], "grid": bestg[3], "rd": bestg[4],
                    "pi": pi, "A": A, "type": t, "overlap": a, "diag": diag})
    for r in res:
        r["excess"] = r["w"] - r["dim"] / DIM      # weight beyond a random state's
    res.sort(key=lambda z: -z["excess"])
    return res


# ---------------- Phase C: descend in V, release ----------------
def descend(sp, gens, c, taus, per, budget, tag, abandon=None):
    so = opt.SubOpt(sp, gens, log=lambda d: log(dict(d, tag=tag)))
    dl = min(DEADLINE, time.time() + budget)
    c = c / np.linalg.norm(c)
    u, _ = so.eval(c, False)
    log({"descend": tag, "dim": sp.dim, "seed_err": math.sqrt(u.max())})
    for i, tau in enumerate(taus):
        if time.time() > dl:
            break
        c = so.smooth(c, tau, per, dl)
        log({"descend": tag, "tau": tau, "best": so.best_e, "nev": so.nev})
        if abandon and i in abandon and so.best_e > abandon[i]:
            log({"abandon": tag, "best": so.best_e})
            return so.best_c, so.best_e
    lam = None
    c = so.best_c
    while time.time() < dl:
        c2, lam = so.minimax(c, 300, dl, lam)
        if np.allclose(c2, c):
            break
        c = c2
    log({"descend_done": tag, "best": so.best_e, "nev": so.nev, "global": BEST_E})
    return so.best_c, so.best_e


FULL = None


def full_space():
    global FULL
    if FULL is None:
        FULL = Orbits(ID, {}).subspace(1.0)
    return FULL


def phase_c(cands, rng, ncand=4, rnd=0, kicks=True):
    full = full_space()
    sub_results = []
    for j, cd in enumerate(cands[:ncand]):
        if time.time() > DEADLINE - 200:
            break
        orb = Orbits(cd["pi"], cd["rd"])
        sp = orb.subspace(cd["mu"])
        psi_g = apply_A(BEST_PSI, cd["A"])
        c0 = sp.reduce(psi_g)
        tag = f"R{rnd}V{j}_{''.join(map(str, cd['type']))}"
        log({"phaseC": tag, "pi": cd["pi"], "w": cd["w"], "dim": sp.dim, "grid": cd["grid"],
             "mu_k": np.angle(cd["mu"]) / (2 * np.pi), "rd": {k: (np.angle(v) / (2 * np.pi)).round(4) for k, v in cd["rd"].items()}})
        remaining = DEADLINE - time.time()
        bud = min(300, remaining / max(1, (min(ncand, len(cands)) - j)) * 0.45)
        cs, es = descend(sp, [cd["pi"]], c0, (1e-2, 3e-3, 1e-3, 3e-4), 150, bud, tag)
        psi_s = sp.expand(cs)
        np.save(os.path.join(HERE, f"cand_{tag}.npy"), psi_s.reshape(SHAPE))
        save(psi_s, tag)
        sub_results.append((es, psi_s, tag))
        remaining = DEADLINE - time.time()
        bud = min(420, remaining / max(1, (min(ncand, len(cands)) - j)) * 0.8)
        cf, ef = descend(full, [ID], full.reduce(psi_s), (1e-3, 3e-4), 150, bud, tag + "_rel0")
        save(full.expand(cf), tag + "_rel0")
    # leftover time: kicks from the best released / subspace states
    sub_results.sort(key=lambda z: z[0])
    i = 0
    while kicks and sub_results and time.time() < DEADLINE - 120:
        es, psi_s, tag = sub_results[i % min(2, len(sub_results))]
        eps = [0.03, 0.06, 0.02][i % 3] * (0.7 + 0.6 * rng.random())
        z = rng.normal(size=full.dim) + 1j * rng.normal(size=full.dim)
        c = psi_s / np.linalg.norm(psi_s) + eps * z / np.linalg.norm(z)
        cf, ef = descend(full, [ID], c, (1e-3, 3e-4), 150, min(400, DEADLINE - time.time() - 30), f"{tag}_kick{i}")
        save(full.expand(cf), f"{tag}_kick{i}")
        i += 1


def sectors(cands, minex):
    """All (grid, mu) eigenspaces of each fitted twist with excess projection weight >= minex, deduplicated."""
    out, seen = [], set()
    for cd in cands:
        psi_g = apply_A(EVO_PSI, cd["A"])
        for grid in (6, 12):
            rd = {}
            for a, lam in cd["diag"].items():
                ang = np.angle(np.asarray(lam) / lam[0]) / (2 * np.pi)
                rd[a] = np.exp(2j * np.pi * (np.round(ang * grid) % grid) / grid)
            key0 = (tuple(cd["pi"]), tuple((a, tuple(np.round(np.angle(v) / (2 * np.pi) % 1, 6)))
                                           for a, v in sorted(rd.items())))
            orb = Orbits(cd["pi"], rd)
            L = int(np.lcm.reduce([len(c) for c in cycles(cd["pi"])]))
            for k in range(grid * L):
                mu = np.exp(2j * np.pi * k / (grid * L))
                key = key0 + (round(k / (grid * L), 6),)
                if key in seen:
                    continue
                seen.add(key)
                sp = orb.subspace(mu)
                if sp.dim == 0:
                    continue
                w = float(np.linalg.norm(sp.reduce(psi_g)) ** 2)
                ex = w - sp.dim / DIM
                if ex >= minex:
                    out.append({"excess": ex, "w": w, "dim": sp.dim, "mu": mu, "mu_k": k / (grid * L), "grid": grid,
                                "rd": rd, "pi": cd["pi"], "A": cd["A"], "type": cd["type"]})
    out.sort(key=lambda z: -z["excess"])
    return out


def scan(secs, rnd, per_budget, max_n):
    full = full_space()
    ref = min(BEST_E, 0.4771070263198721)
    ab = {0: ref + 0.07, 1: ref + 0.045, 2: ref + 0.02}
    for j, sc in enumerate(secs[:max_n]):
        if time.time() > DEADLINE - 150:
            break
        tag = f"S{rnd}_{j}_{''.join(map(str, sc['type']))}"
        sp = Orbits(sc["pi"], sc["rd"]).subspace(sc["mu"])
        c0 = sp.reduce(apply_A(EVO_PSI, sc["A"]))
        log({"sector": tag, "pi": sc["pi"], "grid": sc["grid"], "mu_k": sc["mu_k"], "w": sc["w"],
             "excess": sc["excess"], "dim": sp.dim,
             "rd": {k: (np.angle(v) / (2 * np.pi)).round(4) for k, v in sc["rd"].items()}})
        cs, es = descend(sp, [sc["pi"]], c0, (1e-2, 3e-3, 1e-3, 3e-4), 150, per_budget, tag, abandon=ab)
        psi_s = sp.expand(cs)
        kind = "attractor" if abs(es - ATTRACTOR) < 1e-7 else ("below" if es < ATTRACTOR else
                                                                 ("new" if es < 0.4771070263198721 else "worse"))
        SEEN_VALUES.append(round(es, 8))
        log({"sector_result": tag, "best": es, "kind": kind})
        if es < 0.48:
            np.save(os.path.join(HERE, f"cand3_{tag}.npy"), psi_s.reshape(SHAPE))
        save(psi_s, tag)
        # smoke + session-2: releases from values above 2*sqrt(3)-3 fall back onto it, so release only below it
        if kind == "below" and time.time() < DEADLINE - 200:
            cf, ef = descend(full, [ID], full.reduce(psi_s), (1e-3, 3e-4), 150,
                             min(360, DEADLINE - time.time() - 60), tag + "_rel")
            log({"release_result": tag, "best": ef})
            save(full.expand(cf), tag + "_rel")


def main():
    """Rounds: fingerprint of the evo incumbent -> LU-twist fits (fresh rng per round) -> sector scan."""
    rnd = 0
    while time.time() < DEADLINE - (0 if SMOKE else 400):
        rng = np.random.default_rng(1000 * SEED + rnd)
        cands = phase_a(EVO_PSI)
        if SMOKE:
            cands = dict(list(cands.items())[:1])
            res = phase_b(EVO_PSI, cands, rng, restarts=1, sweeps=3, budget=5)
        else:
            res = phase_b(EVO_PSI, cands, rng, restarts=6, sweeps=25, budget=min(360, 0.15 * WALL))
        secs = sectors(res, 0.02 if SMOKE else 0.05)
        log({"sectors": len(secs), "round": rnd,
             "top": [(s["type"], s["grid"], round(s["mu_k"], 4), round(s["excess"], 4), s["dim"]) for s in secs[:25]]})
        scan(secs, rnd, 20 if SMOKE else 110, 1 if SMOKE else 40)
        log({"ROUND_END": rnd, "best": BEST_E, "values": sorted(set(SEEN_VALUES))})
        rnd += 1
        if SMOKE:
            break
    log({"END": BEST_E, "values": sorted(set(SEEN_VALUES))})


if __name__ == "__main__":
    try:
        main()
    except Exception as ex:  # noqa: BLE001
        import traceback
        log({"FATAL": repr(ex), "tb": traceback.format_exc()})
