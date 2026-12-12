"""Basin hopping inside LU-twisted symmetric subspaces around the incumbent (session 1 job).

T = D P_{H6} with the fitted twist of the incumbent (sites 0 and 4, mu = e^{2 pi i 6/72}); the incumbent
is exactly T-invariant. Subspaces used: V(T) (dim 5464), V(T^2) (twisted 3-cycle part), V(T^3) (twisted
involution part), other eigenvalues of T, and the full space. Each trial: seed from the current best
(projected) plus a random kick, annealed smooth-max (L-BFGS), then damped minimax. Improvements are
re-scored with engine.core.Problem.metrics and saved atomically to best_state.npy.

usage (from research/ame84): python -B <team>/hop.py WALL_SECONDS [rng_seed]
"""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from twist import *  # noqa: E402,F401
import opt  # noqa: E402

WALL = float(sys.argv[1]) if len(sys.argv) > 1 else 2580.0
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
T0 = time.time()
DEADLINE = T0 + WALL
LOGF = open(os.path.join(HERE, f"hop_log_{SEED}.jsonl"), "a")


def log(d):
    d["t"] = round(time.time() - T0, 1)
    LOGF.write(json.dumps(d, default=float) + "\n")
    LOGF.flush()


RD = {0: np.exp(2j * np.pi * np.array([0, 0, 6, 6]) / 12), 4: np.exp(2j * np.pi * np.array([0, 8, 4, 4]) / 12)}
MU_K = 6
ID = list(range(N))


def pw(p, s):
    q = list(range(N))
    for _ in range(s):
        q = compose(p, q)
    return q


def make_space(key):
    if key == "full":
        orb = Orbits(ID, {})
        return orb.subspace(1.0), [ID]
    if key.startswith("T"):
        s, mk = (key[1:].split("mu") + [None])[:2]
        s = int(s)
        mu = np.exp(2j * np.pi * (int(mk) if mk else MU_K) / 72) ** s
        pi = pw(H6, s)
        dg = power_diag(H6, RD, s) if s > 1 else RD
        orb = Orbits(pi, dg)
        return orb.subspace(mu), [pi]
    raise ValueError(key)


SPACES = {}


def space(key):
    if key not in SPACES:
        sp, gens = make_space(key)
        SPACES[key] = (sp, gens)
        log({"space": key, "dim": sp.dim})
    return SPACES[key]


def load_start():
    best, src = None, None
    for p in [os.path.join(HERE, "best_state.npy"), os.path.join(HERE, "..", "shared_best.npy"),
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
        log({"start_candidate": os.path.basename(p), "max_err": e})
        if best is None or e < best[0]:
            best, src = (e, psi), p
    return best[0], best[1], src


BEST_E, BEST_PSI, SRC = load_start()
log({"start": SRC, "max_err": BEST_E})


def save(psi, e):
    global BEST_E, BEST_PSI
    psi = psi / np.linalg.norm(psi)
    e_core = PB.metrics(psi.reshape(SHAPE))["max_err"]
    if e_core < BEST_E - 1e-13:
        BEST_E, BEST_PSI = e_core, psi
        tmp = os.path.join(HERE, "best_state.tmp.npy")
        np.save(tmp, psi.reshape(SHAPE))
        os.replace(tmp, os.path.join(HERE, "best_state.npy"))
        log({"SAVED": e_core})
    return e_core


def trial(key, eps, taus, per, budget, rng, seed_kind="best"):
    sp, gens = space(key)
    if seed_kind == "rand":
        c = rng.normal(size=sp.dim) + 1j * rng.normal(size=sp.dim)
    else:
        c = sp.reduce(BEST_PSI)
        w = np.linalg.norm(c) ** 2
        c /= np.linalg.norm(c)
        z = rng.normal(size=sp.dim) + 1j * rng.normal(size=sp.dim)
        c = c + eps * z / np.linalg.norm(z)
        log({"trial": key, "eps": eps, "proj_weight": w})
    c /= np.linalg.norm(c)
    so = opt.SubOpt(sp, gens, log=log)
    dl = min(DEADLINE, time.time() + budget)
    u, _ = so.eval(c, False)
    log({"trial": key, "seed": seed_kind, "eps": eps, "seed_err": math.sqrt(u.max())})
    for tau in taus:
        if time.time() > dl:
            break
        c = so.smooth(c, tau, per, dl)
        log({"tau": tau, "best": so.best_e})
    lam = None
    while time.time() < dl:
        c2, lam = so.minimax(c, 300, dl, lam)
        if np.allclose(c2, c):
            break
        c = c2
    e = so.best_e
    psi = sp.expand(so.best_c)
    log({"trial_done": key, "eps": eps, "best": e, "global": BEST_E, "nev": so.nev})
    if e < BEST_E - 1e-12:
        save(psi, e)
    return e


PLAN = [
    # (space, eps, taus, per, budget, seed_kind)
    ("T2", 0.15, (1e-2, 3e-3, 1e-3, 3e-4), 200, 330, "best"),
    ("T1", 0.15, (1e-2, 3e-3, 1e-3, 3e-4), 200, 240, "best"),
    ("T3", 0.15, (1e-2, 3e-3, 1e-3, 3e-4), 200, 330, "best"),
    ("T1", 0.4, (1e-2, 3e-3, 1e-3, 3e-4), 200, 240, "best"),
    ("full", 0.08, (3e-3, 1e-3, 3e-4), 200, 360, "best"),
    ("T1mu24", 0.0, (3e-2, 1e-2, 3e-3, 1e-3, 3e-4), 250, 300, "rand"),
    ("T1", 0.0, (3e-2, 1e-2, 3e-3, 1e-3, 3e-4), 250, 300, "rand"),
    ("T2", 0.3, (3e-2, 1e-2, 3e-3, 1e-3, 3e-4), 200, 330, "best"),
]


def main():
    rng = np.random.default_rng(SEED)
    i = 0
    while time.time() < DEADLINE - 30:
        key, eps, taus, per, budget, kind = PLAN[i % len(PLAN)]
        if i >= len(PLAN):
            eps *= 0.5 + rng.random()
        try:
            trial(key, eps, taus, per, budget, rng, kind)
        except Exception as ex:  # noqa: BLE001
            log({"trial_error": key, "err": repr(ex)})
        i += 1
    log({"finished": True, "best": BEST_E})


if __name__ == "__main__":
    main()
