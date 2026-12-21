"""Landscape mapping for AME(8,4) by minimum-to-minimum paths (string method + climbing image).

Endpoints: psi* (evo/best_state.npy) and its images under the Mobius-Kantor automorphisms (GL(2,3) acting on
sites) and under complex conjugation + relabelling, each LU-aligned to psi*. New minima found by descents from
interior images are added to the pool and paths between pool members are mapped until the deadline.
Run from research/ame84:  python -B teams/<team>/path-map/pathmap.py --minutes 115 --out run1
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
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, ROOT)
from engine.core import Problem  # noqa: E402

N, Dloc = 8, 4
SHAPE = (Dloc,) * N
D = 256
PROB = Problem(N, Dloc)
PERMS = [c[0] + c[1] for c in PROB.cuts]
EYE = np.eye(D)
MK = [(1, 2, 3), (0, 3, 4), (1, 4, 5), (0, 1, 6), (2, 5, 6), (2, 4, 7), (0, 5, 7), (3, 6, 7)]
TRIPLES = list(itertools.combinations(range(N), 3))
STAR = 2 * np.sqrt(3) - 3

ap = argparse.ArgumentParser()
ap.add_argument("--minutes", type=float, default=115.0)
ap.add_argument("--out", default="run1")
ap.add_argument("--images", type=int, default=16)
ap.add_argument("--string-iters", type=int, default=60)
ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--dry", action="store_true")
args = ap.parse_args()

T0 = time.time()
DEADLINE = T0 + 60 * args.minutes
OUT = os.path.join(HERE, args.out)
os.makedirs(OUT, exist_ok=True)
LOG = open(os.path.join(OUT, "log.txt"), "a", buffering=1)
RNG = np.random.default_rng(args.seed)


def log(*a):
    LOG.write(f"[{time.time() - T0:8.1f}s] " + " ".join(str(x) for x in a) + "\n")


def jdump(name, obj):
    with open(os.path.join(OUT, name), "a") as f:
        f.write(json.dumps(obj) + "\n")


def left():
    return DEADLINE - time.time()


def low(sec):
    return left() < (2 if args.dry else sec)


# ---------------------------------------------------------------- objective
def cut_errs(x):
    x = x.reshape(SHAPE)
    x = x / np.linalg.norm(x)
    e = np.empty(len(PERMS))
    for i, p in enumerate(PERMS):
        M = x.transpose(p).reshape(D, D)
        e[i] = np.linalg.norm(D * (M @ M.conj().T) - EYE) / np.sqrt(D)
    return e


def smax_grad(x, beta):
    """Smooth max (log-sum-exp, temperature 1/beta) of the 35 cut errors and its real gradient on the sphere.
    x: unit complex vector of length 4^8. Returns (E, true max, grad projected on tangent space)."""
    xs = x.reshape(SHAPE)
    es, Gs = [], []
    for p in PERMS:
        M = xs.transpose(p).reshape(D, D)
        G = D * (M @ M.conj().T) - EYE
        e = np.linalg.norm(G) / np.sqrt(D)
        es.append(e)
        Gs.append((G, M))
    es = np.array(es)
    m = es.max()
    w = np.exp(beta * (es - m))
    Z = w.sum()
    E = m + np.log(Z) / beta
    w /= Z
    g = np.zeros(SHAPE, dtype=complex)
    for i, p in enumerate(PERMS):
        if w[i] < 1e-12:
            continue
        G, M = Gs[i]
        # d(e^2) real gradient wrt M is 4 G M; de = d(e^2)/(2e)
        gm = (w[i] * 4.0 / (2 * max(es[i], 1e-15))) * (G @ M)
        g += gm.reshape([Dloc] * N).transpose(np.argsort(p))
    g = g.reshape(-1)
    g -= np.real(np.vdot(x, g)) * x
    return E, m, g


def descend(x, betas=(60, 200, 600, 2000), iters=(80, 80, 80, 120)):
    """Minimax descent: L-BFGS on smooth max with a beta continuation. Returns (unit x, exact max err)."""
    x = x / np.linalg.norm(x)
    for beta, it in zip(betas, iters):
        if low(5):
            break

        def f(y):
            nrm = np.linalg.norm(y)
            z = (y[: len(y) // 2] + 1j * y[len(y) // 2:]) / nrm
            E, _, g = smax_grad(z, beta)
            g = g / nrm
            return E, np.concatenate([g.real, g.imag])

        y0 = np.concatenate([x.real, x.imag])
        r = minimize(f, y0, jac=True, method="L-BFGS-B", options={"maxiter": it, "maxcor": 20})
        z = r.x[: len(r.x) // 2] + 1j * r.x[len(r.x) // 2:]
        x = z / np.linalg.norm(z)
    return x, float(cut_errs(x).max())


# ---------------------------------------------------------------- best-state bookkeeping
BEST = {"val": np.inf}


def consider(x, tag):
    v = float(PROB.metrics(x.reshape(SHAPE))["max_err"])
    if v < BEST["val"] - 1e-13:
        BEST["val"] = v
        st = (x / np.linalg.norm(x)).reshape(SHAPE)
        tmp = os.path.join(HERE, "best_state.tmp.npy")
        np.save(tmp, st)
        os.replace(tmp, os.path.join(HERE, "best_state.npy"))
        log(f"NEW BEST {v:.15f} from {tag}")
        jdump("best.jsonl", {"t": time.time() - T0, "val": v, "tag": tag})
        if v < STAR - 1e-9:
            log("*** CANDIDATE BELOW 2sqrt3-3 ***", tag)
    return v


# ---------------------------------------------------------------- LU alignment
def apply_site(T, U, j):
    return np.moveaxis(np.tensordot(U, T, axes=([1], [j])), 0, j)


def align(a, b, starts=12, sweeps=40):
    """Maximise |<a| U_1 x ... x U_8 |b>| over U(4)^8 and a global phase (alternating polar sweeps).
    Returns (aligned b as unit vector with <a|b> real >= 0, overlap)."""
    A = a.reshape(SHAPE)
    B = b.reshape(SHAPE)
    best = (-1.0, None)
    for s in range(starts):
        if s == 0:
            Us = [np.eye(Dloc, dtype=complex) for _ in range(N)]
        else:
            Us = []
            for _ in range(N):
                q, r = np.linalg.qr(RNG.normal(size=(4, 4)) + 1j * RNG.normal(size=(4, 4)))
                Us.append(q * (np.diag(r) / abs(np.diag(r))))
        T = B
        for j in range(N):
            T = apply_site(T, Us[j], j)
        prev = -1
        for _ in range(sweeps):
            for j in range(N):
                T = apply_site(T, Us[j].conj().T, j)  # remove U_j
                ax = [k for k in range(N) if k != j]
                C = np.tensordot(A.conj(), T, axes=(ax, ax))  # C[p,q] = sum conj(a)_p T_q
                W, sv, Vh = np.linalg.svd(C.T)
                Us[j] = Vh.conj().T @ W.conj().T
                T = apply_site(T, Us[j], j)
            ov = abs(np.vdot(A, T))
            if ov - prev < 1e-10:
                break
            prev = ov
        if ov > best[0]:
            best = (ov, T.copy())
        if best[0] > 1 - 1e-9:
            break
    ov, T = best
    t = T.reshape(-1)
    ph = np.vdot(a.reshape(-1), t)
    t = t * (np.conj(ph) / abs(ph)) if abs(ph) > 0 else t
    return t / np.linalg.norm(t), float(ov)


# ---------------------------------------------------------------- invariants for dedup
def triple_excess(x):
    xs = x.reshape(SHAPE)
    out = []
    for t in TRIPLES:
        rest = [k for k in range(N) if k not in t]
        M = xs.transpose(list(t) + rest).reshape(64, 1024)
        out.append(np.linalg.norm(64 * (M @ M.conj().T) - np.eye(64)) / 8.0)
    return np.array(out)


def signature(x):
    e = np.sort(cut_errs(x))
    t = np.sort(triple_excess(x))
    return np.round(np.concatenate([e, t]), 4)


# ---------------------------------------------------------------- string method
def phase_fix(ref, x):
    ph = np.vdot(ref, x)
    return x * (np.conj(ph) / abs(ph)) if abs(ph) > 1e-14 else x


def slerp(a, b, t):
    c = np.clip(np.real(np.vdot(a, b)), -1, 1)
    om = np.arccos(c)
    if om < 1e-9:
        return a.copy()
    return (np.sin((1 - t) * om) * a + np.sin(t * om) * b) / np.sin(om)


def reparam(X):
    d = np.array([np.linalg.norm(X[i + 1] - X[i]) for i in range(len(X) - 1)])
    s = np.concatenate([[0], np.cumsum(d)])
    s /= s[-1]
    tgt = np.linspace(0, 1, len(X))
    Y = [X[0]]
    for t in tgt[1:-1]:
        k = min(np.searchsorted(s, t) - 1, len(X) - 2)
        k = max(k, 0)
        u = (t - s[k]) / max(s[k + 1] - s[k], 1e-15)
        y = (1 - u) * X[k] + u * X[k + 1]
        Y.append(y / np.linalg.norm(y))
    Y.append(X[-1])
    for i in range(1, len(Y) - 1):
        Y[i] = phase_fix(Y[i - 1], Y[i])
    return Y


def string_path(a, b, nimg, iters, beta=60.0, step=0.03, tag=""):
    X = [slerp(a, b, t) for t in np.linspace(0, 1, nimg)]
    for it in range(iters):
        if low(60):
            break
        for i in range(1, nimg - 1):
            _, _, g = smax_grad(X[i], beta)
            gn = np.linalg.norm(g)
            h = min(step, step / max(gn, 1e-12) * 1.0) if gn > 1 else step
            y = X[i] - h * g
            X[i] = y / np.linalg.norm(y)
        X = reparam(X)
        if it % 10 == 0:
            E = [cut_errs(x).max() for x in X]
            log(f"  string {tag} it {it} max-image {max(E):.5f} at {int(np.argmax(E))}")
    # climbing image
    E = [cut_errs(x).max() for x in X]
    ci = int(np.argmax(E[1:-1])) + 1
    for it in range(max(5, iters // 3)):
        if low(60):
            break
        tau = X[ci + 1] - X[ci - 1]
        tau -= np.real(np.vdot(X[ci], tau)) * X[ci]
        tau /= np.linalg.norm(tau)
        _, _, g = smax_grad(X[ci], beta)
        F = -g + 2 * np.real(np.vdot(tau, g)) * tau
        fn = np.linalg.norm(F)
        y = X[ci] + min(step, step / max(fn, 1e-12)) * F
        X[ci] = y / np.linalg.norm(y)
    E = [float(cut_errs(x).max()) for x in X]
    return X, E, ci


# ---------------------------------------------------------------- main
def mk_automorphisms():
    tri = {frozenset(t) for t in MK}
    out = []
    for p in itertools.permutations(range(N)):
        if all(frozenset(p[k] for k in t) in tri for t in MK):
            out.append(list(p))
    return out


def main():
    log("start", vars(args))
    warm = [os.path.join(ROOT, "evo", "best_state.npy"),
            os.path.join(HERE, "..", "shared_best.npy")]
    states = [np.load(w).astype(complex).reshape(-1) for w in warm if os.path.exists(w)]
    vals = [consider(s / np.linalg.norm(s), "warm") for s in states]
    psi = states[int(np.argmin(vals))]
    psi = psi / np.linalg.norm(psi)
    log("psi* max_err", cut_errs(psi).max())
    t = time.time()
    smax_grad(psi, 60.0)
    log("grad eval seconds", round(time.time() - t, 3))

    # finite-difference check of gradient (cheap, once)
    v = RNG.normal(size=psi.shape) + 1j * RNG.normal(size=psi.shape)
    v -= np.vdot(psi, v) * psi
    v /= np.linalg.norm(v)
    x0 = psi + 0.05 * v
    x0 /= np.linalg.norm(x0)
    E0, _, g0 = smax_grad(x0, 20.0)
    eps = 1e-6
    v2 = v - np.real(np.vdot(x0, v)) * x0
    xp = x0 + eps * v2
    xm = x0 - eps * v2
    fd = (smax_grad(xp / np.linalg.norm(xp), 20.0)[0] - smax_grad(xm / np.linalg.norm(xm), 20.0)[0]) / (2 * eps)
    log("gradcheck fd", fd, "analytic", float(np.real(np.vdot(g0, v2))))

    pool = [{"id": "psi*", "x": psi, "val": float(cut_errs(psi).max()), "sig": signature(psi)}]
    jdump("minima.jsonl", {"id": "psi*", "val": pool[0]["val"], "sig": pool[0]["sig"].tolist()})

    # endpoints: MK automorphism images and conjugate images
    auts = mk_automorphisms()
    log("MK automorphisms", len(auts))
    starts = 3 if args.dry else 10
    ends = []
    lifts = []
    rep_imgs = []
    for p in auts:
        if left() < 0.6 * 60 * args.minutes and not args.dry:
            break
        img = psi.reshape(SHAPE).transpose(p).reshape(-1)
        al, ov = align(psi, img, starts=starts)
        if ov > 1 - 1e-6:
            lifts.append(p)
            continue
        dup = False
        for r in rep_imgs:
            _, ov2 = align(r, img, starts=3)
            if ov2 > 1 - 1e-6:
                dup = True
                break
        jdump("align.jsonl", {"perm": p, "overlap_to_psi": ov, "dup": dup})
        log("perm", p, "overlap", round(ov, 6), "dup", dup)
        if not dup:
            rep_imgs.append(img)
            ends.append((f"mk{p}", al, ov))
        if args.dry and len(ends) >= 1:
            break
    log("lifting perms found", len(lifts), "distinct non-lifting images", len(ends))
    cbest = None
    for p in (auts[:4] if args.dry else auts):
        if left() < 0.5 * 60 * args.minutes and not args.dry:
            break
        img = psi.conj().reshape(SHAPE).transpose(p).reshape(-1)
        al, ov = align(psi, img, starts=3)
        jdump("align.jsonl", {"conj_perm": p, "overlap_to_psi": ov})
        if cbest is None or ov > cbest[2]:
            cbest = (f"conj{p}", al, ov)
    if cbest is not None:
        log("best conj alignment", cbest[0], cbest[2])
        if cbest[2] < 1 - 1e-6:
            ends.insert(0, cbest)
    # pre-order: lowest overlap first is the most "distant" image; process all
    ends.sort(key=lambda e: -e[2])

    def map_path(a_id, a, b_id, b):
        nimg = 6 if args.dry else args.images
        iters = 3 if args.dry else args.string_iters
        X, E, ci = string_path(a, b, nimg, iters, tag=f"{a_id}->{b_id}")
        barrier = max(E) - max(E[0], E[-1])
        rec = {"a": a_id, "b": b_id, "overlap_ab": float(abs(np.vdot(a, b))), "E": E, "climb": ci,
               "barrier": barrier, "saddle": max(E)}
        jdump("paths.jsonl", rec)
        log(f"PATH {a_id}->{b_id} saddle {max(E):.6f} barrier {barrier:.6f} E={np.round(E, 4).tolist()}")
        for i, x in enumerate(X[1:-1], 1):
            if E[i] < BEST["val"]:
                consider(x, f"image {i} of {a_id}->{b_id}")
        return X, E, ci

    def descend_and_record(x, tag, short=False):
        if short:
            y, v = descend(x, betas=(60, 300), iters=(40, 40))
        else:
            y, v = descend(x)
        consider(y, tag)
        sig = signature(y)
        same = None
        for m in pool:
            if np.max(np.abs(m["sig"] - sig)) < 2e-3:
                same = m["id"]
                break
        jdump("descents.jsonl", {"tag": tag, "val": v, "short": short, "same_as": same, "sig": sig.tolist()})
        log(f"descent {tag} short={short} -> {v:.6f} same_as={same}")
        return y, v, same

    bands = []
    for eid, b, ov in ends:
        if low(300) and not args.dry:
            break
        X, E, ci = map_path("psi*", psi, eid, b)
        bands.append((E, X, ci, eid))
        # descents from interior images (short), then long from the best distinct ones
        idx = list(range(1, len(X) - 1))
        idx.sort(key=lambda i: abs(i - ci))  # saddle region first
        cand = []
        for i in idx[: (2 if args.dry else 8)]:
            if low(240):
                break
            pert = X[i] + 0.01 * (RNG.normal(size=X[i].shape) + 1j * RNG.normal(size=X[i].shape)) / np.sqrt(2 * X[i].size)
            for side, z in (("img", X[i]), ("pert", pert / np.linalg.norm(pert))):
                y, v, same = descend_and_record(z, f"{eid} img{i} {side}", short=True)
                cand.append((v, y, same, f"{eid} img{i} {side}"))
                if args.dry:
                    break
        cand.sort(key=lambda c: c[0])
        for v, y, same, tag in cand[: (1 if args.dry else 3)]:
            if low(240):
                break
            if same is not None and v > STAR + 1e-6 and len(pool) > 6:
                continue
            y2, v2, same2 = descend_and_record(y, tag + " long")
            if same2 is None:
                mid = f"m{len(pool)}"
                pool.append({"id": mid, "x": y2, "val": v2, "sig": signature(y2)})
                jdump("minima.jsonl", {"id": mid, "val": v2, "from": tag, "sig": pool[-1]["sig"].tolist()})
                log("NEW MINIMUM", mid, v2)
        if args.dry:
            break

    # perturbed copies of the lowest-barrier band's saddle and lowest interior image
    if bands:
        E, X, ci, eid = min(bands, key=lambda bd: max(bd[0]))
        lo = int(np.argmin(E[1:-1])) + 1
        for k in range(2 if args.dry else 12):
            if low(200):
                break
            base = X[ci] if k % 2 == 0 else X[lo]
            eps = [0.02, 0.05, 0.1, 0.2][(k // 2) % 4]
            z = base + eps * (RNG.normal(size=base.shape) + 1j * RNG.normal(size=base.shape)) / np.sqrt(2 * base.size)
            y, v, same = descend_and_record(z / np.linalg.norm(z), f"lowband {eid} {'saddle' if k % 2 == 0 else 'low'} eps{eps}")
            if same is None and v < 0.6:
                mid = f"m{len(pool)}"
                pool.append({"id": mid, "x": y, "val": v, "sig": signature(y)})
                jdump("minima.jsonl", {"id": mid, "val": v, "from": "lowband", "sig": pool[-1]["sig"].tolist()})

    # remaining time: paths between pool minima (LU-aligned), lowest pairs first
    done = set()
    while left() > 400 and not args.dry:
        pairs = [(i, j) for i in range(len(pool)) for j in range(i + 1, len(pool)) if (i, j) not in done]
        if not pairs:
            # no new pairs: re-map psi* to a random endpoint with a different seed path (perturbed slerp)
            if not ends:
                break
            eid, b, _ = ends[RNG.integers(len(ends))]
            a = psi + 0.05 * (RNG.normal(size=psi.shape) + 1j * RNG.normal(size=psi.shape)) / np.sqrt(2 * psi.size)
            X, E, ci = map_path("psi*~", a / np.linalg.norm(a), eid, b)
            y, v, same = descend_and_record(X[ci], f"repath {eid} saddle")
            continue
        pairs.sort(key=lambda ij: pool[ij[0]]["val"] + pool[ij[1]]["val"])
        i, j = pairs[0]
        done.add((i, j))
        b, ov = align(pool[i]["x"], pool[j]["x"], starts=6)
        log("pool align", pool[i]["id"], pool[j]["id"], ov)
        X, E, ci = map_path(pool[i]["id"], pool[i]["x"], pool[j]["id"], b)
        for k in [ci, int(np.argmin(E[1:-1])) + 1]:
            if low(240):
                break
            y, v, same = descend_and_record(X[k], f"{pool[i]['id']}->{pool[j]['id']} img{k}")
            if same is None and v < 0.6:
                mid = f"m{len(pool)}"
                pool.append({"id": mid, "x": y, "val": v, "sig": signature(y)})
                jdump("minima.jsonl", {"id": mid, "val": v, "from": "pool path", "sig": pool[-1]["sig"].tolist()})
                log("NEW MINIMUM", mid, v)
    log("done. best", BEST["val"], "pool", [(m["id"], round(m["val"], 6)) for m in pool])


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:  # log and exit cleanly
        import traceback
        log("ERROR", repr(exc), traceback.format_exc())
        raise
