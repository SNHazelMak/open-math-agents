"""H11: non-additive union of the record's code with its GL(2,3) Moebius-Kantor images.

Single foreground process, no subprocesses. Run from R (research/ame84):
    python -B teams/<id>/h11-mk-union/h11_job.py [--budget-min 42] [--smoke]
All output goes to this file's directory (TD). Phase deadlines scale with --budget-min (default 42).
"""
import os
for _v in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[_v] = "4"
import sys, time, json, math, argparse, ctypes
from itertools import combinations, permutations, product
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

TD = Path(__file__).resolve().parent
R = TD.parents[2]
sys.path.insert(0, str(R))
from engine.core import Problem  # noqa: E402

SHAPE = (4,) * 8
N = 65536
C_REC = 2 * math.sqrt(3) - 3          # 0.4641016151377544
SAVE_THR = C_REC - 1e-6
PROB = Problem(8, 4)
CUTS = [c for c in combinations(range(8), 4) if 0 in c]
TRIPLES = list(combinations(range(8), 3))
MK = [(0, 1, 6), (0, 3, 4), (0, 5, 7), (1, 2, 3), (1, 4, 5), (2, 4, 7), (2, 5, 6), (3, 6, 7)]

# ---------------------------------------------------------------- code model (inlined from A/model.py)
GENS = [(0, 12699, 2), (0, 39729, 2), (4097, 2430, 2), (68, 18224, 2), (10, 7217, 2),
        (49155, 217, 3), (43010, 6647, 2), (33795, 261, 3), (41474, 6180, 2),
        (41220, 22053, 1), (8320, 18480, 0), (32800, 135, 2), (40980, 2214, 3)]
REPS = [1, 5, 16, 20, 34, 38, 51, 55]
V0 = np.array([1, 1, 1j, 1j, -1j, 1, -1, 1j])
V1 = np.array([0, 1 + 1j, 0, 1 + 1j, -1 - 1j, 0, -1 - 1j, 0])
PAR = np.array([i.bit_count() % 2 for i in range(N)], dtype=np.int16)


def charts():
    cls = np.full(N, -1, dtype=np.int16)
    ph = np.zeros(N, dtype=np.int16)
    for j, r in enumerate(REPS):
        x = np.array([r]); p = np.array([0])
        for a, b, k in GENS:
            if a:
                p = np.r_[p, (p + 2 * PAR[x & b] - k) % 4]
                x = np.r_[x, x ^ a]
        assert len(set(x)) == 2048 and (cls[x] < 0).all()
        cls[x], ph[x] = j, p
    return cls, ph


CLS, PH = charts()


def coeffs(v):
    a = np.zeros(N, complex); x = CLS >= 0
    a[x] = v[CLS[x]] * (1j) ** PH[x]
    return a


def encode(v):
    return coeffs(v) / np.sqrt(2048)


def P(p, v):
    return v.reshape(SHAPE).transpose(np.argsort(p)).ravel()


def compose(a, b):
    return tuple(a[b[i]] for i in range(8))


def nrm(v):
    return v / np.linalg.norm(v)


# ---------------------------------------------------------------- IO helpers
T0 = time.time()
LOG = open(TD / "run.log", "w", buffering=1)
PROG = open(TD / "progress.jsonl", "w", buffering=1)
ENDP = open(TD / "endpoints.jsonl", "w", buffering=1)
STATE = {"controls": {}, "rank": None, "endpoints": [], "best_nonrecord": None, "hits": [], "census": [],
         "saved_best": None, "last_summary": 0.0, "phase": "init", "calib": None}


def now():
    return (time.time() - T0) / 60.0


def log(*a):
    LOG.write(f"[{now():7.3f} min] " + " ".join(str(x) for x in a) + "\n")


def jlog(fh, rec):
    rec = dict(rec); rec["t_min"] = round(now(), 4)
    fh.write(json.dumps(rec, default=lambda o: o.tolist() if hasattr(o, "tolist") else str(o)) + "\n")


def atomic_save(path, arr):
    tmp = path.with_name(path.name + ".tmp")
    with open(tmp, "wb") as fh:
        np.save(fh, arr)
    os.replace(tmp, path)


def engine_err(psi):
    return PROB.metrics(nrm(psi).reshape(SHAPE))


def free_ram_gb():
    try:
        class MS(ctypes.Structure):
            _fields_ = [("l", ctypes.c_ulong), ("m", ctypes.c_ulong), ("t", ctypes.c_ulonglong),
                        ("a", ctypes.c_ulonglong), ("tp", ctypes.c_ulonglong), ("ap", ctypes.c_ulonglong),
                        ("tv", ctypes.c_ulonglong), ("av", ctypes.c_ulonglong), ("e", ctypes.c_ulonglong)]
        s = MS(); s.l = ctypes.sizeof(MS)
        ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(s))
        return s.a / 2**30
    except Exception:
        return 0.0


def on_candidate(psi, phi, tag):
    """Save rule: engine-verified max error below c - 1e-6."""
    m = engine_err(psi)
    log("candidate", tag, m)
    if m["max_err"] < SAVE_THR and (STATE["saved_best"] is None or m["max_err"] < STATE["saved_best"] - 1e-12):
        STATE["saved_best"] = m["max_err"]
        atomic_save(TD / "best_state.npy", nrm(psi).astype(np.complex128).reshape(SHAPE))
        if phi is not None:
            atomic_save(TD / "best_phi.npy", np.asarray(phi, np.complex128))
        with open(TD / "HIT.md", "a", encoding="utf-8") as fh:
            fh.write(f"- {now():.3f} min, {tag}: engine.core max_err {m['max_err']!r}, mean {m['mean_err']!r} "
                     f"(verified by engine.core; saved best_state.npy)\n")
        STATE["hits"].append({"tag": tag, **m})
        log("HIT saved", m)


# ---------------------------------------------------------------- evaluator
CUTP = [(tuple(c) + tuple(i for i in range(8) if i not in c)) for c in CUTS]
CUTI = [tuple(np.argsort(p)) for p in CUTP]
THR_F = SAVE_THR ** 2


class Evaluator:
    def __init__(self, B):
        self.B = B  # None means full space
        self.best_seen = np.inf

    def psi(self, phi):
        x = phi if self.B is None else self.B @ phi
        return x / np.linalg.norm(x)

    def pull(self, g):
        return g if self.B is None else (g.conj() @ self.B).conj()

    def fvec(self, psi, rm=False):
        T = psi.reshape(SHAPE)
        f = np.empty(35)
        RM = np.empty((35, N), complex) if rm else None
        for k, p in enumerate(CUTP):
            M = T.transpose(p).reshape(256, 256)
            rho = M @ M.conj().T
            f[k] = 256.0 * np.vdot(rho, rho).real - 1.0
            if rm:
                RM[k] = (rho @ M).reshape(SHAPE).transpose(CUTI[k]).ravel()
        return f, RM

    def check(self, f, psi, phi, tag):
        mf = f.max()
        if mf < THR_F and mf < self.best_seen - 1e-14:
            self.best_seen = mf
            on_candidate(psi, phi, tag)

    def values(self, phi, tag="val"):
        psi = self.psi(phi)
        f, _ = self.fvec(psi)
        self.check(f, psi, phi, tag)
        return f, psi

    def smooth(self, phi, beta, tag="smooth"):
        psi = self.psi(phi)
        f, RM = self.fvec(psi, rm=True)
        self.check(f, psi, phi, tag)
        m = f.max()
        w = np.exp(beta * (f - m)); s = w.sum()
        F = m + math.log(s) / beta
        w /= s
        g = 4.0 * (256.0 * (w @ RM) - (w @ (1.0 + f)) * psi)
        return F, self.pull(g) / np.linalg.norm(phi), f

    def jac_all(self, phi):
        psi = self.psi(phi)
        f, RM = self.fvec(psi, rm=True)
        G = 4.0 * (256.0 * RM - (1.0 + f)[:, None] * psi[None, :])
        if self.B is not None:
            G = (G.conj() @ self.B).conj()
        return f, G / np.linalg.norm(phi), psi


def c2r(z):
    return np.concatenate([z.real, z.imag])


def r2c(x):
    n = len(x) // 2
    return x[:n] + 1j * x[n:]


def triple_defects(psi):
    T = psi.reshape(SHAPE)
    d = np.empty(56)
    for k, t in enumerate(TRIPLES):
        p = tuple(t) + tuple(i for i in range(8) if i not in t)
        M = T.transpose(p).reshape(64, 1024)
        rho = M @ M.conj().T
        d[k] = 64.0 * np.vdot(rho, rho).real - 1.0
    return d


def is_mk(tset):
    if len(tset) != 8:
        return False
    if any(sum(i in t for t in tset) != 3 for i in range(8)):
        return False
    for a, b in combinations(range(8), 2):
        if sum((a in t and b in t) for t in tset) >= 2:
            return False
    return True


def fingerprint(psi):
    d = triple_defects(psi)
    s = [TRIPLES[k] for k in range(56) if d[k] > 1e-6]
    return d, s, is_mk(s)


class TimeUp(Exception):
    pass


# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--budget-min", type=float, default=42.0)
    ap.add_argument("--smoke", action="store_true")
    args = ap.parse_args()
    S = args.budget_min / 42.0
    DL = {k: v * S for k, v in dict(W=6, P1=16, P2L=32, P2=36, P3=41, FIN=42).items()}
    smoke = args.smoke
    log("H11 start; budget", args.budget_min, "deadlines(min)", DL, "smoke", smoke)
    ctl = STATE["controls"]

    def maybe_summary(force=False):
        if force or time.time() - STATE["last_summary"] > 300:
            STATE["last_summary"] = time.time()
            write_summary()

    # ---------------- build W
    STATE["phase"] = "W"
    u = (math.sqrt(1 + 2 * math.sqrt(3)) - 1) / 2
    psis = nrm(coeffs(V0 + u * V1))
    m = engine_err(psis); ctl["psi_star_engine_max"] = m["max_err"]
    errs = PROB.cut_errors(psis.reshape(SHAPE)); ctl["psi_star_spread"] = float(errs.max() - errs.min())
    try:
        inc = np.load(R / "evo" / "best_state.npy")
        ctl["incumbent_evo_engine_max"] = engine_err(inc.ravel().astype(complex))["max_err"]
    except Exception as e:
        ctl["incumbent_evo_engine_max"] = f"unavailable: {e}"
    PI = (4, 3, 6, 7, 2, 1, 0, 5)
    Dg = np.array([1, 1, -1, -1.0])

    def Tmap(v, inv=False):
        x = v.reshape(SHAPE).transpose(np.argsort(PI) if not inv else PI).copy()
        x = x * Dg[:, None, None, None, None, None, None, None]
        x = x * Dg[None, :, None, None, None, None, None, None]
        return x.ravel()
    t_res = float(np.linalg.norm(Tmap(psis) + 1j * psis))
    conv = "argsort"
    if t_res > 1e-12:
        t_res2 = float(np.linalg.norm(Tmap(psis, inv=True) + 1j * psis))
        log("T control failed with argsort convention", t_res, "inverse:", t_res2)
        conv = "inverse"; t_res = t_res2
        global P
        P = lambda p, v: v.reshape(SHAPE).transpose(p).ravel()  # noqa: E731
    ctl["T_residual"] = t_res; ctl["perm_convention"] = conv
    assert t_res < 1e-12, "T control failed"
    log("controls psi*", ctl)

    mkset = {frozenset(t) for t in MK}
    G = [p for p in permutations(range(8)) if {frozenset(p[i] for i in t) for t in MK} == mkset]
    pi = PI; r = (0, 3, 2, 1, 6, 7, 4, 5)
    D8 = {tuple(range(8))}
    frontier = [tuple(range(8))]
    while frontier:
        nxt = []
        for a in frontier:
            for g in (pi, r):
                b = compose(a, g)
                if b not in D8:
                    D8.add(b); nxt.append(b)
        frontier = nxt
    Gs = set(G)
    ctl["G_order"] = len(G); ctl["D8_order"] = len(D8); ctl["D8_in_G"] = D8 <= Gs
    assert len(G) == 48 and len(D8) == 8 and D8 <= Gs
    cosets, seen = [], set()
    for s in sorted(G):
        if s in seen:
            continue
        cs = {compose(s, d) for d in D8}
        seen |= cs
        cosets.append(min(cs))
    reps = sorted(cosets)
    assert len(reps) == 6 and reps[0] == tuple(range(8))
    ctl["coset_reps"] = [list(x) for x in reps]
    log("G", len(G), "reps", reps)

    E = np.stack([encode(np.eye(8)[i]) for i in range(8)], axis=1)
    cols = []
    for s in reps:
        for i in range(8):
            cols.append(P(s, E[:, i]))
        for i in range(8):
            cols.append(P(s, E[:, i].conj()))
    Wm = np.stack(cols, axis=1); del cols
    gram = Wm.conj().T @ Wm
    sv = np.sqrt(np.clip(np.linalg.eigvalsh(gram), 0, None))[::-1]
    rank = int((sv > 1e-8 * sv[0]).sum())
    STATE["rank"] = rank; ctl["sv_max"] = float(sv[0]); ctl["sv_min"] = float(sv[-1])
    log("singular values of W (96 cols):", np.round(sv, 10).tolist())
    B, _ = np.linalg.qr(Wm, mode="reduced")
    B = B[:, :rank] if rank < 96 else B
    ctl["BtB_minus_I"] = float(np.abs(B.conj().T @ B - np.eye(B.shape[1])).max())
    ctl["proj_psi_star_res"] = float(np.linalg.norm(B @ (B.conj().T @ psis) - psis))
    log("rank", rank, "BtB-I", ctl["BtB_minus_I"], "||BB^+psi*-psi*||", ctl["proj_psi_star_res"])
    assert ctl["BtB_minus_I"] < 1e-12 and ctl["proj_psi_star_res"] < 1e-12
    ev = Evaluator(B)
    blocks = [B.conj().T @ Wm[:, 8 * k:8 * k + 8] for k in range(12)]  # orthonormal 8-blocks in phi coords
    del Wm
    BH = lambda v: (v.conj() @ B).conj()  # noqa: E731
    rec_img = []
    for s in reps:
        rec_img.append(BH(P(s, psis)))
        rec_img.append(BH(P(s, psis.conj())))
    REC = np.stack(rec_img, axis=1)  # 96x12, unit columns
    psi0 = nrm(coeffs(V0)); psiinf = nrm(coeffs(V1))
    e0 = PROB.cut_errors(psi0.reshape(SHAPE)); ei = PROB.cut_errors(psiinf.reshape(SHAPE))
    ctl["psi0_flat_cuts"] = int((e0 < 1e-10).sum()); ctl["psiinf_flat_cuts"] = int((ei < 1e-10).sum())

    # evaluator cross-check vs engine at 3 points + finite-difference gradient check
    rng = np.random.default_rng(20261220)
    xc = 0.0
    for k in range(3):
        phi = rng.normal(size=B.shape[1]) + 1j * rng.normal(size=B.shape[1])
        if k == 0:
            phi = BH(psis) + 0.3 * phi / np.linalg.norm(phi)
        f, psi = ev.values(phi)
        xc = max(xc, float(np.abs(np.sqrt(np.clip(f, 0, None)) - PROB.cut_errors(psi.reshape(SHAPE))).max()))
    ctl["evaluator_vs_engine"] = xc
    assert xc < 1e-12, xc
    phi = rng.normal(size=B.shape[1]) + 1j * rng.normal(size=B.shape[1])
    tt = time.time(); F, g, _ = ev.smooth(phi, 30.0); ctl["sec_per_value_grad"] = time.time() - tt
    tt = time.time(); ev.values(phi); ctl["sec_per_value"] = time.time() - tt
    dx = rng.normal(size=2 * B.shape[1]); h = 1e-6
    Fp = ev.smooth(r2c(c2r(phi) + h * dx), 30.0)[0]; Fm = ev.smooth(r2c(c2r(phi) - h * dx), 30.0)[0]
    ctl["fd_grad_relerr"] = float(abs((Fp - Fm) / (2 * h) - c2r(g) @ dx) / max(1e-12, abs(c2r(g) @ dx)))
    assert ctl["fd_grad_relerr"] < 1e-5
    fd, fs, mk = fingerprint(psis)
    ctl["psi_star_fingerprint_mk"] = mk; ctl["psi_star_fingerprint"] = [list(t) for t in fs]
    assert mk and sorted(fs) == sorted(MK)
    log("controls", json.dumps(ctl, default=str))
    maybe_summary(force=True)

    # ---------------- phase 1: seeds
    STATE["phase"] = "P1"
    f, _ = ev.values(BH(psis), tag="ctl_a")
    ctl["phase1a_max_err"] = float(np.sqrt(f.max()))
    assert abs(ctl["phase1a_max_err"] - C_REC) < 1e-12
    seeds = []
    nseed = [0]

    def score(phi, kind, meta):
        if now() > DL["P1"]:
            raise TimeUp
        f, psi = ev.values(phi, tag="seed")
        e = np.sqrt(np.clip(f, 0, None))
        phin = phi / np.linalg.norm(phi)
        ov = np.abs(REC.conj().T @ phin)
        rec = {"kind": kind, "meta": meta, "max": float(e.max()), "mean": float(e.mean()),
               "maxov": float(ov.max())}
        jlog(PROG, {"type": "seed", **rec})
        nseed[0] += 1
        if ov.max() <= 0.97 and kind != "random":
            seeds.append((float(e.max()), np.sort(e), phin, kind, meta))
        maybe_summary()
        return e

    W4 = [1, 1j, -1, -1j]
    cap = 16 if smoke else None
    rnd = []
    try:
        for ri in range(1, 6):
            for w in W4:
                score(REC[:, 0] + w * REC[:, 2 * ri], "pair_plain", [ri, str(w)])
                score(REC[:, 0] + w * REC[:, 2 * ri + 1], "pair_conj", [ri, str(w)])
        img0 = [(BH(P(s, psi0)), BH(P(s, psi0.conj()))) for s in reps]
        imgi = [(BH(P(s, psiinf)), BH(P(s, psiinf.conj()))) for s in reps]
        cnt = 0
        for a, b in product(range(6), range(6)):
            for cj in (0, 1):
                for w, rho in product(W4, (0.5, 1.0, 2.0)):
                    if cap and cnt >= cap:
                        break
                    score(img0[a][cj] + w * rho * imgi[b][cj], "colour", [a, b, cj, str(w), rho]); cnt += 1
        for k in range(20):
            phi = nrm(rng.normal(size=B.shape[1]) + 1j * rng.normal(size=B.shape[1]))
            e = score(phi, "random", [k]); rnd.append((e.max(), phi))
        for variant in ("plain", "conj", "alt"):
            for k, ws in enumerate(product(W4, repeat=5)):
                if cap and k >= cap:
                    break
                ws = (1,) + ws
                if variant == "plain":
                    idx = [2 * j for j in range(6)]
                elif variant == "conj":
                    idx = [2 * j + 1 for j in range(6)]
                else:
                    idx = [2 * j + (j % 2) for j in range(6)]
                phi = sum(w * REC[:, i] for w, i in zip(ws, idx))
                score(phi, "six_" + variant, [str(w) for w in ws])
    except TimeUp:
        log("phase 1 deadline reached")
    log("phase 1 scored", nseed[0], "kept-candidates", len(seeds))
    # (e) blind calibration
    if rnd:
        rnd.sort(key=lambda t: t[0])
        tcal = min(now() + 0.75 * S, DL["P1"] + 0.5 * S)
        bm, bphi = descend(ev, rnd[0][1], (30.0, 300.0, 3000.0), 50, tcal * 60 + T0 - T0, "calib")
        STATE["calib"] = {"start": float(rnd[0][0]), "end": float(bm)}
        log("blind calibration", STATE["calib"])
    seeds.sort(key=lambda t: t[0])
    top = []
    for s in seeds:
        if any(np.abs(s[1] - t[1]).max() < 1e-6 or abs(np.vdot(s[2], t[2])) > 0.99 for t in top):
            continue
        top.append(s)
        if len(top) >= (6 if smoke else 40):
            break
    log("top seeds", [(round(t[0], 6), t[3]) for t in top])
    maybe_summary(force=True)

    # ---------------- phase 2: in-span descent
    STATE["phase"] = "P2"

    def endpoint(phi, src, evx, stage, extra_blocks=None):
        phi = phi / np.linalg.norm(phi)
        psi = evx.psi(phi)
        f, _ = evx.fvec(psi)
        e = np.sqrt(np.clip(f, 0, None))
        mx = float(e.max())
        if evx.B is not None and evx.B.shape[1] == REC.shape[0]:
            ov = np.abs(REC.conj().T @ phi); wts = [float(np.linalg.norm(b.conj().T @ phi) ** 2) for b in blocks]
        else:
            ov = np.array([abs(np.vdot(P(s, x), psi)) for s in reps for x in (psis, psis.conj())]); wts = None
        fd, fs, mk = fingerprint(psi)
        record = bool(ov.max() > 0.97 or (abs(mx - C_REC) < 1e-6 and (e > mx - 1e-6).sum() == 35))
        rec = {"src": src, "stage": stage, "max": mx, "mean": float(e.mean()),
               "n_active": int((e > mx - 1e-6).sum()), "overlaps": np.round(ov, 6).tolist(),
               "block_weights": wts, "defect_triples": [list(t) for t in fs], "mk": mk, "record_image": record}
        jlog(PROG, {"type": "endpoint", **rec}); jlog(ENDP, rec)
        ep = {**rec, "phi": phi, "psi": psi, "space": "W" if evx.B is B else stage}
        STATE["endpoints"].append(ep)
        if not record and (STATE["best_nonrecord"] is None or mx < STATE["best_nonrecord"]["max"]):
            STATE["best_nonrecord"] = {k: v for k, v in rec.items() if k not in ("overlaps",)}
        if mx < 0.50 and not mk:
            # keep the 5 best non-MK states (spec: up to 5)
            cen = STATE["census"]
            n = None
            if len(cen) < 5:
                n = len(cen) + 1
            else:
                worst = max(cen, key=lambda c_: c_["engine"]["max_err"])
                if mx < worst["engine"]["max_err"] - 1e-9:
                    n = worst["n"]; cen.remove(worst)
            if n is not None:
                m = engine_err(psi)
                atomic_save(TD / f"census_{n}.npy", nrm(psi).astype(np.complex128))
                cen.append({"n": n, "engine": m, "triples": rec["defect_triples"], "record_image": record})
                log("census saved", n, m)
        log("endpoint", src, stage, "max", mx, "active", rec["n_active"], "mk", mk, "record", record)
        maybe_summary()
        return ep

    def run_phase2(evx, starts, t_end, tag):
        eps = []
        for k, (phi0, src) in enumerate(starts):
            left = t_end - now()
            if left <= 0.02 * S:
                log(tag, "time up before seed", k); break
            per = left / (len(starts) - k)
            bm, bphi = descend(evx, phi0, (30.0, 300.0, 3000.0), 150, (now() + per) * 60, f"{tag}{k}")
            eps.append(endpoint(bphi, src, evx, tag))
        return eps

    starts = [(t[2], f"{t[3]}:{t[4]}") for t in top]
    eps = run_phase2(ev, starts, DL["P2L"], "lbfgs")
    p2_lbfgs_done = now()
    # SLSQP epigraph polish on best 8
    eps.sort(key=lambda e: e["max"])
    best8 = eps[:8]
    for k, epx in enumerate(best8):
        left = DL["P2"] - now()
        if left <= 0.02 * S:
            break
        phi = slsqp_polish(ev, epx["phi"], (now() + left / (len(best8) - k)) * 60)
        endpoint(phi, epx["src"], ev, "slsqp")
    # optional enlargement
    ram = free_ram_gb()
    log("phase2 lbfgs finished at", p2_lbfgs_done, "free RAM GB", ram)
    if p2_lbfgs_done < 30 * S and ram >= 4 and now() < DL["P2"] - 1 * S:
        extra = []
        for g in G:
            extra.append(P(g, psi0)); extra.append(P(g, psiinf))
        X = np.stack(extra, axis=1); del extra
        X -= B @ (B.conj().T @ X)
        X -= B @ (B.conj().T @ X)
        Q, Rr = np.linalg.qr(X, mode="reduced")
        keep = np.abs(np.diag(Rr)) > 1e-8 * max(1.0, np.abs(np.diag(Rr)).max())
        B2 = np.concatenate([B, Q[:, keep]], axis=1); del X, Q
        log("enlarged W dim", B2.shape[1])
        ev2 = Evaluator(B2); ev2.best_seen = ev.best_seen
        allW = sorted([e for e in STATE["endpoints"] if e["space"] == "W"], key=lambda e: e["max"])[:10]
        st2 = [(np.concatenate([e["phi"], np.zeros(B2.shape[1] - B.shape[1])]), e["src"]) for e in allW]
        run_phase2(ev2, st2, DL["P2"], "enlarged")
        del ev2, B2
    maybe_summary(force=True)

    # ---------------- phase 3: release
    STATE["phase"] = "P3"
    cand = sorted([e for e in STATE["endpoints"] if e["max"] < 0.55 and not e["record_image"] and e["space"] != "full"],
                  key=lambda e: e["max"])
    # deduplicate by max
    uniq = []
    for e in cand:
        if all(abs(e["max"] - u_["max"]) > 1e-7 for u_ in uniq):
            uniq.append(e)
    uniq = uniq[:3]
    if uniq and now() < DL["P3"]:
        evf = Evaluator(None); evf.best_seen = ev.best_seen
        for k, e in enumerate(uniq):
            left = DL["P3"] - now()
            if left <= 0.02 * S:
                break
            psi0_ = e["psi"]
            dur = min(1.0 * S, left / (len(uniq) - k))
            bm, bpsi = descend(evf, psi0_, (300.0, 3000.0), 150, (now() + dur) * 60, f"release{k}")
            epf = endpoint(bpsi, e["src"], evf, "full")
            epf["space"] = "full"
    else:
        log("phase 3 skipped: no non-record W endpoint below 0.55" if not uniq else "phase 3: no time")

    # ---------------- final rescore
    STATE["phase"] = "final"
    for f_ in sorted(TD.glob("*.npy")):
        try:
            a = np.load(f_)
            if a.size == N:
                m = engine_err(a.ravel().astype(complex))
                log("rescore", f_.name, m)
                STATE.setdefault("rescored", {})[f_.name] = m
        except Exception as ex:
            log("rescore failed", f_.name, ex)
    write_summary()
    log("done")


def descend(evx, phi0, betas, maxiter, deadline_epoch_min, tag):
    """Smooth-max L-BFGS; returns (best true max error, best phi). deadline in minutes since T0 *60."""
    deadline = T0 + deadline_epoch_min  # argument is seconds since T0
    x = c2r(phi0 / np.linalg.norm(phi0))
    best = [np.inf, phi0 / np.linalg.norm(phi0)]

    for beta in betas:
        def fun(x):
            if time.time() > deadline:
                raise TimeUp
            phi = r2c(x)
            F, g, f = evx.smooth(phi, beta, tag=tag)
            mf = f.max()
            if mf < best[0]:
                best[0] = mf; best[1] = phi / np.linalg.norm(phi)
            return F, c2r(g)
        try:
            res = minimize(fun, x, jac=True, method="L-BFGS-B",
                           options=dict(maxiter=maxiter, maxcor=20, ftol=1e-15, gtol=1e-11))
            x = res.x / np.linalg.norm(res.x)
        except TimeUp:
            break
    return float(np.sqrt(max(best[0], 0))), best[1]


def slsqp_polish(evx, phi0, deadline_s):
    deadline = T0 + deadline_s
    nv = 2 * len(phi0)
    cache = {}
    best = [np.inf, phi0 / np.linalg.norm(phi0)]

    def get(y):
        key = y.tobytes()
        if key not in cache:
            if time.time() > deadline:
                raise TimeUp
            cache.clear()
            phi = r2c(y[:nv])
            f, G, psi = evx.jac_all(phi)
            evx.check(f, psi, phi, "slsqp")
            if f.max() < best[0]:
                best[0] = f.max(); best[1] = phi / np.linalg.norm(phi)
            cache[key] = (f, np.stack([c2r(g) for g in G]))
        return cache[key]

    def cons_ineq(y):
        return y[-1] - get(y)[0]

    def jac_ineq(y):
        J = np.zeros((35, nv + 1)); J[:, :nv] = -get(y)[1]; J[:, -1] = 1.0
        return J

    y0 = np.concatenate([c2r(phi0 / np.linalg.norm(phi0)), [0.0]])
    y0[-1] = get(y0)[0].max()
    cons = [{"type": "ineq", "fun": cons_ineq, "jac": jac_ineq},
            {"type": "eq", "fun": lambda y: np.array([y[:nv] @ y[:nv] - 1.0]),
             "jac": lambda y: np.concatenate([2 * y[:nv], [0.0]])[None, :]}]
    try:
        minimize(lambda y: y[-1], y0, jac=lambda y: np.eye(nv + 1)[-1], method="SLSQP", constraints=cons,
                 options=dict(maxiter=100, ftol=1e-14))
    except TimeUp:
        pass
    except Exception as ex:
        log("slsqp error", ex)
    return best[1]


def write_summary():
    s = STATE
    hist = {}
    for e in s["endpoints"]:
        b = f"{math.floor(e['max'] * 100) / 100:.2f}"
        hist[b] = hist.get(b, 0) + 1
    lines = [f"# H11 summary ({now():.2f} min, phase {s['phase']})", "",
             f"- rank of W: {s['rank']}",
             f"- controls: `{json.dumps(s['controls'], default=str)}`",
             f"- blind calibration: {s['calib']}",
             f"- endpoints: {len(s['endpoints'])}; histogram of max error (0.01 bins): {dict(sorted(hist.items()))}",
             f"- best endpoint that is not a record image: `{json.dumps(s['best_nonrecord'], default=str)}`",
             f"- hits (engine-verified < c-1e-6): {s['hits']}",
             f"- census (max<0.50, non-MK): {s['census']}",
             f"- rescored files: {s.get('rescored')}", ""]
    tmp = TD / "summary.md.tmp"
    tmp.write_text("\n".join(lines), encoding="utf-8")
    os.replace(tmp, TD / "summary.md")


if __name__ == "__main__":
    try:
        main()
    except Exception as ex:
        import traceback
        log("FATAL", repr(ex)); LOG.write(traceback.format_exc())
        try:
            write_summary()
        except Exception:
            pass
        raise
