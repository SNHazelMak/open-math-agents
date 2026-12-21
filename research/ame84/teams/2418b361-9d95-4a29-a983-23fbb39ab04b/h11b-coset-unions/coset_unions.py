"""H11 (b1ff2c77): non-additive unions of 3 or 4 syndrome cosets of psi*'s [[16,3]] code.

psi = sum_{s in Sigma} t_s E phi_s.  Exact sparse evaluator over Paulis with syndrome in Sigma^Sigma.
Usage (from research/ame84):  python -B teams/<id>/h11b-coset-unions/coset_unions.py [--budget SEC] [--smoke]
"""
import os
import sys
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "4"
import time
import json
import hashlib
import argparse
from itertools import combinations
from pathlib import Path
import numpy as np
import scipy.sparse as sp
from scipy.optimize import minimize

T0 = time.time()
HERE = Path(__file__).resolve().parent
AME = HERE.parents[2]
sys.path.insert(0, str(AME))
sys.path.insert(0, str(AME / "notes" / "aletheia" / "36426e0b-0034-4477-afa5-8711502fdc9b"))
import model  # noqa: E402
os.environ.update({v: "4" for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS")})
from engine.core import Problem  # noqa: E402

C_INC = 2 * np.sqrt(3) - 3
PROB = Problem(8, 4)
CUTS = [c for c in combinations(range(8), 4) if 0 in c]
assert [tuple(c[0]) for c in PROB.cuts] == CUTS
TRIPLES = list(combinations(range(8), 3))
PAR = model.PAR.astype(np.int64)
CLS = model.CLS.astype(np.int64)
PH = model.PH.astype(np.int64)
REPS = np.array(model.REPS, dtype=np.int64)
GA = np.array([g[0] for g in model.GENS], dtype=np.int64)
GB = np.array([g[1] for g in model.GENS], dtype=np.int64)
NG = len(GA)

ap = argparse.ArgumentParser()
ap.add_argument("--budget", type=float, default=2520.0)
ap.add_argument("--smoke", action="store_true")
ap.add_argument("--out", default=str(HERE))
ARGS = ap.parse_args()
OUT = Path(ARGS.out)
OUT.mkdir(parents=True, exist_ok=True)
B = ARGS.budget


def el():
    return time.time() - T0


def log(msg):
    with open(OUT / "run.log", "a") as f:
        f.write(f"[{el():8.1f}s] {msg}\n")


def jl(name, obj):
    with open(OUT / name, "a") as f:
        f.write(json.dumps(obj) + "\n")


def save_npy(path, arr):
    tmp = path.with_name(path.stem + ".tmp.npy")
    np.save(tmp, arr)
    os.replace(tmp, path)


def save_json(path, obj):
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(obj, indent=1))
    os.replace(tmp, path)


def syndrome(a, b):
    a = np.asarray(a, dtype=np.int64)
    b = np.asarray(b, dtype=np.int64)
    s = np.zeros(a.shape, dtype=np.int64)
    for g in range(NG):
        s |= (PAR[a & GB[g]] ^ PAR[b & GA[g]]) << g
    return s


# ---------- coset representatives (dual basis) ----------
def dual_basis():
    units = [(1 << k, 0) for k in range(16)] + [(0, 1 << k) for k in range(16)]
    rows = [(int(syndrome(a, b)), a, b) for a, b in units]
    basis = {}  # pivot bit -> (syn, a, b)
    for s, a, b in rows:
        for piv in sorted(basis, reverse=True):
            if (s >> piv) & 1:
                s2, a2, b2 = basis[piv]
                s, a, b = s ^ s2, a ^ a2, b ^ b2
        if s:
            basis[s.bit_length() - 1] = (s, a, b)
    assert len(basis) == NG
    # reduce to unit syndromes
    piv = sorted(basis)
    for p in piv:
        s, a, b = basis[p]
        for q in piv:
            if q != p and (s >> q) & 1:
                s2, a2, b2 = basis[q]
                s, a, b = s ^ s2, a ^ a2, b ^ b2
        basis[p] = (s, a, b)
    # Repeat until each is a unit vector (back-substitution order).
    for _ in range(NG):
        for p in piv:
            s, a, b = basis[p]
            for q in piv:
                if q != p and (s >> q) & 1:
                    s2, a2, b2 = basis[q]
                    s, a, b = s ^ s2, a ^ a2, b ^ b2
            basis[p] = (s, a, b)
    for p in piv:
        assert basis[p][0] == 1 << p
    TA = np.zeros(1 << NG, dtype=np.int64)
    TB = np.zeros(1 << NG, dtype=np.int64)
    for p in piv:
        bit = (np.arange(1 << NG) >> p) & 1
        TA ^= bit * basis[p][1]
        TB ^= bit * basis[p][2]
    assert np.array_equal(syndrome(TA, TB), np.arange(1 << NG))
    return TA, TB


TA, TB = dual_basis()

# ---------- Pauli tables on the 35 cut sides containing party 0 ----------
LOC = np.arange(16)


def cut_paulis(c):
    a = np.zeros(1, dtype=np.int64)
    b = np.zeros(1, dtype=np.int64)
    for p in c:
        sh = 2 * (7 - p)
        a = (a[:, None] | ((LOC >> 2) << sh)[None, :]).ravel()
        b = (b[:, None] | ((LOC & 3) << sh)[None, :]).ravel()
    return a, b


def support_mask(a, b):
    ab = a | b
    m = np.zeros(ab.shape, dtype=np.int64)
    for p in range(8):
        m |= (((ab >> (2 * (7 - p))) & 3) != 0).astype(np.int64) << p
    return m


TAB_A, TAB_B = [], []
for c in CUTS:
    a, b = cut_paulis(c)
    TAB_A.append(a)
    TAB_B.append(b)
TAB_A = np.array(TAB_A)
TAB_B = np.array(TAB_B)
TAB_S = syndrome(TAB_A, TAB_B)
CUT_MASK = np.array([sum(1 << p for p in c) for c in CUTS])
TRI_MASK = np.array([sum(1 << p for p in t) for t in TRIPLES])
KEYS_ALL = np.unique(((TAB_A << 16) | TAB_B).ravel())
KEYS_ALL = KEYS_ALL[KEYS_ALL != 0]
UA, UB = KEYS_ALL >> 16, KEYS_ALL & 0xFFFF
USUP = support_mask(UA, UB)
USYN = syndrome(UA, UB)
USIZE = np.array([m.bit_count() for m in range(256)])[USUP]
H4 = np.bincount(USYN, minlength=1 << NG)
H3 = np.bincount(USYN[USIZE <= 3], minlength=1 << NG)


# ---------- evaluator ----------
class Sector:
    def __init__(self, sig):
        self.sig = [int(s) for s in sig]
        q = len(self.sig)
        self.q = q
        self.n = n = 8 * q
        D = sorted({s ^ t for s in self.sig for t in self.sig})
        keep = np.isin(USYN, D)
        pa, pb, psyn, psup = UA[keep], UB[keep], USYN[keep], USUP[keep]
        self.pa, self.pb, self.psyn = pa, pb, psyn
        nP = len(pa)
        self.nP = nP
        self.M = ((psup[None, :] & ~CUT_MASK[:, None]) == 0).astype(float)
        self.Mtri = ((psup[None, :] & ~TRI_MASK[:, None]) == 0).astype(float)
        rows, cols, vals, ps = [], [], [], []
        for si, s in enumerate(self.sig):
            for sj, t in enumerate(self.sig):
                sel = np.nonzero(psyn == (s ^ t))[0]
                if len(sel) == 0:
                    continue
                k, ph = self.block(pa[sel], pb[sel], s, t)
                ii = np.broadcast_to(np.arange(8), k.shape)
                ps.append(np.broadcast_to(sel[:, None], k.shape).ravel())
                rows.append((8 * si + k).ravel())
                cols.append((8 * sj + ii).ravel())
                vals.append((1j ** (ph % 4)).ravel())
        ps, rows, cols, vals = map(np.concatenate, (ps, rows, cols, vals))
        self.Q = sp.csr_matrix((vals, (ps, rows * n + cols)), shape=(nP, n * n))
        self.QT = self.Q.T.tocsr()

    @staticmethod
    def block(aP, bP, s, t):
        """Matrix of E^+ t_s^+ P t_t E: entry [k[p,i], i] = i^ph[p,i]."""
        x0 = REPS[None, :]
        y1 = x0 ^ TA[t]
        ph = 2 * PAR[TB[t] & x0] + PH[x0]
        y2 = y1 ^ aP[:, None]
        ph = ph + 2 * PAR[bP[:, None] & y1]
        z = y2 ^ TA[s]
        k = CLS[z]
        assert (k >= 0).all()
        ph = ph - 2 * PAR[TB[s] & z] - PH[z]
        return k, ph

    def g(self, phi):
        return self.Q @ np.kron(phi.conj(), phi)

    def fvals(self, phi):
        N = np.vdot(phi, phi).real
        w = np.abs(self.g(phi)) ** 2
        return self.M @ w / N**2, w, N

    def errors(self, phi):
        return np.sqrt(np.maximum(self.fvals(phi)[0], 0))

    def triples(self, phi):
        _, w, N = self.fvals(phi)
        return self.Mtri @ w / N**2

    def smooth(self, x, T):
        n = self.n
        phi = x[:n] + 1j * x[n:]
        g = self.g(phi)
        w = np.abs(g) ** 2
        N = np.vdot(phi, phi).real
        f = self.M @ w / N**2
        m = f.max()
        e = np.exp(T * (f - m))
        F = m + np.log(e.sum()) / T
        sig = e / e.sum()
        om = self.M.T @ sig
        A = (self.QT @ (om * g.conj())).reshape(n, n)
        d = (A @ phi + A.conj().T @ phi) / N**2 - 2 * (sig @ f) * phi / N
        return F, np.concatenate([2 * d.real, 2 * d.imag])

    def fjac(self, x):
        n = self.n
        phi = x[:n] + 1j * x[n:]
        g = self.g(phi)
        w = np.abs(g) ** 2
        N = np.vdot(phi, phi).real
        f = self.M @ w / N**2
        Acut = (self.QT @ (self.M.T * g.conj()[:, None])).T.reshape(len(CUTS), n, n)
        d = (np.einsum("cij,j->ci", Acut, phi) + np.einsum("cji,j->ci", Acut.conj(), phi)) / N**2 \
            - 2 * f[:, None] * phi[None, :] / N
        return f, np.concatenate([2 * d.real, 2 * d.imag], axis=1)

    def expand(self, phi):
        psi = np.zeros(65536, complex)
        idx = np.arange(65536)
        for si, s in enumerate(self.sig):
            v = model.encode(phi[8 * si:8 * si + 8])
            psi[idx ^ TA[s]] += (-1.0) ** PAR[TB[s] & idx] * v
        return psi


def engine_errors(psi):
    psi = psi.reshape((4,) * 8)
    return PROB.cut_errors(psi / np.linalg.norm(psi))


def eig_errors(psi):
    psi = psi.reshape((4,) * 8) / np.linalg.norm(psi)
    out = []
    for cut in PROB.cuts:
        M = PROB.flatten(psi, cut)
        ev = np.linalg.eigvalsh(M @ M.conj().T)
        out.append(np.sqrt(max(256 * np.sum(ev**2) - 1, 0)))
    return np.array(out)


# ---------- optimisation ----------
def optimise(sec, phi0, tmax=3.0):
    t0 = time.time()
    n = sec.n
    x = np.concatenate([phi0.real, phi0.imag])
    x /= np.linalg.norm(x)
    for T in (50.0, 300.0, 2000.0):
        r = minimize(sec.smooth, x, args=(T,), jac=True, method="L-BFGS-B", options={"maxiter": 120})
        x = r.x / np.linalg.norm(r.x)
        if time.time() - t0 > 0.6 * tmax:
            break
    f, _ = sec.fjac(x)
    z0 = np.concatenate([x, [f.max()]])
    cons = [{"type": "ineq", "fun": lambda z: z[-1] - sec.fjac(z[:-1])[0],
             "jac": lambda z: np.hstack([-sec.fjac(z[:-1])[1], np.ones((len(CUTS), 1))])},
            {"type": "eq", "fun": lambda z: np.array([z[:-1] @ z[:-1] - 1]),
             "jac": lambda z: np.concatenate([2 * z[:-1], [0.0]])[None, :]}]
    try:
        r = minimize(lambda z: z[-1], z0, jac=lambda z: np.r_[np.zeros(2 * n), 1.0], method="SLSQP",
                     constraints=cons, options={"maxiter": 80, "ftol": 1e-13})
        x2 = r.x[:-1]
        if np.isfinite(x2).all() and sec.fvals(x2[:n] + 1j * x2[n:])[0].max() < f.max():
            x = x2 / np.linalg.norm(x2)
    except Exception as e:  # pragma: no cover
        log(f"SLSQP failure {e!r}")
    return x[:n] + 1j * x[n:]


def is_mk(fp):
    if len(fp) != 8:
        return False
    deg = np.zeros(8, int)
    for t in fp:
        for p in t:
            deg[p] += 1
    if not (deg == 3).all():
        return False
    return all(len(set(s) & set(t)) <= 1 for s, t in combinations(fp, 2))


def classify(sec, phi):
    err = sec.errors(phi)
    mx = float(err.max())
    tri = sec.triples(phi)
    fp = [TRIPLES[i] for i in np.nonzero(tri > 1e-8)[0]]
    N = np.vdot(phi, phi).real
    wts = [float(np.vdot(phi[8 * i:8 * i + 8], phi[8 * i:8 * i + 8]).real / N) for i in range(sec.q)]
    # weight in the zero-syndrome block (sig[0] is always 0)
    if wts[0] > 0.999 and abs(mx - C_INC) < 1e-6:
        cl = "record-return"
    elif max(wts) > 0.999 and abs(mx - C_INC) < 1e-6:
        cl = "record-translate"  # one non-zero coset: local-Pauli image of a record-type code state
    elif is_mk(fp):
        cl = "MK-other"
    else:
        cl = "non-MK"
    return mx, err, fp, wts, cl


REC = model.vals()
REC = REC / np.linalg.norm(REC)
V0n = model.V0 / np.linalg.norm(model.V0)
V1n = model.V1 / np.linalg.norm(model.V1)


def crand(rng, k, norm):
    v = rng.normal(size=k) + 1j * rng.normal(size=k)
    return v / np.linalg.norm(v) * norm


def make_start(rng, q, kind):
    if kind.startswith("rec_r"):
        r = float(kind[5:])
        return np.concatenate([REC] + [crand(rng, 8, r) for _ in range(q - 1)])
    if kind == "allrand":
        return np.concatenate([crand(rng, 8, 1.0) for _ in range(q)])
    if kind in ("v0", "v1"):
        return np.concatenate([V0n if kind == "v0" else V1n] + [crand(rng, 8, 1.0) for _ in range(q - 1)])
    raise ValueError(kind)


START_TYPES = ["rec_r0.5", "rec_r1", "rec_r2", "allrand", "v0", "v1"]

# ---------- state ----------
STATE = {"n_endpoints": 0, "n_record": 0, "best_nonrec": None, "best_nonrec_err": 9.0, "hits": 0,
         "stage_counts": {}, "per_sigma": {}, "low": []}
BEST_FILE = OUT / "best_state.npy"


def existing_best():
    if BEST_FILE.exists():
        try:
            return float(engine_errors(np.load(BEST_FILE)).max())
        except Exception:
            return 9.0
    return 9.0


BEST_SAVED = existing_best()


def sigma_key(sig):
    return "-".join(map(str, sig))


def record_endpoint(sec, phi, family, kind, stage, extra=None):
    global BEST_SAVED
    mx, err, fp, wts, cl = classify(sec, phi)
    STATE["n_endpoints"] += 1
    STATE["stage_counts"][stage] = STATE["stage_counts"].get(stage, 0) + 1
    if cl in ("record-return", "record-translate"):
        STATE["n_record"] += 1
        STATE["n_" + cl] = STATE.get("n_" + cl, 0) + 1
    key = sigma_key(sec.sig)
    ps = STATE["per_sigma"].setdefault(key, {"family": family, "best_nonrec": 9.0, "best": 9.0, "n": 0})
    ps["n"] += 1
    ps["best"] = min(ps["best"], mx)
    rec = {"id": STATE["n_endpoints"], "stage": stage, "family": family, "sigma": sec.sig, "start": kind,
           "max_err": mx, "top5": sorted(map(float, err), reverse=True)[:5], "class": cl,
           "fingerprint": ["".join(map(str, t)) for t in fp], "weights": wts, "max_block_w": max(wts), "wall": round(el(), 2)}
    if extra:
        rec.update(extra)
    jl("progress.jsonl", {k: rec[k] for k in rec if k != "weights"})
    jl("endpoints.jsonl", rec)
    if max(wts) < 0.99 and mx < STATE.get("best_mixed_err", 9.0):
        STATE["best_mixed_err"] = mx
        psi = sec.expand(phi)
        save_npy(OUT / "best_mixed.npy", (psi / np.linalg.norm(psi)).reshape((4,) * 8))
        save_json(OUT / "best_mixed.json", {"max_err": mx, "sigma": sec.sig, "weights": wts, "class": cl,
                                           "start": kind, "family": family, "fingerprint": rec["fingerprint"],
                                           "phi_re": list(map(float, phi.real)), "phi_im": list(map(float, phi.imag))})
        log(f"new best mixed (max block weight < 0.99) {mx:.9f} {cl} sigma={sec.sig} w={[round(w, 3) for w in wts]}")
    if cl not in ("record-return", "record-translate"):
        ps["best_nonrec"] = min(ps["best_nonrec"], mx)
        if mx < STATE["best_nonrec_err"]:
            STATE["best_nonrec_err"] = mx
            psi = sec.expand(phi)
            psi = psi / np.linalg.norm(psi)
            e_eng = engine_errors(psi)
            save_npy(OUT / "best_nonrecord.npy", psi.reshape((4,) * 8))
            save_json(OUT / "best_nonrecord.json", {
                "max_err_evaluator": mx, "max_err_engine": float(e_eng.max()), "errors_engine": list(map(float, e_eng)),
                "sha256": hashlib.sha256((OUT / "best_nonrecord.npy").read_bytes()).hexdigest(), "class": cl,
                "fingerprint": rec["fingerprint"], "sigma": sec.sig, "start": kind, "family": family,
                "TA": [int(TA[s]) for s in sec.sig], "TB": [int(TB[s]) for s in sec.sig],
                "phi_re": list(map(float, phi.real)), "phi_im": list(map(float, phi.imag))})
            log(f"new best non-record {mx:.9f} (engine {e_eng.max():.9f}) {cl} sigma={sec.sig} {kind}")
    if mx < 0.50:
        STATE["low"].append((mx, sec.sig, phi.copy(), cl, family, kind))
        STATE["n_lt050"] = STATE.get("n_lt050", 0) + 1
    if mx < C_INC - 1e-6:
        check_hit(sec, phi, mx, family, kind)
    return mx, cl


def check_hit(sec, phi, mx, family, kind):
    global BEST_SAVED
    psi = sec.expand(phi)
    psi = psi / np.linalg.norm(psi)
    e1 = engine_errors(psi)
    e2 = eig_errors(psi)
    log(f"candidate below incumbent: evaluator {mx:.12f} engine {e1.max():.12f} eig {e2.max():.12f}")
    if max(e1.max(), e2.max()) < C_INC - 1e-6:
        STATE["hits"] += 1
        k = STATE["hits"]
        save_npy(OUT / f"below_incumbent_{k}.npy", psi.reshape((4,) * 8))
        info = {"engine_errors": list(map(float, e1)), "eig_errors": list(map(float, e2)), "sigma": sec.sig,
                "TA": [int(TA[s]) for s in sec.sig], "TB": [int(TB[s]) for s in sec.sig], "family": family,
                "start": kind, "phi_re": list(map(float, phi.real)), "phi_im": list(map(float, phi.imag)),
                "rebuild": "Sector(sigma).expand(phi_re + 1j*phi_im) in coset_unions.py"}
        save_json(OUT / f"below_incumbent_{k}.json", info)
        if e1.max() < BEST_SAVED:
            BEST_SAVED = float(e1.max())
            save_npy(BEST_FILE, psi.reshape((4,) * 8))
            save_json(OUT / "best.json", {"max_err": BEST_SAVED, "errors": list(map(float, e1)),
                                         "sha256": hashlib.sha256(BEST_FILE.read_bytes()).hexdigest(), **info})
        tag = " numerical AME candidate" if e1.max() < 1e-9 else ""
        with open(OUT / "HIT.md", "a") as f:
            f.write(f"- below_incumbent_{k}: engine max {e1.max():.12f}, eig max {e2.max():.12f}, "
                    f"sigma {sec.sig}, {family}, start {kind}.{tag}\n")


LAST_CK = [time.time()]


def checkpoint(force=False):
    if not force and time.time() - LAST_CK[0] < 110:
        return
    LAST_CK[0] = time.time()
    st = {k: v for k, v in STATE.items() if k not in ("low", "best_nonrec")}
    st["n_low"] = len(STATE["low"])
    st["elapsed"] = el()
    save_json(OUT / "status.json", st)


def run_sigma(sec, family, kinds, stage, rng, deadline):
    out = []
    for kind in kinds:
        if el() > deadline:
            break
        phi = optimise(sec, make_start(rng, sec.q, kind))
        out.append(record_endpoint(sec, phi, family, kind, stage))
        checkpoint()
    return out


# ---------- controls ----------
def controls(rng):
    res = {}
    u = (np.sqrt(1 + 2 * np.sqrt(3)) - 1) / 2
    phi = (model.V0 + u * model.V1).astype(complex)
    res["vals_parallel"] = float(abs(abs(np.vdot(phi, model.vals())) / np.linalg.norm(phi) / np.linalg.norm(model.vals()) - 1))
    s0 = Sector([0])
    e_ev = s0.errors(phi)
    e_en = engine_errors(s0.expand(phi))
    res["record_eval_minus_c"] = float(abs(e_ev.max() - C_INC))
    res["record_engine_minus_c"] = float(abs(e_en.max() - C_INC))
    res["record_eval_vs_engine"] = float(np.abs(e_ev - e_en).max())
    worst = 0.0
    iso = 0.0
    for q in (1, 2, 3, 4):
        for _ in range(3):
            sig = [0] + list(rng.choice(np.arange(1, 1 << NG), q - 1, replace=False))
            sec = Sector(sig)
            ph = rng.normal(size=8 * q) + 1j * rng.normal(size=8 * q)
            psi = sec.expand(ph)
            iso = max(iso, abs(np.linalg.norm(psi) - np.linalg.norm(ph)))
            worst = max(worst, float(np.abs(sec.errors(ph) - engine_errors(psi)).max()))
    res["random_eval_vs_engine"] = worst
    res["isometry"] = float(iso)
    sec = Sector([0, 5, 77])
    x = rng.normal(size=48)
    F, gr = sec.smooth(x, 50.0)
    dx = rng.normal(size=48) * 1e-6
    res["grad_rel"] = float(abs((sec.smooth(x + dx, 50.0)[0] - sec.smooth(x - dx, 50.0)[0]) / 2 - gr @ dx) / abs(gr @ dx))
    f, J = sec.fjac(x)
    res["jac_rel"] = float(np.abs((sec.fjac(x + dx)[0] - sec.fjac(x - dx)[0]) / 2 - J @ dx).max() / np.abs(J @ dx).max())
    ok = (res["vals_parallel"] < 1e-12 and res["record_eval_minus_c"] < 1e-12 and res["record_engine_minus_c"] < 1e-12
          and res["random_eval_vs_engine"] < 1e-12 and res["isometry"] < 1e-10 and res["grad_rel"] < 1e-5
          and res["jac_rel"] < 1e-5)
    res["pass"] = bool(ok)
    return res


# ---------- stage 1 ----------
def residuals():
    sec = Sector([0])
    phi = REC
    g = sec.g(phi)
    sel = (np.abs(g) > 1e-9) & (sec.psyn == 0)
    return sec.pa[sel], sec.pb[sel]


def anti(ra, rb, ta, tb):
    return PAR[ra & tb] ^ PAR[rb & ta]


def rank_pairs(K):
    ra, rb = residuals()
    order = np.lexsort((H4[1:], H3[1:])) + 1
    pool = order[:K]
    i, j = np.triu_indices(K, 1)
    a, b = pool[i], pool[j]
    s3 = H3[a] + H3[b] + H3[a ^ b]
    s2 = H4[a] + H4[b] + H4[a ^ b]
    o = np.lexsort((s2, s3))[:20000]
    a, b, s3, s2 = a[o], b[o], s3[o], s2[o]
    s1 = (anti(ra[None, :], rb[None, :], TA[a][:, None], TB[a][:, None]) |
          anti(ra[None, :], rb[None, :], TA[b][:, None], TB[b][:, None])).sum(1)
    o = np.lexsort((-s1, s2, s3))
    seen, out = set(), []
    for k in o:
        x, y = int(a[k]), int(b[k])
        trio = sorted([(int(H3[z]), int(H4[z])) for z in (x, y, x ^ y)])
        key = (int(s3[k]), int(s2[k]), int(s1[k]), tuple(trio))
        if key in seen:
            continue
        seen.add(key)
        out.append((x, y, key[:3]))
    return out, len(ra)


def rank_c(a, b, n=50):
    ra, rb = residuals()
    c = np.arange(1, 1 << NG)
    c = c[~np.isin(c, [a, b, a ^ b])]
    s3 = H3[c] + H3[c ^ a] + H3[c ^ b]
    s2 = H4[c] + H4[c ^ a] + H4[c ^ b]
    s1 = anti(ra[None, :], rb[None, :], TA[c][:, None], TB[c][:, None]).sum(1)
    o = np.lexsort((-s1, s2, s3))[:n]
    return [int(x) for x in c[o]]


def hist(vals):
    edges = [0, 1e-9, C_INC - 1e-6, C_INC + 1e-6, 0.47, 0.50, 0.55, 0.60, 0.70, 0.80, 10]
    h = np.histogram(vals, bins=edges)[0]
    labels = ["<1e-9", "<c", "=c", "c-0.47", "0.47-0.50", "0.50-0.55", "0.55-0.60", "0.60-0.70", "0.70-0.80", ">0.80"]
    return dict(zip(labels, map(int, h)))


def main():
    rng = np.random.default_rng(20261220)
    log(f"start budget={B} smoke={ARGS.smoke} existing best_state={BEST_SAVED}")
    ctl = controls(rng)
    save_json(OUT / "controls.json", ctl)
    log(f"controls {ctl}")
    if not ctl["pass"]:
        log("CONTROL FAILED; stopping")
        (OUT / "summary.md").write_text(f"# H11 coset unions\n\nControl failed: {ctl}\n")
        return
    # Stage 1
    s3zero = int((H3[1:] == 0).sum())
    log(f"H3 zeros among nonzero syndromes: {s3zero}; H3 min {H3[1:].min()} H4 min {H4[1:].min()}")
    pairs, nres = rank_pairs(400 if ARGS.smoke else 1500)
    log(f"residual Paulis {nres}; ranked pairs {len(pairs)}; top5 {pairs[:5]}")
    top = pairs[:300]
    r11 = np.random.default_rng(11)
    rnd = []
    while len(rnd) < 100:
        a, b = (int(z) for z in r11.integers(1, 1 << NG, 2))
        if a != b:
            rnd.append((a, b, None))
    sched = []
    ti, ri = 0, 0
    while ti < len(top) or ri < len(rnd):
        for _ in range(3):
            if ti < len(top):
                sched.append(("ranked", top[ti]))
                ti += 1
        if ri < len(rnd):
            sched.append(("random", rnd[ri]))
            ri += 1
    save_json(OUT / "stage1.json", {"h3_zero": s3zero, "n_residual": nres, "top300": [p[:2] + (list(p[2]),) for p in top],
                                    "random100": [p[:2] for p in rnd]})
    if ARGS.smoke:
        sched = sched[:4]
    # Stage 2
    d2 = B * (0.10 if ARGS.smoke else 0.52)
    n2 = 0
    for src, (a, b, sc) in sched:
        if el() > d2:
            break
        sec = Sector([0, a, b])
        kinds = ["rec_r0.5", "rec_r1", "rec_r2", "allrand", "v0" if rng.random() < 0.5 else "v1"]
        run_sigma(sec, "3coset-" + src, kinds, "s2", rng, d2)
        n2 += 1
    log(f"stage2 sigmas {n2}")
    # Stage 3a: escalation
    d3a = B * (0.20 if ARGS.smoke else 0.66)
    cand = sorted(((v["best_nonrec"], k) for k, v in STATE["per_sigma"].items() if v["family"].startswith("3coset")))
    best30 = [list(map(int, k.split("-"))) for _, k in cand[:30]]
    for it in range(20):
        for sig in best30:
            if el() > d3a:
                break
            run_sigma(Sector(sig), "3coset-escalated", [START_TYPES[it % 6]], "s3a", rng, d3a)
    # Stage 3b: quartets
    d3b = B * (0.30 if ARGS.smoke else 0.88)
    best10 = best30[:10] if not ARGS.smoke else best30[:2]
    for sig in best10:
        a, b = sig[1], sig[2]
        run_sigma(Sector([0, a, b, a ^ b]), "4coset-affine", ["rec_r1", "rec_r2", "allrand", "v0", "v1"], "s3b", rng, d3b)
    cl = {tuple(sig): rank_c(sig[1], sig[2]) for sig in best10}
    for r in range(50):
        for sig in best10:
            if el() > d3b:
                break
            c = cl[tuple(sig)][r]
            run_sigma(Sector([0, sig[1], sig[2], c]), "4coset-nonaffine", ["rec_r0.5", "rec_r1", "rec_r2", "allrand", "v0" if r % 2 else "v1"], "s3b", rng, d3b)
    checkpoint(True)
    # Stage 4: independent re-scoring
    d4 = B * (0.40 if ARGS.smoke else 0.97)
    rr = [t for t in STATE["low"] if t[3] in ("record-return", "record-translate")]
    low = sorted([t for t in STATE["low"] if t[3] not in ("record-return", "record-translate")], key=lambda t: t[0]) + rr[:5]
    resc = []
    for mx, sig, phi, cls_, fam, kind in low:
        if el() > d4:
            break
        psi = Sector(sig).expand(phi)
        e1, e2 = engine_errors(psi), eig_errors(psi)
        resc.append({"sigma": sig, "evaluator": mx, "engine": float(e1.max()), "eig": float(e2.max()), "class": cls_,
                     "family": fam, "start": kind})
        jl("rescore.jsonl", resc[-1])
    # distinct non-MK below 0.50
    log(f"stage4 rescored {len(resc)}")
    nonmk = [r for r in resc if r["class"] == "non-MK"]
    distinct = sorted({round(r["engine"], 8) for r in nonmk})
    eps = [json.loads(l) for l in open(OUT / "endpoints.jsonl")] if (OUT / "endpoints.jsonl").exists() else []
    fams = sorted({e["family"] for e in eps})
    starts = sorted({e["start"] for e in eps})
    lines = ["# H11 (b1ff2c77) coset unions: summary", "", f"Elapsed {el():.0f}s, smoke={ARGS.smoke}.", "",
             "## Controls", "```", json.dumps(ctl, indent=1), "```", "",
             f"Stage 1: residual Paulis {nres}; syndromes with H3=0: {s3zero}; ranked pairs {len(pairs)}.",
             f"Stage counts: {STATE['stage_counts']}; Sigma evaluated: {len(STATE['per_sigma'])}.",
             f"Record-returns: {STATE['n_record']} of {STATE['n_endpoints']} endpoints.",
             f"Endpoints < 0.50 rescored: {len(resc)} (max |evaluator-engine| "
             f"{max([abs(r['evaluator'] - r['engine']) for r in resc], default=0):.2e}); distinct non-MK engine values: {distinct[:20]}",
             f"Record classes: return {STATE.get('n_record-return', 0)}, translate {STATE.get('n_record-translate', 0)}; "
             f"endpoints < 0.50 total {STATE.get('n_lt050', 0)}; best mixed (max block weight < 0.99): {STATE.get('best_mixed_err', 'none')}.",
             f"Endpoints with max block weight < 0.99: {sum(1 for e in eps if e['max_block_w'] < 0.99)}; floor histogram {hist([e['max_err'] for e in eps if e['max_block_w'] < 0.99])}.",
             f"Hits below c - 1e-6: {STATE['hits']}.", "", "## Floor histograms (max error)", ""]
    for fam in fams:
        lines.append(f"- {fam}: {hist([e['max_err'] for e in eps if e['family'] == fam])}")
    for s in starts:
        lines.append(f"- start {s}: {hist([e['max_err'] for e in eps if e['start'] == s])}")
    lines += ["", "## Best per class", ""]
    for c_ in ("record-return", "record-translate", "MK-other", "non-MK"):
        sub = [e for e in eps if e["class"] == c_]
        if sub:
            e = min(sub, key=lambda e: e["max_err"])
            lines.append(f"- {c_}: {e['max_err']:.10f} sigma {e['sigma']} {e['family']} start {e['start']} fp {e['fingerprint']} weights {[round(w, 4) for w in e['weights']]}")
    lines += ["", "Conclusion: finite-search result only (sampled Sigma and starts listed above); "
              + ("an endpoint beat c, see HIT.md." if STATE["hits"] else "no endpoint beat 2*sqrt(3)-3.")]
    (OUT / "summary.md").write_text("\n".join(lines) + "\n")
    checkpoint(True)
    log("done")


if __name__ == "__main__":
    main()
