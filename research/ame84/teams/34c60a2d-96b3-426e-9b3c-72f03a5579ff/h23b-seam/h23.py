"""H23 (cosci b1ff2c77): two Kramers sites and a quaternionic flat cut.

Seed: real 34-flat GF(4) graph G=[[B,C],[C,B]] (old H21 brief). P = Hermitian graph stabilizer with
two-bit X masks (0,0,0,1,0,0,0,1), Z masks (3,1,2,3,3,1,2,3). Constraint PK psi = psi (antiunitary,
squares to -I on each half), protected cut 0123|4567 kept exactly flat by polar retraction.

Usage (run from research/ame84):
  python -B teams/<id>/h23b-seam/h23.py smoke
  python -B teams/<id>/h23b-seam/h23.py run --minutes 43 --seed 23
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, ROOT)
from engine.core import Problem  # noqa: E402

C_REC = 2 * np.sqrt(3) - 3
PROB = Problem(8, 4)
D = 256
CUTS = PROB.cuts
PROT = [i for i, (S, _) in enumerate(CUTS) if S == [0, 1, 2, 3]][0]
BAD = [i for i, (S, _) in enumerate(CUTS) if S == [0, 2, 5, 7]][0]
SEP = [i for i, (S, _) in enumerate(CUTS) if (3 in S) != (7 in S)]
LOGF = os.path.join(HERE, "run_log.txt")
JSONL = os.path.join(HERE, "fingerprints.jsonl")


def log(msg):
    line = time.strftime("%H:%M:%S ") + msg
    with open(LOGF, "a", encoding="utf-8") as f:
        f.write(line + "\n")


# ---------------- GF(4) graph state and P ----------------
_LOG = {1: 0, 2: 1, 3: 2}
_EXP = [1, 2, 3]


def gmul(a, b):
    if a == 0 or b == 0:
        return 0
    return _EXP[(_LOG[a] + _LOG[b]) % 3]


MUL = np.array([[gmul(a, b) for b in range(4)] for a in range(4)])
TR = np.array([0, 0, 1, 1])
B = [[0, 0, 2, 3], [0, 0, 0, 1], [2, 0, 0, 3], [3, 1, 3, 0]]
Cm = [[3, 2, 3, 1], [2, 3, 3, 2], [3, 3, 3, 2], [1, 2, 2, 2]]
G = np.zeros((8, 8), dtype=int)
G[:4, :4] = B
G[4:, 4:] = B
G[:4, 4:] = Cm
G[4:, :4] = Cm
DIG = np.array(np.unravel_index(np.arange(4 ** 8), (4,) * 8)).T  # (65536, 8) C order


def graph_state(Gm):
    acc = np.zeros(4 ** 8, dtype=int)
    for i in range(8):
        for j in range(i + 1, 8):
            if Gm[i, j]:
                acc ^= MUL[Gm[i, j], MUL[DIG[:, i], DIG[:, j]]]
    return ((-1.0) ** TR[acc]).reshape((4,) * 8).astype(complex) / 256.0


XM = np.array([0, 0, 0, 1, 0, 0, 0, 1])
ZM = np.array([3, 1, 2, 3, 3, 1, 2, 3])


def popc(v):
    return (v & 1) + ((v >> 1) & 1)


# P|x> = (-1)^{z.x} |x xor a>  (Z first, then X), binary dot product on two-bit digits
_sgn = (-1.0) ** (popc(DIG & ZM).sum(axis=1) % 2)
_tgt = np.ravel_multi_index(tuple((DIG ^ XM).T), (4,) * 8)


def applyP(psi):
    out = np.empty(4 ** 8, dtype=psi.dtype)
    out[_tgt] = _sgn * psi.ravel()
    return out.reshape(psi.shape)


def PK(psi):
    return applyP(psi.conj())


def sym(psi):
    return 0.5 * (psi + PK(psi))


# ---------------- cuts, errors, gradients ----------------
PERMS = [S + Sc for S, Sc in CUTS]
INV = [np.argsort(p) for p in PERMS]
EYE = np.eye(D, dtype=np.float32)
CDT = np.complex64  # descent precision; every saved/fingerprinted state is re-scored in complex128


def errs_and_grad(psi, t=None, want_grad=True):
    """Cut errors e_c (psi assumed normalised) and gradient of t*log sum exp(e_c/t) wrt conj(psi)."""
    e = np.empty(35)
    AMs = []
    for i, p in enumerate(PERMS):
        M = psi.transpose(p).reshape(D, D)
        A = D * (M @ M.conj().T) - EYE
        e[i] = np.linalg.norm(A) / 16.0
        if want_grad:
            AMs.append((A, M))
    if not want_grad:
        return e, None
    w = np.exp((e - e.max()) / t)
    w /= w.sum()
    g = np.zeros_like(psi)
    for i, (A, M) in enumerate(AMs):
        if w[i] < 1e-12 or e[i] < 1e-14:
            continue
        # d(e^2)/dconj(M) = 2 A M ; de = d(e^2)/(2e)
        gm = float(w[i] / e[i]) * (A @ M)
        g += gm.reshape((4,) * 8).transpose(INV[i])
    return e, g


def polar_prot(psi):
    """Polar factor of the protected-cut matrix; Newton-Schulz near unitarity (equivariant under PK), else SVD."""
    X = 16.0 * psi.reshape(D, D) / (np.linalg.norm(psi) or 1.0)
    I = np.eye(D, dtype=X.dtype)
    tol = 1e-5 if X.dtype == np.complex64 else 1e-12
    R = X.conj().T @ X - I
    if np.linalg.norm(R) < 0.5:
        for _ in range(12):
            if np.linalg.norm(R) < tol:
                return (X / 16.0).reshape((4,) * 8)
            X = X @ (I - 0.5 * R)
            R = X.conj().T @ X - I
    M = psi.reshape(D, D)
    U, _, Vh = np.linalg.svd(M)
    return ((U @ Vh) / 16.0).reshape((4,) * 8)


def retract(psi, constrained):
    if constrained:
        return polar_prot(sym(psi))
    return psi / np.linalg.norm(psi)


def descend(psi, constrained, seconds, t0=0.03, tag="", on_best=None):
    """Smooth-max descent with adaptive step; temperature annealed on stalls. Returns best (err, psi)."""
    psi = retract(psi.astype(CDT), constrained)
    t = t0
    eta = 0.05
    e, g = errs_and_grad(psi, t)
    F = t * np.log(np.exp((e - e.max()) / t).sum()) + e.max()
    best = (e.max(), psi.copy(), e.copy())
    stall = 0
    end = time.time() + seconds
    it = 0
    last_log = time.time()
    while time.time() < end:
        it += 1
        if constrained:
            g = sym(g)
        cand = retract(psi - eta * g, constrained)
        e2, g2 = errs_and_grad(cand, t)
        F2 = t * np.log(np.exp((e2 - e2.max()) / t).sum()) + e2.max()
        if F2 < F:
            psi, e, g, F = cand, e2, g2, F2
            eta = min(eta * 1.5, 20.0)
            if e.max() < best[0] - 1e-9:
                best = (e.max(), psi.copy(), e.copy())
                stall = 0
                if on_best:
                    on_best(best[0], psi, constrained)
            else:
                stall += 1
        else:
            eta *= 0.5
            stall += 1
        if eta < 1e-7 or stall > 60:
            if t > 2e-4:
                t *= 0.5
                eta = max(eta, 1e-3)
                stall = 0
                e, g = errs_and_grad(psi, t)
                F = t * np.log(np.exp((e - e.max()) / t).sum()) + e.max()
            else:
                break
        if time.time() - last_log > 30:
            last_log = time.time()
            log(f"  [{tag}] it={it} max={e.max():.6f} best={best[0]:.6f} t={t:.2e} eta={eta:.1e}")
    log(f"  [{tag}] done it={it} best={best[0]:.8f} t={t:.1e}")
    return best


# ---------------- diagnostics ----------------
def fingerprint(psi):
    psi = psi / np.linalg.norm(psi)
    e, _ = errs_and_grad(psi, want_grad=False)
    kr = np.linalg.norm(PK(psi) - psi)
    pair = []
    for i in SEP:
        M = psi.transpose(PERMS[i]).reshape(D, D)
        s = np.sort(np.linalg.svd(M, compute_uv=False) ** 2)
        pair.append(float(np.abs(s[0::2] - s[1::2]).max()))
    sb = np.linalg.svd(psi.transpose(PERMS[BAD]).reshape(D, D), compute_uv=False)
    rk = int((sb > 1e-6 * sb[0]).sum())
    es = np.sort(np.round(e, 5))
    return {
        "max_err": float(e.max()),
        "engine_max_err": PROB.metrics(psi)["max_err"],
        "prot_err": float(e[PROT]),
        "bad_err": float(e[BAD]),
        "bad_rank": rk,
        "kramers_resid": float(kr),
        "max_pair_gap_sep20": float(max(pair)),
        "n_flat_1e-8": int((e < 1e-8).sum()),
        "n_at_max_1e-4": int((e > e.max() - 1e-4).sum()),
        "min_err": float(e.min()),
        "sorted_errs": [float(x) for x in es],
        "fp_hash": hashlib.sha1(np.round(es, 4).tobytes()).hexdigest()[:12],
    }


def kramers_phases(rng):
    """Diagonal symplectic phase on half A (sites 0-3) or B: e^{+i th} on |a>, e^{-i th} on partner a^(site3/7 bit1)."""
    th = np.zeros(D)
    seen = np.zeros(D, bool)
    while True:
        for a in range(D):
            if seen[a]:
                continue
            b = a ^ 1  # last site of the half carries X mask 1 (low bit of its digit)
            k = rng.integers(0, 10)
            sa = 1.0 if (a & 1) == 0 else -1.0
            th[a] = sa * k * np.pi / 5
            th[b] = -th[a]
            seen[a] = seen[b] = True
        if np.ptp(np.mod(th, 2 * np.pi)) > 0:
            return np.exp(1j * th)
        seen[:] = False


def apply_kramers_phase(psi, rng):
    dA = kramers_phases(rng)
    dB = kramers_phases(rng)
    M = psi.reshape(D, D)
    return (dA[:, None] * M * dB[None, :]).reshape((4,) * 8)


def seeds():
    g = graph_state(G)
    s = np.vdot(g.ravel(), applyP(g).ravel()).real
    psi1 = g if s > 0 else 1j * g
    psi2 = psi1.transpose([0, 5, 2, 3, 4, 1, 6, 7]).copy()
    U1 = psi1.reshape(D, D)
    U2 = psi2.reshape(D, D)
    b12 = polar_prot(((U1 + 2 * U2) / 3).reshape((4,) * 8))
    b21 = polar_prot(((2 * U1 + U2) / 3).reshape((4,) * 8))
    return {"seed": psi1, "swap15": psi2, "blend12": b12, "blend21": b21}, s


# ---------------- saving ----------------
class Saver:
    def __init__(self):
        self.best = np.inf
        self.last = 0.0

    def __call__(self, err, psi, constrained=False, tag="", force=False):
        psi = retract(psi.astype(np.complex128), constrained)
        if err < self.best - 1e-6 and (force or time.time() - self.last > 20 or err < C_REC):
            self.last = time.time()
            sc = PROB.metrics(psi)["max_err"]
            if sc < self.best - 1e-12:
                self.best = sc
                tmp = os.path.join(HERE, "best_state.tmp.npy")
                np.save(tmp, psi.astype(np.complex128))
                os.replace(tmp, os.path.join(HERE, "best_state.npy"))
                log(f"SAVED best_state.npy engine max_err={sc:.10f} {tag}" + ("  ** BELOW RECORD **" if sc < C_REC - 1e-6 else ""))


def write_fp(tag, psi, extra=None):
    fp = fingerprint(psi.astype(np.complex128))
    fp["tag"] = tag
    if extra:
        fp.update(extra)
    with open(JSONL, "a", encoding="utf-8") as f:
        f.write(json.dumps(fp) + "\n")
    log(f"FP {tag}: max={fp['max_err']:.6f} engine={fp['engine_max_err']:.6f} prot={fp['prot_err']:.1e} "
        f"bad={fp['bad_err']:.4f} rank={fp['bad_rank']} kr={fp['kramers_resid']:.1e} pair={fp['max_pair_gap_sep20']:.1e} "
        f"flat={fp['n_flat_1e-8']} atmax={fp['n_at_max_1e-4']} hash={fp['fp_hash']}")
    return fp


# ---------------- modes ----------------
def smoke():
    t0 = time.time()
    log("=== SMOKE ===")
    inc = np.load(os.path.join(ROOT, "evo", "best_state.npy"))
    m = PROB.metrics(inc)["max_err"]
    e, _ = errs_and_grad(inc / np.linalg.norm(inc), want_grad=False)
    log(f"control incumbent engine={m:.13f} mine={e.max():.13f} ok={abs(m - 0.4641016151377557) < 1e-9 and abs(e.max() - m) < 1e-9}")
    S, s = seeds()
    log(f"<G|P|G> = {s:.6f} (need +-1)")
    for k, v in S.items():
        write_fp("smoke_" + k, v)
    # finite difference check of gradient (unconstrained, t)
    rng = np.random.default_rng(1)
    psi = PROB.random_state(rng)
    t = 0.05
    e, g = errs_and_grad(psi, t)
    F = lambda x: t * np.log(np.exp(errs_and_grad(x, want_grad=False)[0] / t).sum())
    dv = PROB.random_state(rng)
    h = 1e-6
    fd = (F(psi + h * dv) - F(psi - h * dv)) / (2 * h)
    an = 2 * np.real(np.vdot(g, dv))
    log(f"grad check fd={fd:.8f} analytic={an:.8f}")
    # symmetry preservation of retraction on a random symmetric perturbation
    x = retract(S["blend12"] + 0.05 * PROB.random_state(rng), True)
    log(f"retraction: kramers={np.linalg.norm(PK(x) - x):.1e} prot={errs_and_grad(x, want_grad=False)[0][PROT]:.1e}")
    write_fp("smoke_randsym", x)
    ph = retract(apply_kramers_phase(S["seed"], rng), True)
    write_fp("smoke_phase_seed", ph)
    # cheap new-ingredient check: constrained vs unconstrained from the same blend, 35 s each
    sv = Saver()
    bc = descend(S["blend12"], True, 35, tag="smoke-constrained", on_best=None)
    bu = descend(S["blend12"], False, 35, tag="smoke-free", on_best=None)
    log(f"smoke 35s: constrained={bc[0]:.6f} free={bu[0]:.6f}")
    write_fp("smoke_constrained_blend12", bc[1])
    sv(bc[0], bc[1], True, "smoke", force=True)
    log(f"smoke total {time.time() - t0:.1f}s")


def run(minutes, seed):
    T0 = time.time()
    deadline = T0 + minutes * 60
    rng = np.random.default_rng(seed)
    log(f"=== RUN minutes={minutes} seed={seed} ===")
    saver = Saver()
    S, s = seeds()
    log(f"<G|P|G>={s:.4f}")
    starts = dict(S)
    bases = list(S.keys())
    del starts["seed"], starts["swap15"]  # exact graphs have a rank-16 cut; used via blends and phases
    for j in range(6):
        b = bases[j % 4]
        starts[f"{b}_ph{j}"] = apply_kramers_phase(S[b], rng)
    for k, v in starts.items():
        write_fp("start_" + k, retract(v, True))
    # stage 1: screen every start in the constrained (PK-fixed, protected-flat) manifold
    n = len(starts)
    per = (0.35 * minutes * 60) / n
    res = []
    for k, v in starts.items():
        b = descend(v, True, per, tag="S1 " + k, on_best=lambda a, p, c, k=k: saver(a, p, c, "S1 " + k))
        saver(b[0], b[1], True, "S1 " + k, force=True)
        write_fp("S1_" + k, b[1], {"stage": 1})
        res.append((b[0], k, b[1]))
    res.sort(key=lambda r: r[0])
    log("S1 ranking: " + ", ".join(f"{k}={a:.5f}" for a, k, _ in res))
    hist = np.histogram([r[0] for r in res], bins=[0, 0.4641, 0.5, 0.55, 0.6, 0.65, 0.7, 0.8, 1, 2, 10])
    log(f"S1 floor histogram edges {hist[1].tolist()} counts {hist[0].tolist()}")
    # stage 2: extend top 3 constrained
    top = res[:3]
    rem = deadline - time.time()
    per2 = 0.55 * rem / 3
    ext = []
    for a, k, p in top:
        b = descend(p, True, per2, t0=0.01, tag="S2 " + k, on_best=lambda a, q, c, k=k: saver(a, q, c, "S2 " + k))
        saver(b[0], b[1], True, "S2 " + k, force=True)
        write_fp("S2_" + k, b[1], {"stage": 2})
        ext.append((b[0], k, b[1]))
    ext.sort(key=lambda r: r[0])
    # stage 3: release to the full space
    rem = deadline - time.time() - 30
    per3 = max(rem, 10) / len(ext)
    for a, k, p in ext:
        # PK-invariant objective: plain gradient flow from a PK-fixed point stays PK-fixed, so break it explicitly
        p = p.astype(np.complex128) + 0.01 * PROB.random_state(rng)
        b = descend(p, False, per3, t0=0.005, tag="S3 release " + k, on_best=lambda a, q, c, k=k: saver(a, q, c, "S3 " + k))
        saver(b[0], b[1], False, "S3 " + k, force=True)
        write_fp("S3_release_" + k, b[1], {"stage": 3, "constrained_floor": a})
    log(f"=== END best engine max_err={saver.best:.10f} below_record={saver.best < C_REC - 1e-6} elapsed={time.time() - T0:.0f}s ===")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["smoke", "run"])
    ap.add_argument("--minutes", type=float, default=43.0)
    ap.add_argument("--seed", type=int, default=23)
    a = ap.parse_args()
    if a.mode == "smoke":
        smoke()
    else:
        run(a.minutes, a.seed)
