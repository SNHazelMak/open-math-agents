"""H32 (cosci b1ff2c77): closed cube of eight exact AME(4,4) perfect tensors.

Vertex v = 4x+2y+z carries exterior leg a (= party v) and bond legs b,c,d along the x,y,z cube edges.
T_v(a,b,c,d) = exp(i theta_v[a,b]) / 4 if c = a+b and d = a+omega*b over F4, else 0.
Each of the 12 cube edges is contracted through an independent U(4) matrix U_e (leg of the lower vertex
-> U_e -> leg of the upper vertex). The 8 exterior legs are normalised and scored on all 35 cuts.

Usage: python -B <this script> [--seconds 2580] [--smoke] [--seed 0]
Run from research/ame84. Writes only into this script's folder.
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import sys
import time

import numpy as np
from scipy.linalg import expm, expm_frechet
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, ROOT)
from engine.core import Problem  # noqa: E402

P = Problem(8, 4)
D = 256
TARGET = 2 * np.sqrt(3) - 3
LOG = os.path.join(HERE, "progress.log")

# F4 = {0,1,w,w^2} labelled 0,1,2,3; addition is XOR, mul_w multiplies by the primitive element w.
MUL_W = np.array([0, 2, 3, 1])
EDGES = [(u, u ^ (1 << (2 - k)), k) for u in range(8) for k in range(3) if not (u >> (2 - k)) & 1]
assert len(EDGES) == 12


def log(msg):
    with open(LOG, "a", encoding="utf8") as f:
        f.write(time.strftime("%H:%M:%S ") + msg + "\n")


# ---------------------------------------------------------------- network
SUPPORT = [(a, b, a ^ b, a ^ MUL_W[b]) for a in range(4) for b in range(4)]
SUP_IDX = tuple(np.array(x) for x in zip(*SUPPORT))  # index arrays (a,b,c,d), ordered by (a,b)


def vertex_tensor(theta):
    T = np.zeros((4, 4, 4, 4), complex)
    T[SUP_IDX] = np.exp(1j * theta.reshape(16)) / 4
    return T


def _letters():
    import string
    return string.ascii_letters


def build_einsum():
    L = _letters()
    ext = [L[v] for v in range(8)]
    nxt = 8
    vlegs = [[ext[v], None, None, None] for v in range(8)]
    ulegs = []
    for (u, v, k) in EDGES:
        p, q = L[nxt], L[nxt + 1]
        nxt += 2
        vlegs[u][1 + k] = p
        vlegs[v][1 + k] = q
        ulegs.append(p + q)
    ins = ["".join(x) for x in vlegs] + ulegs
    return ins, "".join(ext)


INS, OUT = build_einsum()


def build_tape():
    """Pairwise contraction order: absorb each bond U into its lower vertex, contract the z=0 and z=1 face
    rings, then join the faces through the four z bonds. Returns [(spec, a, b, out_node)], final letters."""
    legs = {i: INS[i] for i in range(20)}
    holder = {v: v for v in range(8)}
    tape = []
    nxt = [20]

    def merge(a, b):
        rest = "".join(legs[n] for n in legs if n not in (a, b)) + OUT
        out = "".join(dict.fromkeys(c for c in legs[a] + legs[b] if c in rest))
        tape.append((legs[a] + "," + legs[b] + "->" + out, a, b, nxt[0]))
        legs[nxt[0]] = out
        del legs[a], legs[b]
        nxt[0] += 1
        return nxt[0] - 1

    for e, (u, v, k) in enumerate(EDGES):
        holder[u] = merge(holder[u], 8 + e)
    faces = []
    for ring in ([0, 2, 6, 4], [1, 3, 7, 5]):
        n = holder[ring[0]]
        for v in ring[1:]:
            n = merge(n, holder[v])
        faces.append(n)
    final = merge(faces[0], faces[1])
    return tape, legs[final]


TAPE, FINAL = build_tape()
FINAL_PERM = [FINAL.index(c) for c in OUT]


def _forward(tensors):
    vals = dict(enumerate(tensors))
    for spec, a, b, o in TAPE:
        vals[o] = np.einsum(spec, vals[a], vals[b], optimize=True)
    return vals


def contract(tensors):
    return _forward(tensors)[TAPE[-1][3]].transpose(FINAL_PERM)


def backward(tensors, g):
    """g = 2 dL/d(conj psi). Returns gradients g_X (dL = Re<g_X, dX>) for the 20 input tensors."""
    vals = _forward(tensors)
    grads = {TAPE[-1][3]: g.transpose(np.argsort(FINAL_PERM))}
    for spec, a, b, o in reversed(TAPE):
        ins, out = spec.split("->")
        la, lb = ins.split(",")
        go = grads.pop(o)
        grads[a] = np.einsum(out + "," + lb + "->" + la, go, np.conj(vals[b]), optimize=True)
        grads[b] = np.einsum(out + "," + la + "->" + lb, go, np.conj(vals[a]), optimize=True)
    return [grads[i] for i in range(20)]


# anti-Hermitian basis for u(4): 16 real coordinates
AH_BASIS = []
for i in range(4):
    E = np.zeros((4, 4), complex); E[i, i] = 1j; AH_BASIS.append(E)
for i, j in itertools.combinations(range(4), 2):
    E = np.zeros((4, 4), complex); E[i, j] = 1; E[j, i] = -1; AH_BASIS.append(E)
    E = np.zeros((4, 4), complex); E[i, j] = 1j; E[j, i] = 1j; AH_BASIS.append(E)
AH_BASIS = np.array(AH_BASIS)
NPAR = 8 * 16 + 12 * 16


class Net:
    """Parameters x = (theta: 8x16, a: 12x16); U_e = U0_e expm(A(a_e))."""

    def __init__(self, theta, U0):
        self.theta = np.array(theta, float).reshape(8, 16)
        self.U0 = np.array(U0, complex)

    def x0(self):
        return np.concatenate([self.theta.ravel(), np.zeros(12 * 16)])

    def tensors(self, x):
        th = x[:128].reshape(8, 16)
        a = x[128:].reshape(12, 16)
        As = np.einsum("ek,kij->eij", a, AH_BASIS)
        Us = [self.U0[e] @ expm(As[e]) for e in range(12)]
        return [vertex_tensor(th[v]) for v in range(8)] + Us, As

    def absorb(self, x):
        T, _ = self.tensors(x)
        self.theta = x[:128].reshape(8, 16).copy()
        self.U0 = np.array(T[8:])


# ---------------------------------------------------------------- objective
def cut_err2_and_grad(psi):
    """psi normalised. Returns e2[35] and list of 2*d(e2)/d(conj psi) tensors (lazy via weights)."""
    e2 = np.empty(35)
    Ms, Rs = [], []
    for i, cut in enumerate(P.cuts):
        M = P.flatten(psi, cut)
        R = M @ M.conj().T
        e2[i] = D * np.vdot(R, R).real - 2 * np.trace(R).real + 1
        Ms.append(M); Rs.append(R)
    return e2, Ms, Rs


def smoothmax_loss(psi_raw, beta):
    nrm = np.linalg.norm(psi_raw)
    psi = psi_raw / nrm
    e2, Ms, Rs = cut_err2_and_grad(psi)
    e = np.sqrt(np.maximum(e2, 1e-30))
    m = e.max()
    w = np.exp(beta * (e - m)); Z = w.sum(); w /= Z
    loss = m + np.log(Z) / beta
    g = np.zeros_like(psi)
    for i, cut in enumerate(P.cuts):
        if w[i] < 1e-14:
            continue
        gM = (4 * w[i] / (2 * e[i])) * ((D * Rs[i] - np.eye(D)) @ Ms[i])
        g += P.unflatten(gM, cut)
    g = (g - np.vdot(psi, g).real * psi) / nrm
    return loss, g, e


def net_loss_grad(net, x, beta):
    T, As = net.tensors(x)
    psi = contract(T)
    loss, g, e = smoothmax_loss(psi, beta)
    gT = backward(T, g)
    grad = np.empty(NPAR)
    for v in range(8):
        z = np.conj(gT[v][SUP_IDX]) * T[v][SUP_IDX]
        grad[16 * v:16 * v + 16] = -z.imag
    for ei in range(12):
        gU = gT[8 + ei]
        gA = expm_frechet(As[ei].conj().T, net.U0[ei].conj().T @ gU, compute_expm=False)
        grad[128 + 16 * ei:128 + 16 * ei + 16] = np.einsum("ij,kij->k", np.conj(gA), AH_BASIS).real
    return loss, grad, psi, e


# ---------------------------------------------------------------- bookkeeping
class Best:
    def __init__(self):
        self.err = np.inf
        self.net_err = np.inf

    def offer(self, psi, tag, net=None, x=None):
        psi = psi / np.linalg.norm(psi)
        err = P.metrics(psi)["max_err"]
        if net is not None and err < self.net_err:
            self.net_err = err
            T, _ = net.tensors(x)
            tmp = os.path.join(HERE, "best_network_params.tmp.npz")
            np.savez(tmp, theta=x[:128].reshape(8, 16), U=np.array(T[8:]), max_err=err)
            os.replace(tmp, os.path.join(HERE, "best_network_params.npz"))
        if err < self.err:
            self.err = err
            tmp = os.path.join(HERE, "best_state.tmp.npy")
            np.save(tmp, psi.reshape((4,) * 8))
            os.replace(tmp, os.path.join(HERE, "best_state.npy"))
            log(f"NEW BEST {err:.10f} ({tag}){'  *** BELOW 2sqrt3-3 ***' if err < TARGET - 1e-9 else ''}")
        return err


def fingerprint(psi):
    psi = psi / np.linalg.norm(psi)
    e = P.cut_errors(psi)
    m = e.max()
    nmax = int((e > m - 1e-6).sum())
    ranks = []
    for cut in P.cuts:
        s = np.linalg.svd(P.flatten(psi, cut), compute_uv=False)
        ranks.append(int((s > 1e-8 * s[0]).sum()))
    bad3 = 0
    for tri in itertools.combinations(range(8), 3):
        rest = [j for j in range(8) if j not in tri]
        M = psi.transpose(list(tri) + rest).reshape(64, -1)
        R = M @ M.conj().T
        if np.linalg.norm(64 * R - np.eye(64)) > 1e-6:
            bad3 += 1
    bad2 = 0
    for pr in itertools.combinations(range(8), 2):
        rest = [j for j in range(8) if j not in pr]
        M = psi.transpose(list(pr) + rest).reshape(16, -1)
        if np.linalg.norm(16 * M @ M.conj().T - np.eye(16)) > 1e-6:
            bad2 += 1
    return {"max_err": float(m), "n_at_max": nmax, "n_exact_cuts": int((e < 1e-6).sum()),
            "sorted_errs": [round(float(t), 5) for t in sorted(e)[::-1][:8]],
            "min_rank": int(min(ranks)), "n_rank_deficient": int(sum(r < 256 for r in ranks)),
            "nonmax_pairs": bad2, "nonmax_triples": bad3}


# ---------------------------------------------------------------- controls
def F4_frames():
    F = np.array([[np.exp(2j * np.pi * j * k / 4) for k in range(4)] for j in range(4)]) / 2
    H = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
    HH = np.kron(H, H)
    perm_w = np.eye(4)[MUL_W]                      # multiplication by w permutes nonzero labels
    S = np.diag([1, 1, 1j, 1j]); S2 = np.diag([1, 1j, 1, 1j])
    X = np.eye(4)[[1, 0, 3, 2]]
    base = [np.eye(4), F, F.conj().T, HH, perm_w, perm_w.T, S, S2, X, HH @ S, S @ HH @ S2]
    return [np.array(b, complex) for b in base]


def network_mincut_capacities():
    """For each of the 35 balanced cuts: min #legs (bonds + exterior) separating the two exterior sides."""
    caps = []
    for S, _ in P.cuts:
        Sset = set(S)
        best = 99
        for assign in range(256):
            side = [(assign >> v) & 1 for v in range(8)]
            c = sum(side[u] != side[v] for (u, v, _) in EDGES)
            c += sum(side[v] != (v in Sset) for v in range(8))
            best = min(best, c)
        caps.append(best)
    return caps


def controls(rng):
    out = {}
    ok = True
    # each component exactly perfect: all three 2|2 flattenings of T (with random phases) are 16x16 unitaries / 4
    worst = 0.0
    for _ in range(20):
        T = vertex_tensor(rng.uniform(0, 2 * np.pi, 16))
        for pair in [(0, 1), (0, 2), (0, 3)]:
            rest = [j for j in range(4) if j not in pair]
            M = T.transpose(list(pair) + rest).reshape(16, 16)
            worst = max(worst, np.abs(16 * M @ M.conj().T - np.eye(16)).max())
    out["component_perfect_dev"] = worst
    ok &= worst < 1e-12
    for Fm in F4_frames():
        ok &= np.abs(Fm @ Fm.conj().T - np.eye(4)).max() < 1e-12
    caps = network_mincut_capacities()
    out["mincut_capacity_hist"] = {int(c): caps.count(c) for c in sorted(set(caps))}
    ok &= min(caps) >= 4
    # incumbent rescored with the engine
    inc = np.load(os.path.join(ROOT, "evo", "best_state.npy"))
    out["incumbent_max_err"] = P.metrics(inc)["max_err"]
    ok &= abs(out["incumbent_max_err"] - 0.4641016151377557) < 1e-9
    # contraction is a nonzero (4,)*8 tensor; normalised unit vector
    net = Net(rng.uniform(0, 2 * np.pi, (8, 16)), [np.eye(4)] * 12)
    psi = contract(net.tensors(net.x0())[0])
    out["shape"] = list(psi.shape)
    out["raw_norm_identity_bonds"] = float(np.linalg.norm(psi))
    ok &= psi.shape == (4,) * 8 and np.linalg.norm(psi) > 1e-8
    # independent brute-force amplitudes: each vertex's exterior value a and free bond value b fix its legs
    U0 = [expm(np.einsum("k,kij->ij", rng.normal(size=16), AH_BASIS)) for _ in range(12)]
    th = rng.uniform(0, 2 * np.pi, (8, 16))
    psi = contract([vertex_tensor(th[v]) for v in range(8)] + U0)
    bs = np.array(list(itertools.product(range(4), repeat=8)))
    dev = 0.0
    for _ in range(3):
        a = rng.integers(0, 4, 8)
        legs = np.stack([np.stack([bs[:, v], a[v] ^ bs[:, v], a[v] ^ MUL_W[bs[:, v]]], 1) for v in range(8)], 1)
        amp = np.prod([np.exp(1j * th[v][a[v] * 4 + bs[:, v]]) / 4 for v in range(8)], 0)
        for e, (u, v, k) in enumerate(EDGES):
            amp = amp * U0[e][legs[:, u, k], legs[:, v, k]]
        dev = max(dev, abs(amp.sum() - psi[tuple(a)]))
    out["bruteforce_amp_dev"] = dev
    ok &= dev < 1e-12
    # loss's max agrees with engine
    loss, g, e = smoothmax_loss(psi, 1e6)
    out["loss_vs_engine"] = abs(e.max() - P.metrics(psi)["max_err"])
    ok &= out["loss_vs_engine"] < 1e-10
    # gradient check on random parameters with random bonds
    U0 = [expm(np.einsum("k,kij->ij", rng.normal(size=16), AH_BASIS)) for _ in range(12)]
    net = Net(rng.uniform(0, 2 * np.pi, (8, 16)), U0)
    x = net.x0() + 0.1 * rng.normal(size=NPAR)
    beta = 30.0
    f0, gr, _, _ = net_loss_grad(net, x, beta)
    dx = rng.normal(size=NPAR); dx /= np.linalg.norm(dx)
    h = 1e-6
    fp = net_loss_grad(net, x + h * dx, beta)[0]; fm = net_loss_grad(net, x - h * dx, beta)[0]
    fd = (fp - fm) / (2 * h)
    out["grad_check"] = [float(fd), float(gr @ dx)]
    ok &= abs(fd - gr @ dx) < 1e-5 * max(1, abs(fd))
    # full-space gradient check
    psi = P.random_state(rng)
    d = P.random_state(rng)
    f0, gpsi, _ = smoothmax_loss(psi, beta)
    fd = (smoothmax_loss(psi + h * d, beta)[0] - smoothmax_loss(psi - h * d, beta)[0]) / (2 * h)
    out["full_grad_check"] = [float(fd), float(np.vdot(gpsi, d).real)]
    ok &= abs(fd - np.vdot(gpsi, d).real) < 1e-5 * max(1, abs(fd))
    out["ok"] = bool(ok)
    return out


# ---------------------------------------------------------------- optimisation
class Timeout(Exception):
    pass


def optimise_net(net, x, deadline, betas=(20, 100, 500, 2000), maxiter=70):
    for beta in betas:
        def fun(xx):
            if time.time() > deadline:
                raise Timeout
            f, g, _, _ = net_loss_grad(net, xx, beta)
            return f, g
        try:
            r = minimize(fun, x, jac=True, method="L-BFGS-B", options={"maxiter": maxiter, "gtol": 1e-10})
            x = r.x
        except Timeout:
            break
        finally:
            net.absorb(x)
            x = net.x0()
    T, _ = net.tensors(x)
    return x, contract(T)


def release(psi, deadline, best, betas=(300, 1000, 3000, 10000)):
    shape = psi.shape
    x = np.concatenate([psi.real.ravel(), psi.imag.ravel()])
    n = psi.size
    for beta in betas:
        def fun(xx):
            if time.time() > deadline:
                raise Timeout
            p = (xx[:n] + 1j * xx[n:]).reshape(shape)
            f, g, _ = smoothmax_loss(p, beta)
            return f, np.concatenate([g.real.ravel(), g.imag.ravel()])
        try:
            r = minimize(fun, x, jac=True, method="L-BFGS-B", options={"maxiter": 400, "gtol": 1e-12})
            x = r.x
        except Timeout:
            pass
        p = (x[:n] + 1j * x[n:]).reshape(shape)
        err = best.offer(p, f"release beta={beta}")
        log(f"release beta={beta}: max_err {P.metrics(p)['max_err']:.8f}")
        if time.time() > deadline:
            break
    return (x[:n] + 1j * x[n:]).reshape(shape)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seconds", type=float, default=2580)
    ap.add_argument("--seed", type=int, default=20261220)
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--frames", type=int, default=64)
    args = ap.parse_args()
    t0 = time.time()
    end = t0 + args.seconds
    rng = np.random.default_rng(args.seed)
    log(f"=== start seconds={args.seconds} seed={args.seed} smoke={args.smoke}")
    c = controls(rng)
    log("controls " + json.dumps(c))
    if not c["ok"]:
        log("CONTROLS FAILED; abort")
        return
    best = Best()
    results = {"controls": c, "screen": [], "starts": [], "release": None}

    # timing benchmark
    net = Net(rng.uniform(0, 2 * np.pi, (8, 16)), [np.eye(4)] * 12)
    tb = time.time(); net_loss_grad(net, net.x0(), 30.0); tg = time.time() - tb
    log(f"one network loss+grad: {tg:.3f}s")

    # frame screen (theta = 0)
    frames = F4_frames()
    screen = []
    for k in range(args.frames):
        if k < len(frames):
            U0 = [frames[k]] * 12
        else:
            U0 = [frames[j] for j in rng.integers(0, len(frames), 12)]
        net = Net(np.zeros((8, 16)), U0)
        psi = contract(net.tensors(net.x0())[0])
        nrm = float(np.linalg.norm(psi))
        err = P.metrics(psi / nrm)["max_err"] if nrm > 1e-10 else np.inf
        screen.append((err, k, U0))
        results["screen"].append({"k": k, "norm": nrm, "max_err": err})
        if nrm > 1e-10:
            best.offer(psi, f"frame {k}", net, net.x0())
    screen.sort(key=lambda s: s[0])
    errs = np.array([s[0] for s in screen])
    log(f"frame screen: best {errs[:6].round(5).tolist()} distinct={len(set(np.round(errs, 6)))}")
    fp0 = fingerprint(contract(Net(np.zeros((8, 16)), screen[0][2]).tensors(np.zeros(NPAR))[0]))
    log("best frame fingerprint " + json.dumps(fp0))
    results["best_frame_fingerprint"] = fp0
    top4 = screen[:4]

    net_deadline = end if args.smoke else t0 + 0.78 * args.seconds
    i = 0
    best_net = (np.inf, None)
    while time.time() < net_deadline - 20:
        kind = ["lift", "lift", "random", "random"][i % 4] if i >= 4 else "lift"
        if kind == "lift":
            _, k, U0 = top4[i % 4]
            sc = [0.1, 0.3, 0.6][(i // 4) % 3]
            U0 = [U @ expm(sc * np.einsum("k,kij->ij", rng.normal(size=16), AH_BASIS)) for U in U0]
            theta = sc * rng.normal(size=(8, 16))
            tag = f"lift frame{k} sc{sc}"
        else:
            U0 = [expm(np.einsum("k,kij->ij", 3 * rng.normal(size=16), AH_BASIS)) for _ in range(12)]
            theta = rng.uniform(0, 2 * np.pi, (8, 16))
            tag = "random"
        net = Net(theta, U0)
        ts = time.time()
        maxiter = 40 if args.smoke else 70
        x, psi = optimise_net(net, net.x0(), net_deadline, maxiter=maxiter)
        err = best.offer(psi, f"start {i} {tag}", net, x)
        fp = fingerprint(psi)
        rec = {"i": i, "tag": tag, "max_err": err, "secs": round(time.time() - ts, 1), "fp": fp}
        results["starts"].append(rec)
        log("start " + json.dumps(rec))
        if err < best_net[0]:
            best_net = (err, psi / np.linalg.norm(psi))
        i += 1
        tmp = os.path.join(HERE, "results.tmp.json")
        with open(tmp, "w") as f:
            json.dump(results, f, indent=1, default=float)
        os.replace(tmp, os.path.join(HERE, "results.json"))
        if args.smoke and i >= 2:
            break

    finals = np.array([s["max_err"] for s in results["starts"]])
    if len(finals):
        log(f"network floor {finals.min():.8f}; starts={len(finals)}; "
            f"n within 1e-4 of floor={(finals < finals.min() + 1e-4).sum()}; "
            f"quantiles={np.quantile(finals, [0, .25, .5, .75, 1]).round(5).tolist()}")
    if best_net[1] is not None and not args.smoke:
        psi = release(best_net[1], end, best)
        fp = fingerprint(psi)
        results["release"] = fp
        log("release fingerprint " + json.dumps(fp))
    results["best_overall"] = best.err
    results["network_floor"] = best.net_err
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(results, f, indent=1, default=float)
    log(f"=== done best_overall={best.err:.10f} network_floor={best.net_err:.10f} target={TARGET:.10f} "
        f"elapsed={time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
