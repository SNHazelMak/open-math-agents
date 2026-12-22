"""H22 magnetic-cube sector job (team h22-magnetic-cube).

Run from research/ame84:  python -B <team>/h22_job.py [--total-min 42] [--out DIR]
Without --child this is a tiny supervisor: it relaunches ONE child process (python -B -X faulthandler)
sequentially on abnormal exit, appending to the same progress.jsonl. The child resumes from its checkpoints.
"""
import os, sys
for _k in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[_k] = "4"
import json, time, hashlib, itertools, argparse, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
CSTAR = 0.4641016151377544


def jdump(path, obj):
    tmp = path + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(obj, fh, indent=1, default=float)
    os.replace(tmp, path)


def logline(out, ev):
    with open(os.path.join(out, "progress.jsonl"), "a") as fh:
        fh.write(json.dumps(ev, default=float) + "\n")
        fh.flush()
        os.fsync(fh.fileno())


# ----------------------------------------------------------------------------------------------- supervisor
def supervise(args):
    out = args.out
    os.makedirs(out, exist_ok=True)
    t0 = time.time()
    deadline = t0 + args.total_min * 60.0
    logline(out, {"t": 0.0, "stage": "supervisor", "event": "start", "total_min": args.total_min})
    attempt = 0
    while time.time() < deadline - 45 and attempt < 25:
        attempt += 1
        with open(os.path.join(out, "child_stdout.log"), "a") as fo:
            rc = subprocess.call([sys.executable, "-B", "-X", "faulthandler", os.path.abspath(__file__), "--child",
                                  "--out", out, "--t0", repr(t0), "--deadline", repr(deadline),
                                  "--ppid", str(os.getpid())] + (["--dry"] if args.dry else []), stdout=fo, stderr=subprocess.STDOUT, cwd=ROOT)
        logline(out, {"t": round(time.time() - t0, 2), "stage": "supervisor", "event": "child_exit", "rc": rc,
                      "attempt": attempt})
        if rc == 0:
            break
        time.sleep(2)
    if not os.path.exists(os.path.join(out, "best_state.npy")):
        logline(out, {"t": round(time.time() - t0, 2), "stage": "supervisor", "event": "no_best_state"})
    logline(out, {"t": round(time.time() - t0, 2), "stage": "supervisor", "event": "done"})


# ----------------------------------------------------------------------------------------------- child
def child(args):
    import faulthandler, threading
    import numpy as np
    from scipy.optimize import minimize
    sys.path.insert(0, ROOT)
    from engine.core import Problem

    out = args.out
    T0, DEADLINE = args.t0, args.deadline
    os.makedirs(os.path.join(out, "endpoints"), exist_ok=True)
    faulthandler.enable()

    if args.ppid:  # exit if the supervisor was killed (no orphan)
        def watch(pid):
            import ctypes
            k32 = ctypes.windll.kernel32 if os.name == "nt" else None
            while True:
                time.sleep(5)
                if time.time() > DEADLINE + 120:
                    os._exit(3)
                if k32 is not None:
                    h = k32.OpenProcess(0x1000, False, pid)
                    alive = False
                    if h:
                        code = ctypes.c_ulong()
                        k32.GetExitCodeProcess(h, ctypes.byref(code))
                        alive = code.value == 259
                        k32.CloseHandle(h)
                    if not alive:
                        os._exit(4)
        threading.Thread(target=watch, args=(args.ppid,), daemon=True).start()

    now = lambda: round(time.time() - T0, 2)
    log = lambda ev: logline(out, {"t": now(), **ev})
    ckpt_path = os.path.join(out, "ckpt.json")
    CK = json.load(open(ckpt_path)) if os.path.exists(ckpt_path) else {}
    CK.setdefault("endpoints", {})
    CK.setdefault("best", {"overall": None, "sector": None, "released": None})
    save_ck = lambda: jdump(ckpt_path, CK)
    log({"stage": "child", "event": "start", "resume": bool(CK.get("controls"))})

    P = Problem(8, 4)

    # ---------------------------------------------------------------- construction
    mul = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]])
    trt = np.array([0, 0, 1, 1])
    f = [0, 0, 0, 0, 1, 1, 1, 2]
    X = np.array(list(itertools.product(range(4), repeat=8)), dtype=np.int64)
    ph = np.zeros(len(X), np.int64)
    for u in range(8):
        for v in range(u + 1, 8):
            a_ = f[u ^ v]
            if a_:
                ph ^= mul[a_][mul[X[:, u], X[:, v]]]
    C = (-1.0) ** trt[ph]

    def pfun(i, v):
        b = [(v >> j) & 1 for j in range(3)]
        return [b[0] ^ mul[2][b[1]], mul[2][b[1]] ^ b[2], b[2] ^ b[0]][i]

    def Lmap(i, x):
        y = np.empty_like(x)
        for v in range(8):
            y[:, v ^ (1 << i)] = x[:, v] ^ pfun(i, v)
        return y

    w8 = 4 ** np.arange(7, -1, -1)
    perms = [(Lmap(i, X) * w8).sum(1) for i in range(3)]
    Gs = [np.arange(len(X))]
    seen = {Gs[0].tobytes()}
    fr = [Gs[0]]
    while fr:
        nf = []
        for g in fr:
            for pm in perms:
                h = pm[g]
                if h.tobytes() not in seen:
                    seen.add(h.tobytes()); nf.append(h); Gs.append(h)
        fr = nf
    _, lab = np.unique(np.stack(Gs).min(0), return_inverse=True)
    lab = lab.ravel()
    NO = int(lab.max()) + 1
    cnt = np.bincount(lab).astype(float)
    # constant digit translations in the group
    nconst = 0
    for g in Gs:
        d = X[g] ^ X
        if (d == d[:, :1]).all() and (d[:1] == d[0, 0]).all():
            nconst += 1

    # translation orbits of cuts (fixed version of the pilot's representative code)
    def canon(S):
        S = frozenset(S)
        return S if 0 in S else frozenset(range(8)) - S

    def okey(S):
        return min(tuple(sorted(canon({s ^ t for s in S}))) for t in range(8))

    orb = {}
    for k, c in enumerate(P.cuts):
        orb.setdefault(okey(c[0]), []).append(k)
    ORB = list(orb.values())
    reps = [P.cuts[o[0]] for o in ORB]
    osize = np.array([len(o) for o in ORB], float)
    BADS = [(0, 1, 6, 7), (0, 2, 5, 7), (0, 3, 4, 7)]
    badcuts = [P.cuts[[tuple(c[0]) for c in P.cuts].index(b)] for b in BADS]
    bad_fixed = [all(canon({s ^ t for s in b}) == frozenset(b) for t in range(8)) for b in BADS]

    def per_orbit(errs35):
        return [float(np.mean(errs35[o])) for o in ORB]

    # ---------------------------------------------------------------- evaluators
    def cut_terms(psi, cuts, grad):
        n = np.vdot(psi, psi).real
        p8 = psi.reshape((4,) * 8)
        e2 = np.empty(len(cuts)); G = []
        for k, cut in enumerate(cuts):
            M = P.flatten(p8, cut)
            R = M @ M.conj().T
            tr2 = float(np.vdot(R, R).real)
            e2[k] = 256.0 * tr2 / n ** 2 - 1.0
            if grad:
                g = P.unflatten(R @ M, cut).reshape(-1) * (512.0 / n ** 2) - (512.0 * tr2 / n ** 3) * psi
                G.append(g)
        return e2, G

    def combine(e2, G, mode, beta, weights):
        if mode == "sos":
            F = float((weights * e2).sum()); w = weights
        else:
            m = e2.max(); ex = np.exp(beta * (e2 - m))
            F = float(m + np.log(ex.sum()) / beta); w = ex / ex.sum()
        g = None
        if G is not None:
            g = np.zeros_like(G[0])
            for wi, gi in zip(w, G):
                g += wi * gi
        return F, g

    def sec_psi(z):
        return C * (z[:NO] + 1j * z[NO:])[lab]

    def sec_fg(z, mode, beta):
        psi = sec_psi(z)
        e2, G = cut_terms(psi, reps, True)
        F, g = combine(e2, G, mode, beta, osize)
        gC = C * g
        ga = np.bincount(lab, gC.real, NO) + 1j * np.bincount(lab, gC.imag, NO)
        return F, np.concatenate([2 * ga.real, 2 * ga.imag]), e2

    ALLCUTS = P.cuts

    def full_fg(z, mode, beta):
        psi = z[:65536] + 1j * z[65536:]
        e2, G = cut_terms(psi, ALLCUTS, True)
        F, g = combine(e2, G, mode, beta, np.ones(35))
        return F, np.concatenate([2 * g.real, 2 * g.imag]), e2

    def a2z(a):
        return np.concatenate([a.real, a.imag]).astype(float)

    def z2a(z):
        return z[:NO] + 1j * z[NO:]

    # ---------------------------------------------------------------- recording / saving
    def sha(psi):
        return hashlib.sha256(psi.tobytes()).hexdigest()

    def einsum_check(psi8):
        L = "abcdefgh"; worst = 0.0
        for cut in P.cuts:
            for S in (cut[0], cut[1]):
                R = "ijkl"; lc = list(L)
                for q, s in enumerate(S):
                    lc[s] = R[q]
                spec = L + "," + "".join(lc) + "->" + "".join(L[s] for s in S) + "".join(R[:4])
                rho = np.einsum(spec, psi8, psi8.conj()).reshape(256, 256)
                worst = max(worst, np.linalg.norm(256 * rho - np.eye(256)) / 16)
        return worst

    def save_npy(name, arr):
        tmp = os.path.join(out, name + ".tmp.npy")
        np.save(tmp, arr)
        os.replace(tmp, os.path.join(out, name))

    state = {"ame": False}

    def record(psi_flat, stage, sid, family, meta):
        psi8 = (psi_flat / np.linalg.norm(psi_flat)).reshape((4,) * 8).astype(np.complex128)
        errs = P.cut_errors(psi8)
        mx, mn = float(errs.max()), float(errs.mean())
        ev = {"stage": stage, "id": sid, "engine_max": mx, "engine_mean": mn,
              "per_orbit_errors": [round(x, 6) for x in per_orbit(errs)], **meta}
        log(ev)
        info = {"max_err": mx, "mean_err": mn, "errors": errs.tolist(), "sha256": sha(psi8), "stage": stage,
                "id": sid, "family": family, "params": meta}
        for key, fam_ok in (("overall", True), ("sector", family == "sector"), ("released", family == "released")):
            b = CK["best"][key]
            if fam_ok and (b is None or mx < b["max_err"]):
                CK["best"][key] = {k: info[k] for k in ("max_err", "mean_err", "sha256", "stage", "id", "family")}
                name = {"overall": "best_state", "sector": "best_sector", "released": "best_released"}[key]
                save_npy(name + ".npy", psi8)
                jdump(os.path.join(out, name + ".json"), info)
        save_ck()
        if mx < CSTAR - 1e-9:
            nm = "below_incumbent_%.12f" % mx
            save_npy(nm + ".npy", psi8); jdump(os.path.join(out, nm + ".json"), info)
            log({"stage": stage, "event": "BELOW_INCUMBENT", "engine_max": mx})
        if mx < 1e-10 and not state["ame"]:
            state["ame"] = True
            save_npy("ame_candidate.npy", psi8)
            w = einsum_check(psi8)
            jdump(os.path.join(out, "ame_candidate.json"), {**info, "einsum_70_worst": w})
            log({"stage": stage, "event": "AME_CANDIDATE", "engine_max": mx, "einsum_70_worst": w})
        return mx, errs

    class Stop(Exception):
        pass

    def run_opt(fg, z0, mode, beta, maxiter, t_end, sid, stage):
        """L-BFGS-B with a wall-clock stop and heartbeat checkpoints; returns best x seen."""
        box = {"x": z0.copy(), "F": np.inf, "hb": time.time(), "e2": None}

        def fun(z):
            if time.time() > t_end:
                raise Stop()
            F, g, e2 = fg(z, mode, beta)
            if F < box["F"]:
                box.update(x=z.copy(), F=F, e2=e2)
            if time.time() - box["hb"] > 90:
                box["hb"] = time.time()
                log({"stage": stage, "id": sid, "event": "heartbeat", "mode": mode, "beta": beta,
                     "approx_max": float(np.sqrt(max(box["e2"].max(), 0)))})
                np.save(os.path.join(out, "endpoints", "current.npy"), box["x"])
            return F, g
        try:
            minimize(fun, z0, jac=True, method="L-BFGS-B", options=dict(maxiter=maxiter, maxcor=20))
        except Stop:
            pass
        return box["x"]

    psi_seed = C.astype(complex)

    # ---------------------------------------------------------------- controls
    if not CK.get("controls"):
        ctl = {"group_order": len(Gs), "word_orbits": NO, "const_translations_in_group": nconst,
               "cut_orbits": len(ORB), "cut_orbit_sizes": osize.tolist(), "bad_cuts_fixed": bad_fixed}
        e_seed = P.cut_errors(psi_seed.reshape((4,) * 8) / 256.0)
        ctl["seed_zero_cuts"] = int((e_seed < 1e-10).sum())
        ctl["seed_bad"] = {str(P.cuts[k][0]): float(e_seed[k]) for k in np.where(e_seed > 1e-10)[0]}
        ctl["seed_bad_ok"] = bool(sorted(tuple(P.cuts[k][0]) for k in np.where(e_seed > 1e-10)[0]) == sorted(BADS)
                                  and np.allclose(e_seed[e_seed > 1e-10], np.sqrt(15), atol=1e-10))
        rng = np.random.default_rng(1)
        ar = rng.normal(size=NO) + 1j * rng.normal(size=NO)
        psi = C * ar[lab]; psi /= np.linalg.norm(psi)
        sym = []
        for pm in perms:
            v = np.empty_like(psi); v[pm] = C * psi
            sym.append(float(np.linalg.norm(C * v - psi)))
        ctl["sym_residuals"] = sym
        er = P.cut_errors(psi.reshape((4,) * 8))
        ctl["orbit_const_spread"] = float(max(er[o].max() - er[o].min() for o in ORB))
        e2r, _ = cut_terms(psi, reps, False)
        ctl["fast_vs_engine"] = float(np.abs(np.sqrt(np.maximum(e2r, 0)) - np.array([er[o[0]] for o in ORB])).max())
        z = a2z(ar); rel = []
        for mode, beta in (("smax", 20.0), ("sos", 0.0)):
            F, g, _ = sec_fg(z, mode, beta)
            for j in rng.choice(2 * NO, 3, replace=False):
                h = 1e-5 * max(1.0, abs(z[j])); zp = z.copy(); zm = z.copy(); zp[j] += h; zm[j] -= h
                fd = (sec_fg(zp, mode, beta)[0] - sec_fg(zm, mode, beta)[0]) / (2 * h)
                rel.append(float(abs(fd - g[j]) / max(abs(fd), abs(g[j]), 1e-12)))
        ctl["grad_rel_err"] = rel
        zf = rng.normal(size=131072); Ff, gf, _ = full_fg(zf, "smax", 320.0)
        j = int(rng.integers(131072)); h = 1e-5; zp = zf.copy(); zm = zf.copy(); zp[j] += h; zm[j] -= h
        fd = (full_fg(zp, "smax", 320.0)[0] - full_fg(zm, "smax", 320.0)[0]) / (2 * h)
        ctl["full_grad_rel_err"] = float(abs(fd - gf[j]) / max(abs(fd), abs(gf[j]), 1e-12))
        ctl["pass"] = bool(len(Gs) == 32 and NO == 2080 and ctl["seed_zero_cuts"] == 32 and ctl["seed_bad_ok"]
                           and max(sym) < 1e-12 and ctl["orbit_const_spread"] < 1e-10 and max(rel) < 1e-5
                           and all(bad_fixed))
        CK["controls"] = ctl; CK["t_controls_end"] = now(); save_ck()
        log({"stage": "controls", **ctl})
        record(psi_seed, "controls", "seed", "sector", {"labels": [], "coeffs": [], "t_scale": 0})

    # stage budgets (fractions of the time left after controls; caps 8/28/7 min)
    t_ctrl = T0 + CK["t_controls_end"]
    left = DEADLINE - 30 - t_ctrl
    if "budget" not in CK:
        a_len = min(8 * 60, left * 8 / 43); b_len = min(28 * 60, left * 28 / 43)
        CK["budget"] = {"A_end": t_ctrl + a_len, "B_end": t_ctrl + a_len + b_len, "C_end": DEADLINE - 30}
        save_ck()
    A_END, B_END, C_END = CK["budget"]["A_end"], CK["budget"]["B_end"], CK["budget"]["C_end"]
    if args.dry:
        B_END, C_END = DEADLINE - 45, DEADLINE - 30

    # ---------------------------------------------------------------- characters / lift screen machinery
    TM = np.array([[trt[mul[s][x]] for x in range(4)] for s in range(4)])
    TMX = np.stack([TM[:, X[:, j]] for j in range(8)])  # (8,4,65536)

    def phi_of(s):
        par = np.zeros(65536, np.int64)
        for j in range(8):
            if s[j]:
                par += TMX[j, s[j]]
        return np.bincount(lab, 1.0 - 2.0 * (par & 1), NO) / cnt

    nulls = []
    for cut in badcuts:
        M0 = P.flatten(psi_seed.reshape((4,) * 8), cut)
        U, sv, Vh = np.linalg.svd(M0)
        r0 = int((sv > 1e-9 * sv[0]).sum())
        nulls.append((U[:, r0:].conj().T, Vh[r0:].conj().T, r0))

    def Kmats(phi):
        p8 = (C * phi[lab]).reshape((4,) * 8)
        return [QLh @ P.flatten(p8, cut) @ QR for (QLh, QR, _), cut in zip(nulls, badcuts)]

    def dnorm(phi):
        return float(np.sqrt((cnt * np.abs(phi) ** 2).sum()))

    def lift_score(svs, dn):
        ranks = [int((s > 1e-9 * dn).sum()) for s in svs]
        tie = float(sum(np.sort(s[s > 1e-9 * dn])[:16].sum() for s in svs) / dn)
        return ranks, tie

    def sample_labels(weights, total, seed, base):
        rng = np.random.default_rng(seed); seen_s = set(base); outl = list(base); tries = 0
        while len(outl) < total and tries < 200000:
            tries += 1
            w = int(rng.choice(weights)); pos = np.sort(rng.choice(8, w, replace=False))
            dg = list(rng.integers(1, 4, w - 1)); last = 0
            for d in dg:
                last ^= int(d)
            if last == 0:
                continue
            s = [0] * 8
            for p_, d in zip(pos, dg + [last]):
                s[p_] = int(d)
            s = tuple(s)
            if s not in seen_s:
                seen_s.add(s); outl.append(s)
        return outl

    def screen_labels(labels, t_end, tag):
        """Project, dedupe, lift-score. Returns list of dicts (phi, K, ranks, tie)."""
        res = []; hashes = set(); nzero = ndup = 0
        fh = open(os.path.join(out, "screen.jsonl"), "a")
        for s in labels:
            if time.time() > t_end:
                break
            phi = phi_of(s); nr = np.linalg.norm(phi)
            if nr < 1e-9:
                nzero += 1; continue
            v = phi / nr; i0 = int(np.argmax(np.abs(v) > 1e-9)); v = v * np.sign(v[i0])
            hk = hashlib.md5(np.round(v, 8).tobytes()).hexdigest()
            if hk in hashes:
                ndup += 1; continue
            hashes.add(hk)
            K = Kmats(phi); dn = dnorm(phi)
            svs = list(np.linalg.svd(np.stack(K), compute_uv=False))
            ranks, tie = lift_score(svs, dn)
            fh.write(json.dumps({"wave": tag, "s": list(s), "weight": sum(1 for x in s if x), "lifted_ranks": ranks,
                                 "tie": tie}) + "\n")
            res.append({"labels": [list(s)], "coeffs": [[1.0, 0.0]], "phi": phi, "K": K, "ranks": ranks,
                        "tie": tie, "dn": dn})
        fh.close()
        return res, {"scored": len(res), "zero": nzero, "dup": ndup, "requested": len(labels)}

    # theta = 3pi/2 is omitted: for real phi it gives the complex conjugate of the theta = pi/2 state,
    # which has identical cut errors and lifted ranks.
    def mixtures(pool, t_end, thetas=(0, np.pi / 2, np.pi), combos=None):
        resm = []; fh = open(os.path.join(out, "screen.jsonl"), "a")
        if combos is None:
            combos = [(i, j) for i in range(len(pool)) for j in range(i + 1, len(pool))]
        for cmb in combos:
            for th in thetas:
                if time.time() > t_end:
                    fh.close(); return resm
                if len(cmb) == 2:
                    cf = [1.0, np.exp(1j * th)]
                else:
                    cf = [1.0, np.exp(1j * th[0]), np.exp(1j * th[1])]
                phi = sum(c_ * pool[i]["phi"] for c_, i in zip(cf, cmb))
                dn = dnorm(phi)
                if dn < 1e-9:
                    continue
                K = [sum(c_ * pool[i]["K"][q] for c_, i in zip(cf, cmb)) for q in range(3)]
                svs = list(np.linalg.svd(np.stack(K), compute_uv=False))
                ranks, tie = lift_score(svs, dn)
                labs = [l_ for i in cmb for l_ in pool[i]["labels"]]
                cfs = [[float(c_.real), float(c_.imag)] for c_ in cf]
                fh.write(json.dumps({"wave": "mix%d" % len(cmb), "labels": labs, "coeffs": cfs,
                                     "lifted_ranks": ranks, "tie": tie}) + "\n")
                resm.append({"labels": labs, "coeffs": cfs, "phi": phi, "ranks": ranks, "tie": tie})
        fh.close()
        return resm

    def key_rank(c):
        return (min(c["ranks"]), c["tie"])

    def deform(cands, ts, t_end, stage, nkeep):
        rows = []
        for ci, c in enumerate(cands):
            best = None
            for t in ts:
                if time.time() > t_end:
                    break
                a = 1.0 + t * c["phi"]
                mx, errs = record(C * a[lab], stage, "cand%d_t%g" % (ci, t), "sector",
                                  {"labels": c["labels"], "coeffs": c["coeffs"], "t_scale": t,
                                   "lifted_ranks": c["ranks"]})
                if best is None or mx < best[0]:
                    best = (mx, t, a)
            if best is not None:
                rows.append({"err": best[0], "t": best[1], "a": best[2], "labels": c["labels"],
                             "coeffs": c["coeffs"], "ranks": c["ranks"]})
            if time.time() > t_end:
                break
        rows.sort(key=lambda r: r["err"]); kept = []
        for r in rows:
            if all(abs(r["err"] - k["err"]) > 1e-10 for k in kept):
                kept.append(r)
            if len(kept) >= nkeep:
                break
        return kept

    def save_starts(name, kept):
        np.save(os.path.join(out, name + ".npy"), np.stack([k["a"] for k in kept]) if kept else np.zeros((0, NO), complex))
        jdump(os.path.join(out, name + ".json"), [{k_: v for k_, v in k.items() if k_ != "a"} for k in kept])

    def load_starts(name):
        A = np.load(os.path.join(out, name + ".npy"))
        meta = json.load(open(os.path.join(out, name + ".json")))
        for m, a in zip(meta, A):
            m["a"] = a
        return meta

    # ---------------------------------------------------------------- Stage A
    if not CK.get("A_done") and not state["ame"]:
        tA0 = time.time(); span = max(A_END - tA0, 5)
        w2 = [tuple(c if j in (u, v) else 0 for j in range(8)) for u, v in itertools.combinations(range(8), 2)
              for c in (1, 2, 3)]
        w3 = []
        for u, v, w in itertools.combinations(range(8), 3):
            for c1 in (1, 2, 3):
                for c2 in (1, 2, 3):
                    if c1 != c2:
                        s = [0] * 8; s[u] = c1; s[v] = c2; s[w] = c1 ^ c2; w3.append(tuple(s))
        labels = sample_labels([4, 5], 1000, 22, w2 + w3)
        if args.dry:
            labels = labels[:12]
        singles, cstat = screen_labels(labels, tA0 + 0.45 * span + (60 if args.dry else 0), "A")
        singles.sort(key=key_rank, reverse=True)
        hist = {}
        for c in singles:
            hist[str(min(c["ranks"]))] = hist.get(str(min(c["ranks"])), 0) + 1
        top = singles[:4 if args.dry else 50]
        mixes = mixtures(top, tA0 + 0.70 * span + (60 if args.dry else 0))
        pool = [c for c in top + mixes if min(c["ranks"]) > 0]
        pool.sort(key=key_rank, reverse=True)
        cands = pool[:2 if args.dry else 30]
        kept = deform(cands, (1.0,) if args.dry else (0.25, 0.5, 1.0, 2.0), A_END + (60 if args.dry else 0),
                      "A_deform", 12)
        save_starts("startsA", kept)
        CK["A"] = {"labels_total": len(labels), **cstat, "mixtures_scored": len(mixes),
                   "lift_all3_pool": len(pool), "single_min_rank_hist": hist,
                   "top_single_ranks": [c["ranks"] for c in singles[:10]],
                   "cand_ranks": [c["ranks"] for c in cands], "kept_errs": [k["err"] for k in kept]}
        CK["A_done"] = True; save_ck()
        log({"stage": "A", "event": "done", **CK["A"]})
        del singles, mixes, pool, top

    # ---------------------------------------------------------------- Stage B
    def optimize_start(sid, a0, meta):
        if sid in CK["endpoints"]:
            return
        t_now = time.time()
        remaining = [x for x in CK["plan"] if x not in CK["endpoints"]]
        t_end = min(B_END - CK["polish_reserve"], t_now + max(10, (B_END - CK["polish_reserve"] - t_now) / max(1, len(remaining))))
        z = a2z(a0 / np.sqrt(np.mean(np.abs(a0) ** 2)))
        z = run_opt(sec_fg, z, "sos", 0.0, 100000, min(t_end, time.time() + 40), sid, "B")
        for beta in (20.0, 80.0, 320.0, 1280.0):
            z = run_opt(sec_fg, z, "smax", beta, 300, t_end, sid, "B")
        a = z2a(z)
        np.save(os.path.join(out, "endpoints", "sector_%s.npy" % sid), a)
        psi = sec_psi(z); psi /= np.linalg.norm(psi)
        np.save(os.path.join(out, "endpoints", "sector_%s_psi.npy" % sid), psi.reshape((4,) * 8))
        mx, errs = record(psi, "B", sid, "sector", {"labels": meta.get("labels"), "coeffs": meta.get("coeffs"),
                                                    "t_scale": meta.get("t"), "lifted_ranks": meta.get("ranks"),
                                                    "start_err": meta.get("err")})
        CK["endpoints"][sid] = {"err": mx, "flat_cuts": int((errs < 1e-8).sum())}
        save_ck()

    if not state["ame"]:
        startsA = load_starts("startsA")
        CK.setdefault("plan", ["A%02d" % i for i in range(len(startsA))])
        CK.setdefault("polish_reserve", min(120.0, 0.07 * (B_END - A_END)))
        save_ck()
        for i, m in enumerate(startsA):
            sid = "A%02d" % i
            if sid not in CK["plan"] or time.time() > B_END - CK["polish_reserve"] or state["ame"]:
                continue
            optimize_start(sid, m["a"], m)
            done = [CK["endpoints"][x]["err"] for x in CK["plan"] if x in CK["endpoints"] and x.startswith("A")]
            if len(done) == 6 and not CK.get("decision"):
                floor = all(0.72 <= e <= 0.745 for e in done)
                CK["decision"] = {"first6": done, "floor_hit": floor}
                log({"stage": "B", "event": "decision", **CK["decision"]})
                if floor:
                    CK["plan"] = [x for x in CK["plan"] if x in CK["endpoints"]]
                save_ck()
                if floor:
                    break
        # second wave
        if CK.get("decision", {}).get("floor_hit") and not state["ame"]:
            if not CK.get("W_done"):
                tW0 = time.time(); span = max(0.25 * (B_END - CK["polish_reserve"] - tW0), 5)
                labs2 = sample_labels([4, 5, 6], 600, 23, [])
                s2, st2 = screen_labels(labs2, tW0 + 0.45 * span, "W")
                s2.sort(key=key_rank, reverse=True)
                top2 = s2[:20]
                rng = np.random.default_rng(24)
                trip = [tuple(sorted(rng.choice(len(top2), 3, replace=False))) for _ in range(400)] if len(top2) >= 3 else []
                trip = list(dict.fromkeys(trip))
                th2 = [(rng.choice([0, np.pi / 2, np.pi, 3 * np.pi / 2]), rng.choice([0, np.pi / 2, np.pi, 3 * np.pi / 2]))]
                m3 = mixtures(top2, tW0 + 0.70 * span, thetas=[(0, 0), (np.pi, 0), (np.pi / 2, np.pi), (0, np.pi / 2)] + th2,
                              combos=trip)
                pool2 = [c for c in top2 + m3 if min(c["ranks"]) > 0]
                pool2.sort(key=key_rank, reverse=True)
                kept2 = deform(pool2[:16], (0.5, 1.0, 2.0, 3.0), tW0 + span, "W_deform", 4)
                save_starts("startsW", kept2)
                CK["W"] = {**st2, "triples": len(m3), "pool": len(pool2), "kept_errs": [k["err"] for k in kept2]}
                CK["W_done"] = True
                CK["plan"] = CK["plan"] + ["W%02d" % i for i in range(len(kept2))]
                save_ck(); log({"stage": "W", "event": "done", **CK["W"]})
            for i, m in enumerate(load_starts("startsW")):
                if time.time() > B_END - CK["polish_reserve"] or state["ame"]:
                    break
                optimize_start("W%02d" % i, m["a"], m)
        # polish best 3 endpoints
        if not CK.get("polish_done"):
            eps = sorted(CK["endpoints"].items(), key=lambda kv: kv[1]["err"])[:3]
            for sid, _ in eps:
                if time.time() > B_END - 5:
                    break
                a = np.load(os.path.join(out, "endpoints", "sector_%s.npy" % sid))
                z = run_opt(sec_fg, a2z(a), "smax", 5000.0, 300,
                            min(B_END, time.time() + CK["polish_reserve"] / 3), sid + "p", "B_polish")
                psi = sec_psi(z)
                np.save(os.path.join(out, "endpoints", "sector_%sp.npy" % sid), z2a(z))
                np.save(os.path.join(out, "endpoints", "sector_%sp_psi.npy" % sid), (psi / np.linalg.norm(psi)).reshape((4,) * 8))
                mx, errs = record(psi, "B_polish", sid + "p", "sector", {"from": sid, "beta": 5000})
                CK.setdefault("polished", {})[sid] = mx
            CK["polish_done"] = True; save_ck()

    # ---------------------------------------------------------------- Stage C
    if not CK.get("C_done"):
        allep = dict(CK["endpoints"]); allep.update({k + "p": {"err": v} for k, v in CK.get("polished", {}).items()})
        best2 = sorted(allep.items(), key=lambda kv: kv[1]["err"])[:2]
        CK.setdefault("released", {})
        for k_i, (sid, _) in enumerate(best2):
            if sid in CK["released"]:
                continue
            t_rem = C_END - time.time()
            if t_rem < 5:
                break
            per = t_rem / (len(best2) - k_i) / 2
            psi = np.load(os.path.join(out, "endpoints", "sector_%s_psi.npy" % sid)).reshape(-1)
            z = np.concatenate([psi.real, psi.imag])
            for beta in (320.0, 1280.0):
                z = run_opt(full_fg, z, "smax", beta, 100000, min(C_END, time.time() + min(180, per)), sid, "C")
            psi = z[:65536] + 1j * z[65536:]; psi /= np.linalg.norm(psi)
            save_npy("released_%s.npy" % sid, psi.reshape((4,) * 8))
            mx, errs = record(psi, "C", "rel_" + sid, "released", {"from": sid})
            CK["released"][sid] = mx; save_ck()
        CK["C_done"] = True; save_ck()

    # ---------------------------------------------------------------- summary
    eps = {k: v["err"] for k, v in CK["endpoints"].items()}
    below = {k: v for k, v in CK["endpoints"].items() if v["err"] < 0.70}
    bs = CK["best"]["sector"]["max_err"] if CK["best"]["sector"] else None
    br = CK["best"]["released"]["max_err"] if CK["best"]["released"] else None
    profiles = {}
    for k in below:
        pth = os.path.join(out, "endpoints", "sector_%s_psi.npy" % k)
        e = P.cut_errors(np.load(pth))
        profiles[k] = {"per_orbit": per_orbit(e), "flat_cuts": int((e < 1e-8).sum())}
    escaped = bool(below)
    summary = {"controls": CK.get("controls"), "screen": CK.get("A"), "wave2": CK.get("W"),
               "decision": CK.get("decision"), "endpoint_errors": eps, "polished": CK.get("polished"),
               "released": CK.get("released"), "best_in_sector": bs, "best_released": br,
               "any_below_0p70": escaped, "below_0p70_profiles": profiles, "best_overall": CK["best"]["overall"],
               "conclusion": [
                   ("Structured character lifts DID escape the 0.73 sector floor (best in-sector %.5f)." % bs) if escaped
                   else ("Structured character lifts did NOT escape the ~0.73 sector floor (best in-sector %s)." % bs),
                   "Finite pilot only, not an exclusion; incumbent 2*sqrt(3)-3 %s." %
                   ("beaten" if (CK["best"]["overall"]["max_err"] < CSTAR - 1e-9) else "not beaten")]}
    jdump(os.path.join(out, "summary.json"), summary)
    if CK["best"]["overall"] and not os.path.exists(os.path.join(out, "best_state.npy")):
        record(psi_seed, "final", "seed", "sector", {})
    log({"stage": "child", "event": "finished", "best_in_sector": bs, "best_released": br})


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--total-min", type=float, default=42.0)
    ap.add_argument("--out", default=HERE)
    ap.add_argument("--child", action="store_true")
    ap.add_argument("--t0", type=float, default=0.0)
    ap.add_argument("--deadline", type=float, default=0.0)
    ap.add_argument("--ppid", type=int, default=0)
    ap.add_argument("--dry", action="store_true")
    a = ap.parse_args()
    a.out = os.path.abspath(a.out)
    if a.child:
        child(a)
    else:
        supervise(a)
