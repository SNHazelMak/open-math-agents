"""Session 2: certified B&B over the A-character phase 7-tori of the twelve graph witnesses.

See torus7.py for the slice, the exact data and the exact symmetry reduction.  Domain
D = [0,HI/2]^h x [0,HI]^(7-h), HI = 1609/256 > 2 pi, half dims {0,1,3} (+ dim 2 when every
coefficient is real, then F(-x) = F(x) and x -> -x - pi popcount(j+1) maps D to itself while
negating x_2).  Boxes are split round-robin (split s halves dim (s-1) mod 7); a box of generation g
has the shape fixed by g, so it is stored as (g, int16 index).  Box test (cuts of I0, then all 12 if
specified): for each cut C, with float slack 1e-9 (1 + sum|c|(1+|m|_1)),
    lb0 = F(t0) - sum_h 2|c_h| min(2, rho_h)
    lb1 = F(t0) - sum_k r_k |g_k(t0)| - sum_h 2|c_h| rho_h^2/2
    lb2 = lb1-style with Hessian:  - 1/2 sum r_j r_k |H_jk(t0)| - sum_h 2|c_h| rho_h^3/6
A box is EXCLUDED when max_C max(lb0,lb1,lb2) - slack > 0 (then no common zero of the cuts in it).
Breadth-first by generation; per-witness time slice = remaining / witnesses left; pending boxes at
the end of a slice are the OPEN region (saved).  Afterwards each witness file is re-proved on a sample
of leaves (lowest lb first, then random) in arb by check7.py, and the cover is checked exactly.

Phase 0 (optional, --s1check seconds): arb re-check of a random sample of session-1 leaf files.
Usage (from research/ame84):
  python -B teams/d864d0e9-fa93-4f0b-9511-88587025e4b4/c3-interval-bnb/bnb7_job.py --budget 5200
Outputs: bnb7.log, results7.jsonl, leaves7/<w>.npz, coeffs7/<w>.npz, check_s1.out, best_state.npy.
"""
import argparse
import contextlib
import json
import os
import random
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[2]))
import torus_core as tc  # noqa: E402
import torus7 as t7  # noqa: E402
import check7  # noqa: E402

HI = 1609 / 256
D = 7
BATCH = 16384


def log(msg):
    with open(HERE / 'bnb7.log', 'a') as f:
        f.write(time.strftime('%H:%M:%S ') + msg + '\n')


def save_atomic(path, arr):
    tmp = str(path) + '.tmp.npy'
    np.save(tmp, arr)
    os.replace(tmp, path)


def savez_atomic(path, **kw):
    tmp = str(path) + '.tmp.npz'
    np.savez_compressed(tmp, **kw)
    os.replace(tmp, path)


class Slice:
    def __init__(self, c0, mh, A, B):
        self.c0, self.mh, self.A, self.B = c0, mh, A, B
        nc = len(c0)
        mf = mh.astype(float)
        # stacked matrices: [F | grad_k (7) ] for cos and sin parts
        # F = c0 + 2 sum (A cos - B sin); d_k F = 2 sum m_k(-A sin - B cos)
        self.Wc = np.concatenate([2 * A.T] + [-2 * B.T * mf[:, k:k + 1] for k in range(D)], 1)
        self.Ws = np.concatenate([-2 * B.T] + [-2 * A.T * mf[:, k:k + 1] for k in range(D)], 1)
        pairs = [(j, k) for j in range(D) for k in range(j, D)]
        self.pairs = pairs
        # H_jk = -2 sum m_j m_k (A cos - B sin)
        self.Hc = np.concatenate([-2 * A.T * (mf[:, j] * mf[:, k])[:, None] for j, k in pairs], 1)
        self.Hs = np.concatenate([2 * B.T * (mf[:, j] * mf[:, k])[:, None] for j, k in pairs], 1)
        self.ac = 2 * np.hypot(A, B)  # (nc, nh)
        l1 = np.abs(mh).sum(1)
        self.slack = 1e-9 * (1 + np.abs(c0) + self.ac @ (1 + l1))
        self.nc = nc

    def consts(self, g):
        L = check7.levels(g)
        w = np.array([HI / 2 ** l for l in L])
        r = w / 2
        rho = np.abs(self.mh) @ r
        q0 = self.ac @ np.minimum(2.0, rho)
        q1 = self.ac @ (rho ** 2 / 2)
        q3 = self.ac @ (rho ** 3 / 6)
        rr = np.array([r[j] * r[k] * (1 if j == k else 2) for j, k in self.pairs])
        return w, r, q0, q1, q3, rr

    def bound(self, idx, consts):
        w, r, q0, q1, q3, rr = consts
        t0 = (idx + 0.5) * w
        ph = t0 @ self.mh.T
        cs, sn = np.cos(ph), np.sin(ph)
        Y = cs @ self.Wc + sn @ self.Ws
        nc = self.nc
        F0 = self.c0[None, :] + Y[:, :nc]
        G = Y[:, nc:].reshape(len(idx), D, nc)
        lin = np.einsum('bkc,k->bc', np.abs(G), r)
        lb = np.maximum(F0 - q0, F0 - lin - q1) - self.slack
        lbm = lb.max(1)
        need = lbm <= 0
        if need.any():
            Hm = (cs[need] @ self.Hc + sn[need] @ self.Hs).reshape(int(need.sum()), len(self.pairs), nc)
            quad = np.einsum('bpc,p->bc', np.abs(Hm), rr) / 2
            lb2 = F0[need] - lin[need] - quad - q3 - self.slack
            lb[need] = np.maximum(lb[need], lb2)
            lbm = lb.max(1)
        return F0, lb, lbm, t0


def run_witness(w, phi, prob, deadline, best, rows_name='I0', pcap=12_000_000):
    t_start = time.time()
    gens, lab = t7.a_generators(phi)
    cpath = HERE / 'coeffs7' / f'{w.replace("+", "_")}.npz'
    comps, mv, re_i, im_i = t7.exact_coeffs(phi, gens)
    savez_atomic(cpath, mv=mv, re=re_i, im=im_i, gens=np.array(gens), cuts=np.array(tc.TESTS))
    c0all, mh, Aall, Ball, z, half = t7.half_coeffs(mv, re_i, im_i)
    real = not im_i.any()
    half_dims = (0, 1, 2, 3) if real else (0, 1, 3)
    zero_cuts = [tc.TESTS[i] for i in range(12) if re_i[i, z] == 2 ** 36 and not np.delete(re_i[i], z).any()
                 and not im_i[i].any()]
    if rows_name == 'I0':
        rows = [tc.TESTS.index(x) for x in tc.I0]
    elif rows_name.startswith('not'):
        rows = [i for i in range(12) if tc.TESTS[i] != rows_name[3:]]
    else:
        rows = list(range(12))
    sl = Slice(c0all[rows], mh, Aall[rows], Ball[rows])
    # start: generation 4, dims 0..3 at level 1; keep lower half in half_dims
    pend = np.array([[0, 0, j, 0, 0, 0, 0] for j in ((0,) if 2 in half_dims else (0, 1))], np.int16)
    g = 4
    leaves_g, leaves_i, leaves_c, leaves_lb = [], [], [], []
    nev = 0
    vol_ex = 0.0
    while len(pend) and time.time() < deadline:
        consts = sl.consts(g)
        nxt = []
        done_to = len(pend)
        for s in range(0, len(pend), BATCH):
            if time.time() > deadline:
                done_to = s
                break
            idx = pend[s:s + BATCH].astype(np.int64)
            F0, lb, lbm, t0 = sl.bound(idx, consts)
            nev += len(idx)
            Fmax = F0.max(1)
            j = int(np.argmin(Fmax))
            if Fmax[j] < best['F']:
                best.update(F=float(Fmax[j]), x=t0[j].copy(), w=w, comps=comps)
            ok = lbm > 0
            if ok.any():
                leaves_g.append(np.full(int(ok.sum()), g, np.int16))
                leaves_i.append(idx[ok].astype(np.int16))
                leaves_c.append(np.array(rows)[lb[ok].argmax(1)].astype(np.int8))
                leaves_lb.append(lbm[ok])
                vol_ex += ok.sum() / 2.0 ** g
            sp = idx[~ok]
            if len(sp):
                k = g % D  # split number g+1 halves dim g mod 7
                a = sp.copy()
                a[:, k] *= 2
                b = a.copy()
                b[:, k] += 1
                nxt.append(np.concatenate([a, b]).astype(np.int16))
        rest = pend[done_to:]
        nxtarr = np.concatenate(nxt) if nxt else np.zeros((0, D), np.int16)
        if done_to < len(pend):  # timed out mid-generation: open region = rest (gen g) + children (gen g+1)
            open_g = np.concatenate([np.full(len(rest), g, np.int16), np.full(len(nxtarr), g + 1, np.int16)])
            open_i = np.concatenate([rest, nxtarr])
            pend = None
            break
        log(f'  {w} gen {g}: evaluated {len(pend)}, excluded so far vol {vol_ex * 2 ** len(half_dims):.6f}, '
            f'next {len(nxtarr)}')
        pend = nxtarr
        g += 1
        if len(pend) > pcap:
            log(f'  {w}: pending {len(pend)} > cap, stop splitting')
            break
    if pend is not None:
        open_g = np.full(len(pend), g, np.int16)
        open_i = pend
    LG = np.concatenate(leaves_g) if leaves_g else np.zeros(0, np.int16)
    LI = np.concatenate(leaves_i) if leaves_i else np.zeros((0, D), np.int16)
    LC = np.concatenate(leaves_c) if leaves_c else np.zeros(0, np.int8)
    LB = np.concatenate(leaves_lb) if leaves_lb else np.zeros(0)
    savez_atomic(HERE / 'leaves7' / f'{w.replace("+", "_")}.npz', LG=LG, LI=LI, cut=LC, lb=LB, OG=open_g,
                 OI=open_i, hi_num=1609, hi_den=256, half_dims=np.array(half_dims), rows=np.array(rows))
    frac = vol_ex * 2 ** len(half_dims)
    rec = dict(witness=w, twist=list(map(str, lab)), gens=list(gens), real=real, half_dims=list(half_dims),
               cuts=rows_name, identically_zero_cuts=zero_cuts, leaves=int(len(LG)), open_boxes=int(len(open_g)),
               excluded_fraction=frac, open_fraction=1 - frac,
               max_generation=int(max(LG.max() if len(LG) else 0, open_g.max() if len(open_g) else 0)),
               min_leaf_lb_e2=float(LB.min()) if len(LB) else None, evals=nev,
               origin_box_open=bool(((open_i == 0).all(1)).any()),
               origin_F=[float(v) for v in t7.eval_F(c0all, mh, Aall, Ball, np.zeros(D))[0]],
               seconds=round(time.time() - t_start, 1))
    return rec, (mv, re_i, im_i, z, half, LG, LI, LC, LB, open_g, open_i, half_dims)


def arb_check(w, data, nsample, tmax):
    mv, re_i, im_i, z, half, LG, LI, LC, LB, OG, OI, half_dims = data
    t0 = time.time()
    allg = np.concatenate([LG, OG]).astype(np.int64)
    alli = np.concatenate([LI, OI]).astype(np.int64)
    vol = check7.cover_volume_ok(allg, alli, half_dims)
    cover = (vol == 1)
    overlap_ok = check7.no_overlap(allg, alli) if len(allg) <= 300_000 else None
    mh = mv[half]
    order = list(np.argsort(LB)[: nsample // 2])
    so = set(order)
    rest = [i for i in range(len(LB)) if i not in so] if len(LB) < 200000 else \
        [int(i) for i in np.random.default_rng(0).integers(0, len(LB), nsample)]
    random.Random(1).shuffle(rest)
    order += rest[: nsample - len(order)]
    nok, worst = 0, None
    for i in order:
        if time.time() - t0 > tmax:
            break
        r = int(LC[i])
        c0 = check7.exact_c0(re_i[r, z])
        lb = check7.leaf_lb(c0, mh, re_i[r, half], im_i[r, half], int(LG[i]), LI[i])
        assert lb > 0, (w, int(LG[i]), LI[i].tolist(), lb)
        nok += 1
        worst = lb if worst is None else min(worst, lb)
    return dict(witness=w, cover_volume_exact_1=bool(cover), no_overlap=overlap_ok, arb_leaves_ok=nok,
                arb_min_lb=worst, seconds=round(time.time() - t0, 1))


def s1_check(tmax, nfiles):
    import check_leaves as cl
    files = sorted((HERE / 'leaves').glob('*.npz'))
    random.Random(2).shuffle(files)
    t0 = time.time()
    out = HERE / 'check_s1.out'
    n = 0
    with open(out, 'a') as fh, contextlib.redirect_stdout(fh):
        print(f'session-2 arb re-check of a random sample (seed 2) of {len(files)} session-1 leaf files')
        for f in files[:nfiles]:
            if time.time() - t0 > tmax:
                break
            z = np.load(f)
            base = f.stem.rsplit('__', 1)[0]
            cz = np.load(HERE / 'coeffs' / (base + '.npz'))
            d = int(cz['d'])
            rows = list(z['rows'])
            ok, why = cl.cover_ok(z['L'], z['I'], z['UL'], z['UI'], d)
            assert ok, (f.name, why)
            from flint import arb
            mvv = tc.mvectors(d)
            scale = arb(2) ** (-24 - 4 * d)
            cc = (5 ** d - 1) // 2
            mins = []
            for l, i, cut in zip(z['L'], z['I'], z['cut']):
                r = rows[int(cut)]
                cre = [arb(int(x)) * scale for x in cz['re'][r]]
                cim = [arb(int(x)) * scale for x in cz['im'][r]]
                cre[cc] -= 1
                lb = cl.leaf_lb(cre, cim, mvv, int(l), i)
                assert lb > 0, (f.name, int(l), i.tolist())
                mins.append(float(lb))
            n += 1
            print(f'{f.name}: {why}; {len(mins)} leaves arb-verified, min lb {min(mins):.4g}', flush=True)
        print(f'PASS: {n} session-1 slice files fully arb-verified in {time.time() - t0:.0f}s')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--budget', type=float, default=5200)
    ap.add_argument('--s1check', type=float, default=420)
    ap.add_argument('--checktime', type=float, default=40, help='arb seconds per witness')
    ap.add_argument('--nsample', type=int, default=60)
    ap.add_argument('--witnesses', default='all')
    ap.add_argument('--cuts', default='all', help='all | I0 | not<cut> (negative control)')
    a = ap.parse_args()
    T0 = time.time()
    end = T0 + a.budget
    (HERE / 'leaves7').mkdir(exist_ok=True)
    (HERE / 'coeffs7').mkdir(exist_ok=True)
    from engine.core import Problem
    prob = Problem(8, 4)
    log(f'start budget={a.budget} s1check={a.s1check}')
    if a.s1check > 0:
        try:
            s1_check(a.s1check, 10_000)
        except Exception as e:  # noqa: BLE001
            log(f's1 check FAILED: {e!r}')
        log(f's1 check done at {time.time() - T0:.0f}s (see check_s1.out)')
    wits = tc.witness_names() if a.witnesses == 'all' else a.witnesses.split(',')
    best = dict(F=np.inf)
    bsp = HERE / 'best_state.npy'
    best_err = prob.metrics(np.load(bsp))['max_err'] if bsp.exists() else np.inf
    for n, w in enumerate(wits):
        left = len(wits) - n
        tw = (end - time.time()) / left
        reserve = a.checktime + 15
        deadline = time.time() + max(tw - reserve, 10)
        phi = tc.graph_vector(w)
        try:
            rec, data = run_witness(w, phi, prob, deadline, best, a.cuts)
        except Exception as e:  # noqa: BLE001
            log(f'{w}: FAILED {e!r}')
            continue
        try:
            rec['arb'] = arb_check(w, data, a.nsample, a.checktime)
        except Exception as e:  # noqa: BLE001
            rec['arb'] = f'FAILED {e!r}'
        with open(HERE / 'results7.jsonl', 'a') as f:
            f.write(json.dumps(rec) + '\n')
        log(f"{w}: excluded {rec['excluded_fraction']:.6f} of its 7-torus ({rec['leaves']} leaves, "
            f"{rec['open_boxes']} open boxes, gen<= {rec['max_generation']}), zero cuts {rec['identically_zero_cuts']}, "
            f"arb {rec['arb']}, {rec['seconds']}s")
        if 'x' in best and np.sqrt(max(best['F'], 0)) < best_err - 1e-12:
            psi = t7.state(best['comps'], best['x'])
            e = prob.metrics(psi)['max_err']
            log(f'best torus centre so far: {best["w"]} max_err {e:.6f} (Problem.metrics; I0-only F {best["F"]:.6f})')
            if e < best_err:
                best_err = e
                save_atomic(bsp, psi / np.linalg.norm(psi))
                log(f'best_state.npy updated: {e:.6f} at {best["w"]} x={best["x"].tolist()}')
    log(f'stop after {time.time() - T0:.0f}s')


if __name__ == '__main__':
    main()
