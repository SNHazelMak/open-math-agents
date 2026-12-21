"""Certified branch-and-bound over Pauli-torus slices of the C3 domain (see torus_core.py).

For each slice (witness, generators G_1..G_d) we cover the box [0, 13/8]^d (13/8 > pi/2 = period)
by dyadic boxes.  For a box with centre t0 and half-width r (all coordinates), and each cut C,
    F_C(t0+D) >= F_C(t0) - r sum_k |dF_C/dt_k(t0)| - sum_m |c_m| (r |m|_1)^2 / 2 - slack
    F_C(t0+D) >= F_C(t0) - sum_m |c_m| min(2, r |m|_1) - slack
(|e^{ix}-1-ix| <= x^2/2, |e^{ix}-1| <= min(2,|x|)).  slack = 1e-9 (1 + sum_m |c_m| (1+|m|_1)) is
orders of magnitude above the float64 evaluation error of these <= 625-term sums.  A box is
EXCLUDED when max_C lb_C >= min(tau, Fmax(centre)/2), or at the deepest level when max_C lb_C > 0;
boxes at the deepest level with max_C lb_C <= 0 are UNRESOLVED.  Leaves are stored exactly as
(level, integer index) so the cover is checkable as a prefix-free dyadic partition.

Usage: python -B teams/.../c3-interval-bnb/bnb_job.py --budget 5100
Outputs (team folder): bnb.log, results.jsonl, leaves/<slug>.npz, coeffs/<slug>.npz,
partial.pkl (checkpoint of an interrupted slice), best_state.npy (best evaluated torus point).
"""
import argparse
import json
import os
import pickle
import sys
import time
from itertools import combinations
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[2]))  # research/ame84 for engine
import torus_core as tc  # noqa: E402

HI = 13.0 / 8.0
TAU = 0.25


def log(msg):
    with open(HERE / 'bnb.log', 'a') as f:
        f.write(time.strftime('%H:%M:%S ') + msg + '\n')


def slug(wit, gens, cuts_name):
    return f"{wit.replace('+', '_')}__{'-'.join(gens)}__{cuts_name}"


def level_consts(c, mv, r):
    ac = np.abs(c)
    l1 = np.abs(mv).sum(1).astype(float)
    rho = r * l1
    q1 = ac @ (rho ** 2 / 2)
    q0 = ac @ np.minimum(2.0, rho)
    slack = 1e-9 * (1 + ac @ (1 + l1))
    return q0, q1, slack


def bound_batch(c, mv, cgrad, idx, level, consts):
    w = HI / 2 ** level
    r = w / 2
    t0 = (idx + 0.5) * w
    Ephase = np.exp(1j * (t0 @ mv.T))
    F0 = (Ephase @ c.T).real
    gsum = np.zeros_like(F0)
    for g in cgrad:
        gsum += np.abs((Ephase @ g.T).real)
    q0, q1, slack = consts
    lb = np.maximum(F0 - r * gsum - q1, F0 - q0) - slack
    return F0, lb, t0


def run_bnb(c, mv, d, maxlevel, deadline, start=None):
    """Returns dict with leaves/unresolved/pending; resumable from `start`."""
    cgrad = [1j * mv[:, k][None, :] * c for k in range(d)]
    if start is None:
        pending = {0: np.zeros((1, d), np.int64)}
        acc_L, acc_I, acc_cut, acc_lb = [], [], [], []
        unres_L, unres_I = [], []
        best = (np.inf, None)
    else:
        pending, acc_L, acc_I, acc_cut, acc_lb, unres_L, unres_I, best = start
    children = np.array(list(np.ndindex(*(2,) * d)), np.int64)
    nevals = 0
    while pending:
        level = min(pending)
        boxes = pending.pop(level)
        consts = level_consts(c, mv, HI / 2 ** level / 2)
        nxt = []
        for s in range(0, len(boxes), 8192):
            if time.time() > deadline:
                pending[level] = boxes[s:]
                if nxt:
                    pending[level + 1] = np.concatenate([pending.get(level + 1, np.zeros((0, d), np.int64))] + nxt)
                return dict(done=False, state=(pending, acc_L, acc_I, acc_cut, acc_lb, unres_L, unres_I, best),
                            nevals=nevals)
            idx = boxes[s:s + 8192]
            F0, lb, t0 = bound_batch(c, mv, cgrad, idx, level, consts)
            nevals += len(idx)
            Fmax = F0.max(1)
            j = int(np.argmin(Fmax))
            if Fmax[j] < best[0]:
                best = (float(Fmax[j]), t0[j].copy())
            lbm = lb.max(1)
            arg = lb.argmax(1)
            ok = lbm >= np.minimum(TAU, Fmax / 2)
            if level >= maxlevel:
                ok = lbm > 0
                bad = ~ok
                unres_L.append(np.full(bad.sum(), level, np.int64))
                unres_I.append(idx[bad])
            else:
                sp = idx[~ok]
                if len(sp):
                    nxt.append((2 * sp[:, None, :] + children[None, :, :]).reshape(-1, d))
            acc_L.append(np.full(ok.sum(), level, np.int64))
            acc_I.append(idx[ok])
            acc_cut.append(arg[ok].astype(np.int8))
            acc_lb.append(lbm[ok])
        if nxt:
            pending[level + 1] = np.concatenate([pending.get(level + 1, np.zeros((0, d), np.int64))] + nxt)
    return dict(done=True, state=(pending, acc_L, acc_I, acc_cut, acc_lb, unres_L, unres_I, best), nevals=nevals)


def cat(lst, shape_tail, dtype):
    return np.concatenate(lst) if lst else np.zeros((0,) + shape_tail, dtype)


def slice_queue(gens_by_wit, maxd):
    """1-tori for all witnesses, then 3-tori: first a greedy pair-cover per witness (round robin),
    then the remaining triples, then 2-tori not yet contained in a finished 3-torus."""
    q = []
    for w, gens in gens_by_wit.items():
        for g in gens:
            q.append((w, (g,)))
    if maxd >= 3:
        covers = {}
        for w, gens in gens_by_wit.items():
            uncovered = set(combinations(range(len(gens)), 2))
            chosen = []
            for tri in combinations(range(len(gens)), 3):
                pairs = set(combinations(tri, 2))
                if pairs & uncovered:
                    gain = len(pairs & uncovered)
                    if gain == 3 or not uncovered - pairs:
                        chosen.append(tri)
                        uncovered -= pairs
            for tri in combinations(range(len(gens)), 3):
                if not uncovered:
                    break
                pairs = set(combinations(tri, 2))
                if pairs & uncovered:
                    chosen.append(tri)
                    uncovered -= pairs
            covers[w] = chosen
        for k in range(max(len(v) for v in covers.values())):
            for w, ch in covers.items():
                if k < len(ch):
                    q.append((w, tuple(gens_by_wit[w][i] for i in ch[k])))
        for w, gens in gens_by_wit.items():
            for tri in combinations(range(len(gens)), 3):
                if tri not in covers[w]:
                    q.append((w, tuple(gens[i] for i in tri)))
    return q


def save_atomic(path, arr):
    tmp = str(path) + '.tmp.npy'
    np.save(tmp, arr)
    os.replace(tmp, path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--budget', type=float, default=5100)
    ap.add_argument('--maxlevel', type=int, default=14)
    ap.add_argument('--maxd', type=int, default=3)
    ap.add_argument('--limit', type=int, default=0, help='max slices (smoke tests)')
    a = ap.parse_args()
    t_start = time.time()
    deadline = t_start + a.budget
    from engine.core import Problem
    prob = Problem(8, 4)
    (HERE / 'leaves').mkdir(exist_ok=True)
    (HERE / 'coeffs').mkdir(exist_ok=True)
    resf = HERE / 'results.jsonl'
    done = {}
    if resf.exists():
        for line in resf.read_text().splitlines():
            r = json.loads(line)
            done[r['slug']] = r['closed']
    log(f'start budget={a.budget} maxlevel={a.maxlevel} maxd={a.maxd}; {len(done)} slices already done')
    phis, twists, gens_by_wit = {}, {}, {}
    for w in tc.witness_names():
        phi = tc.graph_vector(w)
        PA, PB, lab = tc.find_twist(phi)
        gens = tc.generators(PA, PB)
        for g in gens:
            gv = tc.apply_gen(phi.astype(complex), g)
            assert np.allclose(tc.T_graph(gv, PA, PB), -1j * gv)
        phis[w], twists[w], gens_by_wit[w] = phi, lab, gens
    log('witnesses built; generators per witness: ' + json.dumps({w: g for w, g in gens_by_wit.items()}))
    best_err = np.inf
    bsp = HERE / 'best_state.npy'
    if bsp.exists():
        best_err = prob.metrics(np.load(bsp))['max_err']
    queue = slice_queue(gens_by_wit, a.maxd)
    partial = HERE / 'partial.pkl'
    nslices = 0
    stop = False
    for w, gens in queue:
        base = slug(w, gens, '')[:-2]
        if base + '__all' in done or done.get(base + '__I0', False):
            continue
        if time.time() > deadline or (a.limit and nslices >= a.limit):
            break
        nslices += 1
        d = len(gens)
        t0 = time.time()
        cpath = HERE / 'coeffs' / (base + '.npz')
        if cpath.exists():
            z = np.load(cpath)
            re_i, im_i = z['re'], z['im']
        else:
            comps = tc.components(phis[w], gens)
            re_i, im_i = tc.fourier_coeffs(comps, d)
            np.savez_compressed(cpath, re=re_i, im=im_i, d=d, cuts=np.array(tc.TESTS), gens=np.array(gens),
                                witness=w)
        call = tc.float_coeffs(re_i, im_i, d)
        mv = tc.mvectors(d)
        bad_freq = np.abs(call[:, (mv % 4 != 0).any(1)]).max() if d else 0
        t_coeff = time.time() - t0
        for cname, rows in (('I0', [tc.TESTS.index(x) for x in tc.I0]), ('all', list(range(12)))):
            sl = base + '__' + cname
            if sl in done:
                continue
            c = call[rows]
            start = None
            if partial.exists():
                with open(partial, 'rb') as fh:
                    psl, pstate = pickle.load(fh)
                if psl == sl:
                    start = pstate
                    log(f'resuming {sl} from checkpoint')
            tb = time.time()
            res = run_bnb(c, mv, d, a.maxlevel, deadline, start)
            pending, acc_L, acc_I, acc_cut, acc_lb, unres_L, unres_I, best = res['state']
            if not res['done']:
                with open(str(partial) + '.tmp', 'wb') as fh:
                    pickle.dump((sl, res['state']), fh)
                os.replace(str(partial) + '.tmp', partial)
                log(f'TIMEOUT in {sl}: checkpoint written ({sum(len(v) for v in pending.values())} pending boxes)')
                stop = True
                break
            L = cat(acc_L, (), np.int64)
            I = cat(acc_I, (d,), np.int64)
            lbs = cat(acc_lb, (), float)
            UL = cat(unres_L, (), np.int64)
            UI = cat(unres_I, (d,), np.int64)
            np.savez_compressed(HERE / 'leaves' / (sl + '.npz'), L=L, I=I, cut=cat(acc_cut, (), np.int8), lb=lbs,
                                UL=UL, UI=UI, hi=HI, maxlevel=a.maxlevel, tau=TAU, rows=np.array(rows))
            vol = float(np.sum(2.0 ** (-d * L.astype(float))))
            delta2 = float(lbs.min()) if len(lbs) else 0.0
            num_min = float(np.sqrt(max(best[0], 0)))
            rec = dict(slug=sl, witness=w, gens=list(gens), d=d, cuts=cname, closed=bool(len(UL) == 0),
                       leaves=int(len(L)), unresolved=int(len(UL)), volume_excluded=vol,
                       cert_min_err=float(np.sqrt(delta2)) if delta2 > 0 else 0.0,
                       tube_radius=float(np.sqrt(delta2)) / 32 if delta2 > 0 else 0.0,
                       numerical_min_err=num_min, argmin=[float(x) for x in best[1]],
                       freq_not_mult4=float(bad_freq), evals=res['nevals'],
                       t_coeff=round(t_coeff, 2), t_bnb=round(time.time() - tb, 2))
            with open(resf, 'a') as f:
                f.write(json.dumps(rec) + '\n')
            done[sl] = rec['closed']
            if partial.exists() and start is not None:
                partial.unlink()
            log(f"{sl}: closed={rec['closed']} leaves={rec['leaves']} unres={rec['unresolved']} "
                f"cert>={rec['cert_min_err']:.4f} nummin={num_min:.4f} t={rec['t_coeff']}+{rec['t_bnb']}s")
            if num_min < best_err - 1e-12:
                psi = tc.state(phis[w], gens, best[1])
                e = prob.metrics(psi)['max_err']
                if e < best_err:
                    best_err = e
                    save_atomic(bsp, psi / np.linalg.norm(psi))
                    log(f'best_state.npy updated: max_err {e:.6f} (Problem.metrics) at {sl} theta={best[1].tolist()}')
            if rec['closed']:
                break  # I0 closed implies the full system is excluded on this slice
        if stop:
            break
    log(f'stop after {time.time() - t_start:.0f}s')


if __name__ == '__main__':
    main()
