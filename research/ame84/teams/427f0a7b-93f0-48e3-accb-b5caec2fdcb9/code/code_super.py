"""Session 2 (team code): logical minimax in SUPER-codes of psi*'s code (subgroups of its stabilizer group).

psi*'s code C0 has stabilizer group S (13 signed generators, 3 logical qubits). For a nonzero functional f on
F2^13, S_f = ker f is an index-2 subgroup; its code is 16-dim and equals C0 (+) C0' where C0' is the code of S with
the sign of every generator i with f_i = 1 flipped. (Index 4: two functionals, 32 dims, 4 sign patterns.)
Every super-code contains psi*, has no new stabilizer elements (so never 'fatal'), and its cut errors are again
quartic in the logical amplitudes, with logical ops = Paulis on a 4-set commuting with S_f.
Commutation needs only symplectic vectors, so S_f generators are XORs of the (a,b) of S (signs irrelevant).

Phase A: invariants (weight enumerator of S_f + sorted per-cut normalizer sizes) for all 8191 functionals;
         one representative per invariant class is evaluated (classes are a cheap proxy for isomorphism).
Phase B: logical minimax in 16 dims for each representative: start at psi*'s logical coords + random restarts.
Phase C: leftover time -> random index-4 super-codes (32 dims).
Any code whose logical minimax < 2*sqrt(3)-3 - 1e-7 is logged as BELOW c, saved if engine-better, and released
to the full space (code_slice.release).

Usage (from research/ame84): python -B teams/<run>/code/code_super.py --minutes 43.5 --seed 2 --restarts 12
Writes in this folder only: best_state.npy, progress_s2.log, supercodes.jsonl, summary_s2.json.
"""
import os
import sys
import json
import time
import argparse
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import code_slice as cs  # noqa: E402

C_STAR, SHAPE, CUTS, GENS0, PROB = cs.C_STAR, cs.SHAPE, cs.CUTS, cs.GENS0, cs.PROB
NG = len(GENS0)


def sub_gens(fs):
    """Symplectic generators (a,b,0) of {s in S : f(s)=0 for all f in fs}; s indexed by 13-bit masks."""
    rows = [f for f in fs]
    basis = cs.kernel(rows, NG) if rows else [1 << i for i in range(NG)]
    out = []
    for m in basis:
        a = b = 0
        for i in range(NG):
            if (m >> i) & 1:
                a ^= GENS0[i][0]; b ^= GENS0[i][1]
        out.append((a, b, 0))
    return out


def invariant(gens):
    elems = [(0, 0)]
    for a, b, _ in gens:
        elems += [(x ^ a, y ^ b) for x, y in elems]
    wt = [0] * 9
    for a, b in elems:
        wt[len(cs.site_support(a, b))] += 1
    sizes = tuple(sorted(len(cs.normalizer_on(gens, c)) for c in CUTS))
    return (tuple(wt), sizes)


def super_basis(fs, rng):
    """Orthonormal basis of the code of ker(fs): direct sum over sign patterns of S."""
    blocks = []
    for pat in range(1 << len(fs)):
        flip = 0
        for j, f in enumerate(fs):
            if (pat >> j) & 1:
                flip ^= f
        gens = [(a, b, (k + 2 * ((flip >> i) & 1)) % 4) for i, (a, b, k) in enumerate(GENS0)]
        E, r = cs.code_basis(gens, rng)
        assert r == 8, r
        blocks.append(E)
    E = np.concatenate(blocks, axis=1)
    q, _ = np.linalg.qr(E)
    return q


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--minutes', type=float, default=43.5)
    ap.add_argument('--seed', type=int, default=2)
    ap.add_argument('--restarts', type=int, default=12)
    ap.add_argument('--restarts4', type=int, default=8)
    ap.add_argument('--smoke', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    deadline = t0 + 60 * args.minutes
    rng = np.random.default_rng(args.seed)
    tag = '_smoke2' if args.smoke else '_s2'
    logf = open(HERE / f'progress{tag}.log', 'a', buffering=1)
    recf = open(HERE / f'supercodes{tag}.jsonl', 'a', buffering=1)

    def log(msg):
        logf.write(f"[{time.time() - t0:8.1f}s] {msg}\n")

    best = {'err': np.inf}
    bname = 'best_state_smoke.npy' if args.smoke else 'best_state.npy'

    def save_if_better(psi, src):
        psi = psi.reshape(SHAPE) / np.linalg.norm(psi)
        e = PROB.metrics(psi)['max_err']
        if e < best['err'] - 1e-13:
            best['err'] = e; best['src'] = src
            tmp = HERE / (bname + '.tmp.npy')
            np.save(tmp, psi)
            os.replace(tmp, HERE / bname)
            log(f"SAVED {bname} max_err={e:.16f} from {src}")
        return e

    warm = np.load(cs.ROOT / 'evo' / 'best_state.npy').ravel()
    save_if_better(warm, 'evo/best_state.npy')
    shared = cs.ROOT / 'teams' / '427f0a7b-93f0-48e3-accb-b5caec2fdcb9' / 'shared_best.npy'
    if shared.exists():
        save_if_better(np.load(shared), 'shared_best.npy')
    log(f"incumbent {best['err']:.16f}; c={C_STAR:.16f}")
    # evo/best_state.npy is only LU-equivalent to the code state, so take psi* as C0's own logical optimum.
    E0, _ = cs.code_basis(GENS0, rng)
    R0, W0 = cs.cut_operators(GENS0, E0)
    e0, v0s, _ = cs.logical_minimax(R0, W0, rng, 6)
    psi_star = E0 @ v0s
    log(f"C0 logical optimum {e0:.16f} (engine {PROB.metrics(psi_star.reshape(SHAPE))['max_err']:.16f})")

    n_rel = [0]
    stats = dict(evaluated=0, below=0, best=np.inf, best_fs=None)
    hist_all = {}

    def evaluate(fs, restarts, label):
        E = super_basis(fs, rng)
        gens = sub_gens(fs)
        R, W = cs.cut_operators(gens, E)
        v0 = E.conj().T @ psi_star
        inside = float(np.linalg.norm(v0))
        x0s = [v0] + [v0 + 0.3 * (rng.normal(size=len(v0)) + 1j * rng.normal(size=len(v0))) for _ in range(2)]
        e, v, vals = cs.logical_minimax(R, W, rng, restarts, x0s)
        stats['evaluated'] += 1
        h = np.unique(np.round(vals, 6), return_counts=True)
        hl = list(zip(h[0].tolist(), h[1].tolist()))
        for val, cnt in hl:
            hist_all[val] = hist_all.get(val, 0) + cnt
        rec = dict(label=label, fs=list(fs), dim=E.shape[1], nops=len(R), err=float(e), psi_norm_in=inside,
                   start_psi=float(vals[0]) if vals else None, hist=hl[:12], t=round(time.time() - t0, 1))
        recf.write(json.dumps(rec) + '\n')
        if e < stats['best'] - 1e-12:
            stats['best'] = float(e); stats['best_fs'] = list(fs)
        if v is not None and e < C_STAR - 1e-7:
            stats['below'] += 1
            psi = E @ v
            eng = save_if_better(psi, f'{label} logical')
            log(f"BELOW c: {label} fs={list(fs)} logical {e:.14f} engine {eng:.14f}")
            if n_rel[0] < 5 and time.time() < deadline - 120:
                n_rel[0] += 1
                cs.release(psi, min(deadline - 30, time.time() + 420), log,
                           lambda p, s=label: save_if_better(p, f'release {s}'))
        return e, rec

    # Phase A: invariant classes of index-2 super-codes.
    order = rng.permutation(np.arange(1, 1 << NG)).tolist()
    classes = {}
    tA = time.time()
    for f in order:
        inv = invariant(sub_gens([f]))
        classes.setdefault(inv, []).append(f)
        if args.smoke and len(order) and time.time() - tA > 20:
            break
        if time.time() > t0 + 0.25 * (deadline - t0):
            log("phase A truncated by time")
            break
    reps = sorted(classes.items(), key=lambda kv: -len(kv[1]))
    log(f"PHASE A: {sum(len(v) for v in classes.values())} functionals in {len(classes)} invariant classes "
        f"({time.time() - tA:.1f}s); class sizes {[len(v) for _, v in reps][:40]}")
    for inv, fl in reps[:60]:
        recf.write(json.dumps(dict(phase='A', wt=inv[0], cut_sizes=inv[1], size=len(fl), rep=fl[0])) + '\n')

    # Phase B: one representative per class (largest classes first), 16-dim logical minimax.
    for k, (inv, fl) in enumerate(reps):
        if time.time() > deadline - 90:
            break
        e, rec = evaluate([fl[0]], args.restarts, f'idx2 class {k} (size {len(fl)})')
        if k % 10 == 0 or e < C_STAR + 1e-9:
            log(f"B {k}/{len(reps)} f={fl[0]} dim16 ops {rec['nops']} min {e:.12f} start {rec['start_psi']:.12f} "
                f"|E^+psi*|={rec['psi_norm_in']:.6f} hist {rec['hist'][:6]}")
        if args.smoke and k >= 1:
            break
    log(f"PHASE B done: evaluated {stats['evaluated']}, below c {stats['below']}, best {stats['best']:.14f}")

    # Phase C: random index-4 super-codes (32 dims).
    nC = 0
    while time.time() < deadline - 120:
        f1, f2 = (int(x) for x in rng.integers(1, 1 << NG, size=2))
        if f1 == f2:
            continue
        e, rec = evaluate([f1, f2], args.restarts4, f'idx4 {nC}')
        nC += 1
        log(f"C {nC} fs=({f1},{f2}) dim32 ops {rec['nops']} min {e:.12f} hist {rec['hist'][:6]}")
        if args.smoke:
            break

    top = sorted(hist_all.items())[:15]
    summ = dict(best_state_err=best['err'], best_src=best.get('src'), classes=len(classes),
                evaluated=stats['evaluated'], below_c=stats['below'], best_logical=stats['best'],
                best_fs=stats['best_fs'], idx4=nC, endpoint_values_low=top, seconds=time.time() - t0)
    with open(HERE / f'summary{tag}.json', 'w') as fh:
        json.dump(summ, fh, indent=1)
    log(f"DONE {summ}")


if __name__ == '__main__':
    main()
