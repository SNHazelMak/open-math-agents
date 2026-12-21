"""Independent checker for the torus B&B leaves (python-flint arb ball arithmetic).

For each checked slice (leaves/<slug>.npz with coeffs/<base>.npz):
  * cover: (level, index) leaves + unresolved boxes form a prefix-free dyadic family whose
    volumes sum to exactly 1 (integer arithmetic) => a partition of [0, 13/8]^d (13/8 > pi/2,
    the exact period of every cut error in every coordinate);
  * every excluded leaf: with exact dyadic coefficients c_m = Ksum 2^{-24-4d} - [m=0] as arb,
    the recorded cut C satisfies  inf_{box} F_C > 0, proved by either
      (a) mean-value form  F(t0) + sum_k dF/dt_k(box) [-r, r]  with dF over the box ball, or
      (c) zeroth order F(t0) - sum_m |c_m| min(2, r|m|_1) (added in session 2), or
      (b) the job's Taylor bound F(t0) - r sum|grad(t0)| - sum|c_m|(r|m|_1)^2/2, all in arb.
Usage (from research/ame84):  python -B teams/.../c3-interval-bnb/check_leaves.py [--max-slices N] [--seed S]
"""
import argparse
import random
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import arb

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import torus_core as tc  # noqa: E402

HI = Fraction(13, 8)


def cover_ok(L, I, UL, UI, d):
    boxes = set()
    for l, i in zip(list(L) + list(UL), [tuple(x) for x in I] + [tuple(x) for x in UI]):
        boxes.add((int(l), tuple(int(v) for v in i)))
    if len(boxes) != len(L) + len(UL):
        return False, 'duplicate'
    maxl = max(l for l, _ in boxes)
    vol = sum(1 << (d * (maxl - l)) for l, _ in boxes)
    if vol != 1 << (d * maxl):
        return False, f'volume {vol} != {1 << (d * maxl)}'
    for l, i in boxes:
        if any(not (0 <= v < 2 ** l) for v in i):
            return False, 'index out of range'
        for k in range(1, l + 1):
            if (l - k, tuple(v >> k for v in i)) in boxes:
                return False, 'overlap'
    return True, 'partition'


def leaf_lb(cre, cim, mv, level, idx):
    """Rigorous lower bound (arb) of F over the box; cre/cim lists of exact arb coefficients."""
    w = HI / 2 ** level
    mids = [arb(float((2 * int(i) + 1) * w / 2)) for i in idx]  # dyadic: exact
    rad = arb(float(w / 2))
    boxb = [arb(float((2 * int(i) + 1) * w / 2), float(w / 2)) for i in idx]
    d = len(idx)
    F0 = arb(0)
    g0 = [arb(0)] * d
    gb = [arb(0)] * d
    absc_quad = arb(0)
    absc_zero = arb(0)
    for (a, b), m in zip(zip(cre, cim), mv):
        if a == 0 and b == 0:
            continue
        ph = sum((int(mk) * t for mk, t in zip(m, mids)), arb(0))
        cs, sn = ph.cos(), ph.sin()
        F0 += a * cs - b * sn
        phb = sum((int(mk) * t for mk, t in zip(m, boxb)), arb(0))
        csb, snb = phb.cos(), phb.sin()
        # d/dt_k Re(c e^{i m.t}) = -m_k (a sin + b cos)
        for k in range(d):
            if m[k]:
                g0[k] = g0[k] - int(m[k]) * (a * sn + b * cs)
                gb[k] = gb[k] - int(m[k]) * (a * snb + b * csb)
        rho = rad * int(np.abs(m).sum())
        absc_quad += (a * a + b * b).sqrt() * rho * rho / 2
        absc_zero += (a * a + b * b).sqrt() * (rho if rho < 2 else arb(2))
    lb_a = F0
    for k in range(d):
        lb_a -= abs(gb[k]) * rad
    lb_b = F0 - absc_quad
    for k in range(d):
        lb_b -= abs(g0[k]) * rad
    lb_c = F0 - absc_zero
    return max(lb_a.lower(), lb_b.lower(), lb_c.lower())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-slices', type=int, default=0)
    ap.add_argument('--seed', type=int, default=0)
    a = ap.parse_args()
    files = sorted((HERE / 'leaves').glob('*.npz'))
    if a.max_slices:
        random.Random(a.seed).shuffle(files)
        files = files[:a.max_slices]
    total_leaves = 0
    worst = None
    for f in files:
        z = np.load(f)
        base = f.stem.rsplit('__', 1)[0]
        cz = np.load(HERE / 'coeffs' / (base + '.npz'))
        d = int(cz['d'])
        rows = list(z['rows'])
        L, I, UL, UI = z['L'], z['I'], z['UL'], z['UI']
        ok, why = cover_ok(L, I, UL, UI, d)
        assert ok, (f.name, why)
        mv = tc.mvectors(d)
        scale = arb(2) ** (-24 - 4 * d)
        c0 = (5 ** d - 1) // 2
        nlb = []
        for l, i, cut in zip(L, I, z['cut']):
            r = rows[int(cut)]
            cre = [arb(int(x)) * scale for x in cz['re'][r]]
            cim = [arb(int(x)) * scale for x in cz['im'][r]]
            cre[c0] -= 1
            lb = leaf_lb(cre, cim, mv, int(l), i)
            assert lb > 0, (f.name, int(l), i.tolist(), float(lb))
            nlb.append(float(lb))
        total_leaves += len(L)
        m = min(nlb) if nlb else None
        if m is not None and (worst is None or m < worst[0]):
            worst = (m, f.name)
        print(f'{f.name}: {why}; {len(L)} excluded leaves verified (min arb lb of e^2 {m:.4g}); '
              f'{len(UL)} unresolved')
    print(f'PASS: {len(files)} slice files, {total_leaves} leaves verified; '
          f'weakest leaf lb(e^2) {worst[0]:.4g} in {worst[1]}' if worst else 'nothing checked')


if __name__ == '__main__':
    main()
