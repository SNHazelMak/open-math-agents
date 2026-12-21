"""Validation of the torus B&B (run from research/ame84):
  python -B teams/.../c3-interval-bnb/validate.py > teams/.../c3-interval-bnb/validate.out
1. four-qubit Bezout control: interval B&B (python-flint arb) must exclude every real h for
   {h^3-h = 0, h^4-6h^2+1 = 0}  (identity (5h^3-29h)(h^3-h)+(4-5h^2)(h^4-6h^2+1) = 4).
2. exact Fourier data vs engine.core.Problem(8,4).metrics at random torus points (all 35 cuts).
3. negative control: at the 0127 witness, the 1-tori whose cut set I0\\{0127} vanishes identically
   (the exact circle of proof_claudeopus55_r2 section 4) must NOT be excluded for that subsystem,
   and the witness point must stay unresolved for the 11-orbit system TESTS\\{0127}.
"""
import sys
import time
from pathlib import Path

import numpy as np
from flint import arb

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[2]))
import torus_core as tc  # noqa: E402
import bnb_job as bj  # noqa: E402
from engine.core import Problem  # noqa: E402


def bezout_control():
    stack = [(arb(-4096), arb(4096))]
    boxes = 0
    while stack:
        lo, hi = stack.pop()
        boxes += 1
        h = arb((lo + hi) / 2, (hi - lo) / 2)  # ball enclosing [lo, hi]
        p1 = h ** 3 - h
        p2 = h ** 4 - 6 * h ** 2 + 1
        if (p1 > 0) or (p1 < 0) or (p2 > 0) or (p2 < 0):
            continue
        if hi - lo < arb(2) ** -40:
            raise AssertionError(f'Bezout control did not close near {lo}')
        mid = (lo + hi) / 2
        stack += [(lo, mid), (mid, hi)]
    print(f'[1] Bezout control CLOSED on [-4096,4096] with {boxes} arb boxes (|h|>4096: p2>0 trivially)')


def main():
    t = time.time()
    bezout_control()
    prob = Problem(8, 4)
    rng = np.random.default_rng(1)
    w = '0127'
    phi = tc.graph_vector(w)
    PA, PB, lab = tc.find_twist(phi)
    gens = tc.generators(PA, PB)
    print(f'[2] witness {w}: twist {lab}; generators {gens}')
    for gs in [(gens[0], gens[8]), (gens[1], gens[3], gens[9])]:
        t1 = time.time()
        d = len(gs)
        re_i, im_i = tc.fourier_coeffs(tc.components(phi, gs), d)
        c = tc.float_coeffs(re_i, im_i, d)
        mv = tc.mvectors(d)
        worst = 0
        for _ in range(3):
            th = rng.uniform(0, 2 * np.pi, d)
            F = tc.eval_F(c, mv, th[None])[0]
            ps = tc.state(phi, gs, th)
            e = prob.cut_errors(ps)
            worst = max(worst, abs(np.sqrt(max(F.max(), 0)) - e.max()))
            assert np.isclose(np.linalg.norm(ps), 1)
        nz4 = np.abs(c[:, (mv % 4 != 0).any(1)]).max()
        print(f'    torus {gs}: |sqrt(max F) - Problem max_err| <= {worst:.2e}; '
              f'max |c_m| with m not = 0 mod 4: {nz4:.1e}; coeff time {time.time() - t1:.1f}s')
        assert worst < 1e-9
    # [3] negative control
    sub = [tc.TESTS.index(x) for x in tc.I0 if x != '0127']
    sub11 = [i for i, x in enumerate(tc.TESTS) if x != '0127']
    found = 0
    for g in gens:
        re_i, im_i = tc.fourier_coeffs(tc.components(phi, (g,)), 1)
        c = tc.float_coeffs(re_i, im_i, 1)
        mv = tc.mvectors(1)
        ac = np.abs(c)
        zero_I0 = ac[sub].max() < 1e-12
        res = bj.run_bnb(c[sub11], mv, 1, 12, time.time() + 60)
        st = res['state']
        unres11 = sum(len(x) for x in st[5])
        line = f'    1-torus {g}: F_0127 coeffs {np.round(c[3][np.abs(c[3]) > 1e-12], 4).tolist()}; '
        line += f'I0\\0127 identically 0: {zero_I0}; unresolved leaves for 11 orbits: {unres11}'
        if zero_I0:
            found += 1
            res0 = bj.run_bnb(c[sub], mv, 1, 12, time.time() + 60)
            st0 = res0['state']
            un0 = sum(len(x) for x in st0[5])
            line += f'; I0\\0127 run: excluded leaves {sum(len(x) for x in st0[1])}, unresolved {un0}'
            assert un0 == 2 ** 12  # nothing excluded
        assert unres11 >= 1  # the witness point theta=0 itself
        res_all = bj.run_bnb(c, mv, 1, 12, time.time() + 60)
        assert sum(len(x) for x in res_all['state'][5]) == 0
        print(line + '; all 12 orbits: closed')
    print(f'    {found} generator(s) give the exact I0\\0127 circle')
    assert found >= 1
    print(f'PASS validate ({time.time() - t:.0f}s)')


if __name__ == '__main__':
    main()
