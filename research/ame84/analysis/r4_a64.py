"""STRUCTURE round 4: round-4 AME(6,4) hits vs hexacode (I = 4096 tr[rho_R^{x3} P_sig], hexacode = 16 for all relabelings),
support / max_U IPR, and first-order tangent nullity for one non-hexacode r4s3 (non-linear OA) hit.
Cost: inv ~10 ms/state; max_ipr ~3 s/state; tangent nullity ~20-40 s (reuses r3_a64.tangent_nullity)."""
import glob, time, sys
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from lib import hexacode_state, inv3R, max_ipr
from r3_a64 import P6, sig, tangent_nullity


def main():
    H, _ = hexacode_state()
    states = {'hexacode': H}
    for f in sorted(glob.glob('runs/*_r4s*/state_n6_d4_*.npy')):
        s = np.load(f); s = s / np.linalg.norm(s)
        states[f.split('\\')[-2][9:] + ':' + f.split('_')[-1][:-4]] = s
    rng = np.random.default_rng(4)
    res = {}
    for k, s in states.items():
        e = P6.metrics(s)['max_err']
        if e > 1e-8:
            print('%-30s max_err %.2e (not AME, skipped)' % (k, e)); continue
        v = inv3R(s, (0, 1, 2, 3), sig).real * 4096
        nnz = (abs(s) > 1e-6).sum()
        m, _ = max_ipr(s, rng, restarts=2, iters=150)
        print('%-30s max_err %.1e  inv %8.4f  nnz %4d  maxU_IPR*64 %.4f' % (k, e, v, nnz, m * 64), flush=True)
        res[k] = v
    pick = [k for k, v in res.items() if abs(v - 16) > 0.5 and 'r4s3' in k][:1]
    for k in pick:
        t = time.time(); ev = tangent_nullity(states[k])
        nul = int((ev < 1e-6).sum())
        print('tangent %-24s nullity %d -> mod-LU dim %d; ev[nul-1:nul+3] %s (%.1fs)' % (
            k, nul, nul - 91, ev[max(nul - 1, 0):nul + 3].round(6), time.time() - t), flush=True)


if __name__ == '__main__':
    main()
