"""r6s2 diagnostics (rule F): per-cut error spread, Schmidt-rank deficit, 2*sum err^2, support size, and per-restart
endpoints from the trajectory of runs/<run>/ (usage: py analysis/r6s2_diag.py <run_dir>)."""
import json, sys, pathlib
import numpy as np
sys.path.insert(0, '.')
from engine.core import Problem

run = pathlib.Path(sys.argv[1])
P = Problem(8, 4)
for s in (0, 1):
    psi = np.load(run / f'state_n8_d4_s{s}.npy')
    errs = P.cut_errors(psi)
    nnz = int((np.abs(psi) > 1e-9).sum())
    defs, mins = [], []
    for cut in P.cuts:
        lam = np.linalg.svd(P.flatten(psi, cut), compute_uv=False) ** 2
        defs.append(int((256 * lam < 0.05).sum()))
        mins.append(float(256 * lam.min()))
    print(f's{s}: max_err={errs.max():.6f} min={errs.min():.6f} mean={errs.mean():.6f} 2sum(e^2)={2*(errs**2).sum():.4f} '
          f'nnz={nnz} near-null(256lam<0.05) per cut min/max/total={min(defs)}/{max(defs)}/{sum(defs)} '
          f'min 256lam={min(mins):.3g}')
    print('   sorted cut errors:', np.round(np.sort(errs), 4).tolist())
    ends = []
    sup, newc = 0, 0
    for line in open(run / f'traj_n8_d4_s{s}.jsonl'):
        r = json.loads(line)
        if 'supports' in r:
            sup = r['supports']
        if r.get('end'):
            ends.append((r['restart'], r['class'], round(r['max_err'], 4), round(r.get('sum2', float('nan')), 4), r['t']))
    print('   restart endpoints (restart, support, max_err, 2sum e^2, t):', ends, 'distinct supports:', sup)
