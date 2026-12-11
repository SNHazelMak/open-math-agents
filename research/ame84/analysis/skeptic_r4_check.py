"""Skeptic round 4: independent metric recompute of saved (8,4) states, and a test of whether r4s2's
continuous descent (the mechanism used on (8,4)) can solve any validation case from a NON-solution start."""
import itertools, json, sys, time, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.environ.setdefault("OMP_NUM_THREADS", "1")

R = 'runs/'


def rdm_err(psi, n, d, S):
    letters = 'abcdefghijklmnop'; up = 'ABCDEFGHIJKLMNOP'
    a = ''.join(letters[i] for i in range(n))
    b = ''.join(up[i] if i in S else letters[i] for i in range(n))
    out = ''.join(letters[i] for i in S) + ''.join(up[i] for i in S)
    rho = np.einsum(f'{a},{b}->{out}', psi, psi.conj(), optimize=True)
    D = d ** len(S); rho = rho.reshape(D, D)
    # err^2 = D tr(rho^2) - 1 (trace one); compute via purity to be independent of core's formula
    return np.sqrt(max(D * np.vdot(rho, rho).real - 1.0, 0.0))


def allerr(psi, n, d):
    psi = psi / np.linalg.norm(psi)
    k = n // 2
    cuts = [c for c in itertools.combinations(range(n), k) if (n % 2 or 0 in c)]
    return np.array([rdm_err(psi, n, d, list(c)) for c in cuts])


lb = [json.loads(l) for l in open('leaderboard.jsonl', encoding='utf-8')]
for run in ['20261209-230439_r4s2', '20261209-231753_r4s3']:
    for s in (0, 1):
        rec = [r for r in lb if r['run'] == run and r['seed'] == s and r['n'] == 8][0]
        psi = np.load(f'{R}{run}/state_n8_d4_s{s}.npy')
        e = allerr(psi, 8, 4)
        print(run, s, 'norm-1=%.1e' % abs(np.linalg.norm(psi) - 1), 'indep max %.6f mean %.6f' % (e.max(), e.mean()),
              'leaderboard max %.6f mean %.6f' % (rec.get('final_max_err', rec.get('max_err')), rec.get('final_mean_err', rec.get('mean_err', np.nan))),
              'A4proxy %.3f' % (2 * (e ** 2).sum()))

# r4s2 descent from random starts on validation positives (no graph seed, no archive)
from engine.core import Problem
from strategies import r4s2
from concurrent.futures import ThreadPoolExecutor
for (n, d) in [(4, 4), (6, 4), (5, 2)]:
    P = Problem(n, d)
    for seed in (4410, 4411):
        rng = np.random.default_rng(seed)
        x = P.random_state(rng).ravel()
        t0 = time.perf_counter()
        with ThreadPoolExecutor(1) as w:
            loss = r4s2._Loss(P, w)
            best = [None]
            keep = lambda z, u: None
            mid = time.perf_counter() + 3
            for stage, (tau, dl) in enumerate(((.085, mid), (.028, mid + 8))):
                x, u, g, why, cnt = r4s2._refine(loss, x, tau, dl, lambda m: None, keep, stage)
        me = P.metrics(x.reshape(P.shape))['max_err']
        print(f'r4s2 descent ({n},{d}) seed {seed}: max_err {me:.3e} why={why} |grad|={g:.1e} t={time.perf_counter()-t0:.1f}s')
