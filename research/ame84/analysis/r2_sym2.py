"""Round 2: (i) is the odd coset of PGL(2,7) an LU symmetry of the 0.6527 state; (ii) are r1s3/r2s1 0.6527 states the
same LU class up to relabeling. Cost: ~10 LU-overlap runs x ~0.5-1 s, plus 2 x 40320 spectra matchings (~7 s each)."""
import glob, itertools, time, sys
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from r2_sym import spectra_key, A, Bst, SUBS, n
from lib import lu_overlap, apply_local, haar
rng = np.random.default_rng(12)
import importlib.util
spec = importlib.util.spec_from_file_location('r1s3', 'strategies/r1s3.py'); r1s3 = importlib.util.module_from_spec(spec); spec.loader.exec_module(r1s3)
G = [tuple(g) for g in r1s3._psl(7)]
cand = [tuple(c) for c in np.load('analysis/r2_psl_cands.npy')]
plain = [c for c in cand if np.linalg.norm(A - A.transpose(c)) < 1e-8]
print('candidates', len(cand), ' exact plain symmetries P_s psi = psi among them:', len(plain))
odd = [c for c in cand if c not in plain]
for c in odd[:3]:
    t = time.time()
    ov = lu_overlap(A, A.transpose(c), rng, restarts=5, iters=150)
    print('  odd-coset perm', c, 'max_U |<psi|U P psi>| = %.6f (%.1fs)' % (ov, time.time() - t), flush=True)
# (ii) alignment of r2s1 state to r1s3 state
KA, KB = spectra_key(A), spectra_key(Bst)
al = [s for s in itertools.permutations(range(n)) if all(KB[tuple(sorted(s[i] for i in S))] == KA[S] for S in SUBS if len(S) >= 2)]
print('relabelings s with spectra_B(sS) = spectra_A(S):', len(al))
best = 0
for s in al[:4]:
    # psi_B relabelled so that its party s[i] becomes party i
    Bp = Bst.transpose(s)
    ov = max(abs(np.vdot(A, Bp)), lu_overlap(A, Bp, rng, restarts=4, iters=150))
    best = max(best, ov)
    print('  align', s, 'LU overlap %.6f' % ov, flush=True)
