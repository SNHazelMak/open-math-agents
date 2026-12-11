"""STRUCTURE round 5, part C. (8,4): per-cut spectra of 256*rho_T on all 35 4|4 cuts (degeneracy pattern, equality across cuts),
LU-overlap tests of party-permutation symmetry for the equalised states, and a cross-state LU-invariant comparison.
(6,4): inv3R over all 15 4-subsets R (hexacode = 16 everywhere) and phase alphabet of uniform-magnitude hits.
Cost: 35 eigh(256) per state (<1 s); lu_overlap (8 sites x 65536, 2 restarts x <=200 sweeps) ~5-10 s each, ~12 of them."""
import itertools, sys, time
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from engine.core import Problem
from lib import inv3R, hexacode_state, lu_overlap

S3 = [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1)]
r2 = np.random.default_rng(7); sig = tuple(S3[i] for i in r2.integers(1, 6, 4))
ST = {'ex_s7(0.629)': 'runs/20261210-005827_exploit_r4/state_n8_d4_s7.npy',
      'ex_s0(0.630)': 'runs/20261210-001508_exploit_r4/state_n8_d4_s0.npy',
      'ex_s6(0.618)': 'runs/20261210-005218_exploit_r4/state_n8_d4_s6.npy',
      'ex_s1(0.730)': 'runs/20261210-002118_exploit_r4/state_n8_d4_s1.npy',
      'ex_s4(0.730)': 'runs/20261210-003336_exploit_r4/state_n8_d4_s4.npy',
      'r5s3_s1(0.7315)': 'runs/20261210-005137_r5s3/state_n8_d4_s1.npy',
      'r5s1_s1(0.855)': 'runs/20261210-000019_r5s1/state_n8_d4_s1.npy',
      'r4s2_s1(0.590)': 'runs/20261209-234859_r4s2/state_n8_d4_s1.npy'}
cuts = [T for T in itertools.combinations(range(8), 4) if 0 in T]


def spectra(psi):
    out = []
    for T in cuts:
        Tc = [j for j in range(8) if j not in T]
        M = psi.transpose(list(T) + Tc).reshape(256, 256)
        out.append(np.sort(np.linalg.svd(M, compute_uv=False) ** 2 * 256)[::-1])
    return np.array(out)


def permute(psi, p):
    return psi.transpose(p)


def part_84():
    rng = np.random.default_rng(55)
    sp = {}
    for k, f in ST.items():
        psi = np.load(f); psi = psi / np.linalg.norm(psi)
        S = spectra(psi); sp[k] = S
        spread = np.abs(S - S.mean(0)).max()
        lv = S[np.argmax(S[:, 0])]
        print(f'\n{k}: max over cuts of |spec - mean spec| = {spread:.2e}; worst-cut 256*eig: top {lv[:4].round(3)} '
              f'bottom {lv[-4:].round(4)}; #eig>1.5 {int((lv>1.5).sum())} #eig<0.5 {int((lv<0.5).sum())}; rank(>1e-6) {(lv>1e-6).sum()}')
        hist = np.histogram(S.mean(0), bins=[0, 0.05, 0.25, 0.5, 0.75, 1.25, 1.5, 2, 3, 5, 300])
        print('   mean-spectrum histogram', dict(zip([f'{b:g}' for b in hist[1][:-1]], hist[0].tolist())))
        if k.startswith(('ex_s7', 'ex_s1', 'r5s3')):
            for name, p in [('(01)', [1, 0, 2, 3, 4, 5, 6, 7]), ('8-cycle', [1, 2, 3, 4, 5, 6, 7, 0]),
                            ('(01)(23)(45)(67)', [1, 0, 3, 2, 5, 4, 7, 6])]:
                t = time.time()
                o = lu_overlap(psi, permute(psi, p), rng, restarts=2, iters=150)
                oc = lu_overlap(psi, permute(psi, p).conj(), rng, restarts=2, iters=150)
                print(f'   LU overlap with {name:18s} {o:.4f}   (with conj {oc:.4f})  {time.time()-t:.1f}s', flush=True)
    print('\nLU-invariant cut-spectrum multiset distances (sorted over cuts lexicographically):')
    keys = list(sp)
    srt = {k: np.sort(sp[k], axis=0) for k in keys}
    for a, b in itertools.combinations(keys, 2):
        print(f'   {a:16s} {b:16s} {np.abs(srt[a]-srt[b]).max():.3e}')


def part_64():
    H, _ = hexacode_state()
    st = {'hexacode': H,
          'r5s1_val_s0': np.load('runs/20261209-235455_r5s1_validate/state_n6_d4_s0.npy'),
          'r5s1_noseed_s500': np.load('runs/20261209-235507_r5s1_noseed/state_n6_d4_s500.npy'),
          'r5s2_s9': np.load('runs/20261210-000341_r5s2_validate/state_n6_d4_s9.npy'),
          'r5s3_s500': np.load('runs/20261210-003613_r5s3_validate_noseed/state_n6_d4_s500.npy'),
          'r5s3_s501': np.load('runs/20261210-003613_r5s3_validate_noseed/state_n6_d4_s501.npy')}
    Rs = list(itertools.combinations(range(6), 4))
    print('\n(6,4) inv3R*4096 over all 15 R (fixed sig):')
    for k, s in st.items():
        s = s / np.linalg.norm(s)
        v = np.array([inv3R(s, R, sig).real * 4096 for R in Rs])
        ph = np.angle(s.ravel() / s.ravel()[np.argmax(abs(s.ravel()))])
        nz = abs(s.ravel()) > 1e-9
        alph = {q: np.abs(np.exp(1j * q * ph[nz]) - 1).max() < 1e-6 for q in (2, 4, 8, 16)}
        print(f'   {k:18s} {np.round(v, 4).tolist()}  phases in mu_q: {alph}')


if __name__ == '__main__':
    t = time.time(); part_64(); part_84(); print('total %.1fs' % (time.time() - t))
