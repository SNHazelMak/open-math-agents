"""STRUCTURE round 6. (A) AME(6,4) hits of r6s1/r6s2 validations: LU invariant I(R) = 4096 tr[rho_R^{x3} P_sig] on all 15 R
(hexacode = 16 for every R and every relabeling, so any I != 16 proves non-hexacode), nnz, magnitude/phase alphabet.
(B) (8,4) round-6 endpoints (r6s1 s0/s1, r6s2 s0/s1, evo_seed-*) + parent r4s2 s0: cut-error concentration (which cuts, per-site incidence),
Shor-Laflamme A_j (sum over all j-subsets, A_0 = 1) and A(T) concentration, cut spectra, max local-basis IPR (effective support),
fingerprint perm symmetries + LU-overlap test, pairwise LU overlaps.
(C) r6s2 s1 support: additive-group test of the 1024-point support (Z4 digit -> F2^2), phase alphabet, cut-error bands vs support.
Cost estimates: per_set_A ~2 s/state; spectra 35 SVD(256) <1 s; max_ipr 2x<=150 sweeps x 8 tensordots(65536) ~5-15 s; lu_overlap ~5-10 s."""
import glob, itertools, sys, time
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from engine.core import Problem
from lib import inv3R, hexacode_state, lu_overlap, max_ipr
from r4_a84 import per_set_A

S3 = [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1)]
r2 = np.random.default_rng(7); sig = tuple(S3[i] for i in r2.integers(1, 6, 4))
cuts = [T for T in itertools.combinations(range(8), 4) if 0 in T]
subsets = [T for k in range(9) for T in itertools.combinations(range(8), k)]
mask = {T: sum(1 << i for i in T) for T in subsets}
perms = np.array(list(itertools.permutations(range(8))))
bits = (np.arange(256)[:, None] >> np.arange(8)) & 1
img = np.zeros((len(perms), 256), dtype=np.int64)
for i in range(8):
    img += bits[:, i][None, :] << perms[:, i][:, None]
small = np.array([1 <= bin(t).count('1') <= 4 for t in range(256)])


def cut_data(psi):
    errs, mins, spec = [], [], []
    for T in cuts:
        Tc = [j for j in range(8) if j not in T]
        M = psi.transpose(list(T) + Tc).reshape(256, 256)
        s = np.sort(np.linalg.svd(M, compute_uv=False) ** 2 * 256)[::-1]
        errs.append(np.linalg.norm(s - 1) / 16)  # Frobenius ||256 rho - I|| / 16 (proxy; engine metric printed separately)
        mins.append(s[-1]); spec.append(s)
    return np.array(errs), np.array(mins), np.array(spec)


def part_a():
    H, _ = hexacode_state()
    P6 = Problem(6, 4)
    files = sorted(glob.glob('runs/*r6s*validate*/state_n6_d4_*.npy'))
    Rs = list(itertools.combinations(range(6), 4))
    print('== (A) AME(6,4) I(R)*4096 over 15 R (hexacode: 16 everywhere)')
    print('   hexacode', sorted(set(np.round([inv3R(H, R, sig).real * 4096 for R in Rs], 3))))
    for f in files:
        s = np.load(f); s = s / np.linalg.norm(s)
        e = P6.metrics(s)['max_err']
        tag = f.replace('/', '\\').split('\\')[-2][9:] + ':' + f.split('_')[-1][:-4]
        if e > 1e-8:
            print(f'   {tag:38s} max_err {e:.2e} not AME'); continue
        v = np.round([inv3R(s, R, sig).real * 4096 for R in Rs], 3)
        a = np.abs(s).ravel() * 64; nz = a > 1e-6
        ph = np.angle(s.ravel() / s.ravel()[np.argmax(a)])
        alph = [q for q in (2, 4, 8, 16) if np.abs(np.exp(1j * q * ph[nz]) - 1).max() < 1e-6]
        vals, cnt = np.unique(v, return_counts=True)
        print(f'   {tag:38s} I-profile {dict(zip(vals.tolist(), cnt.tolist()))} nnz {nz.sum()} '
              f'|psi|*64 levels {sorted(set(np.round(a[nz], 3)))[:4]} phases mu_{alph[0] if alph else "none"}')


ST = {'r6s1_s0(0.506)': 'runs/20261210-013736_r6s1/state_n8_d4_s0.npy',
      'r4s2_s0(0.521)': 'runs/20261209-234632_r4s2/state_n8_d4_s0.npy',
      'r6s1_s1(0.618)': 'runs/20261210-013736_r6s1/state_n8_d4_s1.npy',
      'r6s2_s1(0.620)': 'runs/20261210-105948_r6s2/state_n8_d4_s1.npy',
      'r6s2_s0(0.670)': 'runs/20261210-105948_r6s2/state_n8_d4_s0.npy'}
for f in sorted(glob.glob('runs/*evo_seed*/state_n8_d4_*.npy')):
    ST[f.replace('/', '\\').split('\\')[-2].split('_')[-1]] = f


def part_b():
    P8 = Problem(8, 4)
    rng = np.random.default_rng(66)
    states, fps = {}, {}
    print('\n== (B) AME(8,4) endpoints')
    for k, f in ST.items():
        psi = np.load(f); psi = psi / np.linalg.norm(psi); states[k] = psi
        e = P8.cut_errors(psi)
        _, mins, spec = cut_data(psi)
        Aj, Aset = per_set_A(psi)
        order = np.argsort(e)[::-1]
        e2 = e ** 2
        print(f'\n-- {k}: max_err {e.max():.5f} min {e.min():.4f} mean {e.mean():.4f} CV {e.std()/e.mean():.3f} 2sum e^2 {2*e2.sum():.3f}')
        print('   top-5 cuts', [(cuts[i], round(float(e[i]), 4)) for i in order[:5]], ' bottom-3', [(cuts[i], round(float(e[i]), 4)) for i in order[-3:]])
        print(f'   share of sum e^2: top5 {e2[order[:5]].sum()/e2.sum():.3f} (uniform 0.143); #cuts within 2% of max {(e > 0.98*e.max()).sum()}')
        inc = [np.mean([e[i] for i in range(35) if (p in cuts[i]) == (0 in cuts[i])]) for p in range(8)]
        print('   mean err of cuts placing site p with site 0 (p=1..7):', np.round(inc[1:], 4).tolist())
        print('   A_j', np.round(Aj, 4).tolist())
        for kk in (2, 3, 4):
            vals = np.array([Aset[T] for T in subsets if len(T) == kk])
            top = sorted(((Aset[T], T) for T in subsets if len(T) == kk), reverse=True)[:3]
            print(f'   A{kk}(T): sum {vals.sum():.4f} CV {vals.std()/max(vals.mean(),1e-30):.3f} #<1e-4 {np.sum(vals<1e-4)}/{len(vals)} top {[(round(v,4),T) for v,T in top]}')
        # cut error vs A4 of the two halves: purity identity 256 tr rho_T^2 = sum_{S<=T} A(S)
        a4c = np.array([Aset[T] + Aset[tuple(j for j in range(8) if j not in T)] for T in cuts])
        print(f'   corr(cut err, A4(T)+A4(Tc)) {np.corrcoef(e, a4c)[0,1]:.3f}; min 256*lambda {mins.min():.4f}; near-null(<0.05) total {(spec<0.05).sum()}')
        a = np.abs(psi).ravel()
        print(f'   comp basis: nnz(>1e-8) {(a>1e-8).sum()}  1/IPR {1/(a**4).sum():.0f}')
        t = time.time(); ipr, _ = max_ipr(psi, rng, restarts=2, iters=150)
        print(f'   max_U IPR -> effective support 1/IPR {1/ipr:.0f} (AME needs > 256 nonzeros; uniform 65536)  {time.time()-t:.1f}s')
        fv = np.zeros(256)
        for T, v in Aset.items():
            fv[mask[T]] = v
        dev = np.abs(fv[img] - fv[None, :])[:, small].max(1)
        o = np.argsort(dev)[1:4]
        print('   best fingerprint perms (dev):', [(perms[g].tolist(), round(float(dev[g]), 4)) for g in o])
        fps[k] = (o, dev)
        if k in ('r6s1_s0(0.506)', 'r6s2_s1(0.620)'):
            for g in o[:2]:
                p = perms[g].tolist()
                t = time.time()
                ov = lu_overlap(psi, psi.transpose(p), rng, restarts=2, iters=100)
                oc = lu_overlap(psi, psi.transpose(p).conj(), rng, restarts=1, iters=100)
                print(f'   LU overlap under {p}: {ov:.4f} (with conj {oc:.4f}) {time.time()-t:.1f}s', flush=True)
    print('\n-- pairwise LU overlaps (identity start + 1 random)')
    for a_, b_ in [('r6s1_s0(0.506)', 'r4s2_s0(0.521)'), ('r6s1_s0(0.506)', 'r6s2_s1(0.620)'), ('r6s1_s1(0.618)', 'r6s2_s1(0.620)')]:
        t = time.time()
        print(f'   {a_} vs {b_}: {lu_overlap(states[a_], states[b_], rng, restarts=2, iters=100):.4f} {time.time()-t:.1f}s', flush=True)
    return states


def part_c(states):
    psi = states['r6s2_s1(0.620)']
    P8 = Problem(8, 4)
    flat = psi.ravel(); a = np.abs(flat)
    idx = np.nonzero(a > 1e-8)[0]
    print(f'\n== (C) r6s2_s1 support: {len(idx)} points; |psi|*32 levels {np.unique(np.round(a[idx]*32, 3))[:6]}')
    dig = np.array(np.unravel_index(idx, (4,) * 8)).T  # Z4 digits
    vec = np.zeros(len(idx), dtype=np.int64)
    for p in range(8):
        vec |= dig[:, p].astype(np.int64) << (2 * p)
    S = set(vec.tolist()); v0 = vec[0]
    sh = set((vec ^ v0).tolist())
    closed = all(((x ^ y) in sh) for x in list(sh)[:64] for y in list(sh)[:64])
    print(f'   support - v0 closed under XOR (sampled 64x64): {closed}; contains 0: {0 in sh}')
    ph = np.angle(flat[idx] / flat[idx[0]])
    alph = [q for q in (2, 4, 8, 16, 32) if np.abs(np.exp(1j * q * ph) - 1).max() < 1e-5]
    print(f'   phases relative: in mu_q for q = {alph or "none (generic)"}; magnitude CV {a[idx].std()/a[idx].mean():.3f}')
    e = P8.cut_errors(psi)
    bands = np.round(e, 3)
    for b in sorted(set(bands.tolist()), reverse=True):
        mem = [cuts[i] for i in range(35) if bands[i] == b]
        print(f'   band {b}: {len(mem)} cuts {mem}')


if __name__ == '__main__':
    t0 = time.time(); part_a(); st = part_b(); part_c(st); print('total %.1fs' % (time.time() - t0))
