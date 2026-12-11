"""STRUCTURE round 6, part 2 (cheap, <15 s): exact fingerprint-automorphism group of the 0.506 basin (A(T) invariant under party
permutation, |dev| < 1e-6), its site orbits and its orbits on the 35 cuts vs cut errors; then part (C) of r6_struct.py for r6s2 s1."""
import itertools, sys
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from engine.core import Problem
from r4_a84 import per_set_A
import r6_struct as R

P8 = Problem(8, 4)
for tag, f in [('r6s1_s0', 'runs/20261210-013736_r6s1/state_n8_d4_s0.npy'), ('r4s2_s0', 'runs/20261209-234632_r4s2/state_n8_d4_s0.npy')]:
    psi = np.load(f); psi = psi / np.linalg.norm(psi)
    _, Aset = per_set_A(psi)
    fv = np.zeros(256)
    for T, v in Aset.items():
        fv[R.mask[T]] = v
    dev = np.abs(fv[R.img] - fv[None, :]).max(1)
    G = R.perms[dev < 1e-6]
    print(f'== {tag}: fingerprint automorphism group order {len(G)}')
    orb = {frozenset(int(g[i]) for g in G) for i in range(8)}
    print('   site orbits', sorted(sorted(o) for o in orb))
    # element orders / cycle types
    def ctype(p):
        seen, c = set(), []
        for i in range(8):
            if i in seen: continue
            j, L = i, 0
            while j not in seen:
                seen.add(j); j = p[j]; L += 1
            c.append(L)
        return tuple(sorted(c, reverse=True))
    from collections import Counter
    print('   cycle types', dict(Counter(ctype(g) for g in G)))
    e = P8.cut_errors(psi)
    key = lambda T: frozenset(T) if 0 in T else frozenset(set(range(8)) - set(T))
    cidx = {key(T): i for i, T in enumerate(R.cuts)}
    seen = set()
    for i, T in enumerate(R.cuts):
        if i in seen: continue
        o = sorted({cidx[key([int(g[t]) for t in T])] for g in G})
        seen |= set(o)
        print(f'   cut orbit size {len(o):2d}: errs {sorted(set(np.round(e[o], 4).tolist()))}  e.g. {R.cuts[o[0]]}')
psi = np.load('runs/20261210-105948_r6s2/state_n8_d4_s1.npy'); psi = psi / np.linalg.norm(psi)
R.part_c({'r6s2_s1(0.620)': psi})
