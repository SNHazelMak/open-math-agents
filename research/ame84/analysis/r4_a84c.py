"""STRUCTURE round 4: test the near-symmetry pi = (0 6)(1 5)(4 7) of r4s2 s0 suggested by the A(T) fingerprint (dev 1.7e-3).
Compare marginal spectra of rho_T and rho_{pi T} for all |T| <= 4, then LU overlap with 8 restarts. Cost ~1 min."""
import itertools, sys, time
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from lib import lu_overlap
from r4_a84 import RUN


def spec(psi, T):
    Tc = [j for j in range(8) if j not in T]
    M = psi.transpose(list(T) + Tc).reshape(4 ** len(T), -1)
    return np.sort(np.linalg.eigvalsh(M @ M.conj().T))


def main():
    pi = np.array([6, 5, 2, 3, 7, 1, 0, 4])
    psi = np.load(f'{RUN}/state_n8_d4_s0.npy'); psi = psi / np.linalg.norm(psi)
    for k in (2, 3, 4):
        devs = [np.abs(spec(psi, T) - spec(psi, tuple(sorted(pi[list(T)])))).max() * 4 ** k
                for T in itertools.combinations(range(8), k)]
        print(f'|T|={k}: max |d^k(spec rho_T - spec rho_piT)| = {max(devs):.2e}, median {np.median(devs):.2e}')
    phi = psi.transpose(np.argsort(pi))
    rng = np.random.default_rng(8)
    t = time.time()
    print('LU overlap (8 restarts, 300 it):', round(lu_overlap(psi, phi, rng, restarts=8, iters=300), 5), f'{time.time() - t:.1f}s')
    print('LU overlap with conj (antiunitary):', round(lu_overlap(psi, phi.conj(), rng, restarts=4, iters=300), 5))


if __name__ == '__main__':
    main()
