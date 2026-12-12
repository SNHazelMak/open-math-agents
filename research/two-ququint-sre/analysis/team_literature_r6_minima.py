"""Distinct local minima of P below 0.0790 with q-profiles. py -m analysis.team_literature_r6_minima"""
import numpy as np
from multiprocessing import Pool


def work(seed):
    from engine.core import local_min, random_state
    p, psi = local_min(random_state(np.random.default_rng(seed)))
    return p, psi


def profile(psi):
    from engine.core import char
    q = (np.abs(char(psi)) ** 2 / 25).ravel()  # q(0,0)=1/25 for normalized psi
    return np.round(np.sort(q)[::-1], 5)


if __name__ == "__main__":
    N = 1500
    with Pool(4) as pool:
        res = pool.map(work, range(777000, 777000 + N), chunksize=8)
    vals = np.array([r[0] for r in res])
    print("starts", N, "min", vals.min())
    u, c = np.unique(np.round(vals, 8), return_counts=True)
    print("distinct minima values (<0.0900) and counts:")
    for a, b in zip(u, c):
        if a < 0.09:
            print(a, b)
    below = [r for r in res if r[0] < 0.0790]
    print("minima with P<0.0790:", len(below), "all within 1e-8 of 49/625:",
          all(abs(r[0] - 49 / 625) < 1e-8 for r in below))
    prof = {}
    for p, psi in below:
        key = tuple(profile(psi)[:60])
        prof[key] = prof.get(key, 0) + 1
    print("distinct sorted q-profiles among them (first 60 entries):", len(prof))
    for k in prof:
        vs, cs = np.unique(np.array(k), return_counts=True)
        print(dict(zip(vs.tolist(), cs.tolist())), prof[k])
        break
    # distinct supports of q (number of nonzero q), via 1e-6 threshold
    from engine.core import char
    nz = {}
    for p, psi in below:
        n = int(((np.abs(char(psi)) ** 2 / 25) > 1e-6).sum())
        nz[n] = nz.get(n, 0) + 1
    print("support size of q histogram:", nz)
