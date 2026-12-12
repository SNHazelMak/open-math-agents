"""Generate exact, sparse reduced Hermitian cone entries in Z[omega]."""
from collections import Counter
from time import perf_counter

from analysis.team_sdp_r7_bases import make_basis, prep
from analysis.team_sdp_r7_gram import P, Q, coord, np
from analysis.team_sdp_r7_orbits import NEG, Orbits

SHEARS = P[:125, 1:]
BASE = 125 * 26**3


def shear_images(j):
    t = P[j]
    a, b, c = SHEARS.T[:, :, None]
    x, y = t[:, :2].T
    out = np.broadcast_to(t, (125, 3, 4)).copy()
    out[:, :, 2] += a*x + b*y
    out[:, :, 3] += b*x + c*y
    return coord(out)


def column(orbit, left, right, character, pinned=True):
    """Entries for all left rows against one right row; denominator BASE."""
    transforms = shear_images(right)
    k = (-SHEARS @ P[character, 1:]) % 5
    x = np.empty((len(left), 125, 6), dtype=np.int16)
    x[:, :, :3] = NEG[left][:, None, :]
    x[:, :, 3:] = transforms
    flat = x.reshape(-1, 6)
    if pinned:
        ids, p = orbit.pinned(flat)
    else:
        ids, p = orbit.ids(flat), np.zeros(len(flat), dtype=int)
    for row, powers in zip(ids.reshape(-1, 125), p.reshape(-1, 125)):
        d = Counter()
        for i, w, h in zip(row, 26**(3-powers.astype(int)), k):
            if h < 4:
                d[int(i), int(h)] += int(w)
            else:
                for j in range(4):
                    d[int(i), j] -= int(w)
        yield {a: b for a, b in d.items() if b}


def cone(orbit, basis, character, pinned=True):
    for j, right in enumerate(basis):
        for i, entry in enumerate(column(orbit, basis[:j+1], right, character, pinned)):
            yield i, j, entry


def conjugate(poly):
    out = Counter()
    for (i, k), a in poly.items():
        k = -k % 5
        if k == 4:
            for j in range(4):
                out[i, j] -= a
        else:
            out[i, k] += a
    return {a: b for a, b in out.items() if b}


def run():
    start = perf_counter()
    orbit = Orbits()
    data = prep()
    for q in Q:
        bas, full = make_basis(q, data)
        assert full
        for k in (0, 1, 29, 124):
            basis = np.asarray(bas[k][:12])
            count = 0
            for j in range(len(basis)):
                col = list(column(orbit, basis, basis[j], k))
                count += sum(map(len, col))
                for i in range(j+1):
                    rhs = list(column(orbit, basis[j:j+1], basis[i], k))[0]
                    assert col[i] == conjugate(rhs)
            print(f"charge={q} shear character={k} exact order-12 submatrix terms={count}", flush=True)
    print(f"exact cone assembly audit wall={perf_counter()-start:.3f}s")


if __name__ == "__main__":
    run()
