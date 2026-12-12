"""Check all inequivalent PSD cones numerically at a given moment vector."""
import argparse
from collections import Counter
from time import perf_counter

from analysis.team_sdp_r7_bases import make_basis, prep
from analysis.team_sdp_r7_cones import SHEARS, shear_images
from analysis.team_sdp_r7_gram import P, Q, np, compress
from analysis.team_sdp_r7_orbits import NEG, Orbits


def characters(q, identify_conjugates=False):
    matrices = P.reshape(-1, 2, 2)
    determinant = (matrices[:, 0, 0]*matrices[:, 1, 1]
                   - matrices[:, 0, 1]*matrices[:, 1, 0]) % 5
    v = P[q, 2:]
    gl = matrices[(determinant != 0) & ((v @ matrices % 5 == v).all(axis=1))]
    a, b, c = SHEARS.T
    forms = np.array([[a, 3*b], [3*b, c]]).transpose(2, 0, 1)
    action = gl[:, None] @ forms[None] @ gl[:, None].transpose(0, 1, 3, 2) % 5
    ids = (action[:, :, 0, 0]*25 + (2*action[:, :, 0, 1] % 5)*5 + action[:, :, 1, 1])
    rep = ids.min(axis=0)
    if identify_conjugates:
        rep = np.minimum(rep, rep[(-SHEARS % 5) @ np.array([25, 5, 1])])
    return np.unique(rep)


def stencil(orbit, basis, char, pinned=True):
    k = (-SHEARS @ P[char, 1:]) % 5
    transforms = np.stack(list(map(shear_images, basis)))
    n = len(basis)
    i, j = np.triu_indices(n)
    ids = np.empty((len(i), 125), dtype=np.int16)
    powers = np.empty((len(i), 125), dtype=np.uint8)
    for low in range(0, len(i), 1200):
        s = slice(low, low+1200)
        x = np.empty((len(i[s]), 125, 6), dtype=np.int16)
        x[:, :, :3] = NEG[basis[i[s]]][:, None, :]
        x[:, :, 3:] = transforms[j[s]]
        if pinned:
            out, p = orbit.pinned(x.reshape(-1, 6))
            powers[s] = p.reshape(-1, 125)
        else:
            out = orbit.ids(x.reshape(-1, 6))
            powers[s] = 0
        ids[s] = out.reshape(-1, 125)
    phases = np.exp(2j*np.pi*k/5) / 125
    return n, i, j, ids, powers, phases


def evaluate(s, y):
    n, i, j, ids, p, phase = s
    vals = (y[ids] * (1/26.)**p) @ phase
    cone = np.empty((n, n), dtype=complex)
    cone[i, j] = vals
    cone[j, i] = vals.conj()
    assert abs(cone.diagonal().imag).max() < 1e-12
    return cone


def run(candidate, limited):
    start = perf_counter()
    sizes = compress().reshape(5, 5, 5)
    sizes = sizes[np.ix_([0, 2, 4, 1, 3], np.arange(5), [0, 2, 4, 1, 3])].ravel()
    data = prep()
    np.testing.assert_array_equal(sizes, [len(g) for g in data[-1]])
    for q in Q:
        chars = characters(q)
        cnt = sorted(Counter(map(int, sizes[chars])).items())
        print(f"charge={q} inequivalent cones={len(chars)} order/count={cnt} reps={chars.tolist()}", flush=True)
        real = characters(q, identify_conjugates=True)
        print(f"charge={q} cones after conjugation={len(real)} "
              f"order/count={sorted(Counter(map(int, sizes[real])).items())} reps={real.tolist()}", flush=True)
    if candidate is None:
        return
    y = np.load(candidate)
    orbit = Orbits()
    for q in Q:
        bases, full = make_basis(q, data)
        assert full
        chars = characters(q)
        if limited:
            chars = chars[:limited]
        for k in chars:
            t = perf_counter()
            s = stencil(orbit, np.asarray(bases[k]), k)
            spectrum = np.linalg.eigvalsh(evaluate(s, y))
            print(f"charge={q} char={k} order={len(spectrum)} min={spectrum[0]:.10g} "
                  f"max={spectrum[-1]:.10g} negative<-1e-10={sum(spectrum < -1e-10)} "
                  f"wall={perf_counter()-t:.3f}s", flush=True)
    print(f"numerical spectral diagnostic total wall={perf_counter()-start:.3f}s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--candidate")
    parser.add_argument("--limit", type=int, default=0)
    args = parser.parse_args()
    run(args.candidate, args.limit)
