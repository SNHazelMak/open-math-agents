"""Numerical supplementary Gram test on the exact c4 flat-face witness."""
from itertools import permutations
from time import perf_counter

from analysis.team_sdp_r6_exact import flat_moments, np
from analysis.team_sdp_r6_c4 import INV, orbit


def site_index(x):
    return (x % 5) @ np.array([5, 1])


def triple_index(x):
    return site_index(x) @ np.array([625, 25, 1])


def kernel(labels, moments):
    sites = np.indices((5, 5)).reshape(2, -1).T
    triples = np.indices((25,) * 3).reshape(3, -1).T
    mod = sites[triples]
    d = mod.copy()
    a = d[np.arange(len(d)), np.any(d != 0, axis=2).argmax(axis=1)]
    dets = (a[:, None, 0]*d[:, :, 1] - a[:, None, 1]*d[:, :, 0]) % 5
    b = d[np.arange(len(d)), np.argmax(dets != 0, axis=1)].copy()
    line = ~np.any(dets != 0, axis=1)
    b[line] = np.stack((a[line, 1] != 0, a[line, 1] == 0), axis=1)
    a[~np.any(a != 0, axis=1)] = [1, 0]
    det = INV[(a[:, 0]*b[:, 1] - a[:, 1]*b[:, 0]) % 5]
    assert np.all(det != 0)
    inv = np.stack((b[:, 1], -b[:, 0], -a[:, 1], a[:, 0]), axis=1).reshape(-1, 2, 2)
    inv = (inv * det[:, None, None]) % 5
    canon = triple_index(d @ inv.transpose(0, 2, 1))
    unique, lookup = np.unique(canon, return_inverse=True)
    fft = np.empty((len(unique), len(mod)), dtype=complex)
    mods = [*mod.transpose(1, 0, 2), -mod.sum(axis=1) % 5]
    for i, cid in enumerate(unique):
        ud = [*mod[cid], -mod[cid].sum(axis=0) % 5]
        quad = [np.column_stack((np.broadcast_to(u, (len(mod), 2)), v)) for u,v in zip(ud, mods)]
        code = np.full(len(mod), 62500)
        for j,k,l,_ in permutations(range(4)):
            np.minimum(code, orbit(quad[j], quad[k], quad[l]), out=code)
        ii = np.searchsorted(labels, code)
        assert np.array_equal(labels[ii], code)
        fft[i] = np.fft.fftn(moments[ii].reshape((5,)*6)).ravel() / 25**4
    print(f"displacement types={len(unique)}, kernel imaginary residual={np.abs(fft.imag).max():.3g}", flush=True)
    return sites, triples, mod, lookup, inv, fft


def gram(ker, mixed):
    sites, triples, mod, lookup, inv, fft = ker
    end = mod.sum(axis=1) * (1 if mixed else -1) % 5
    words = np.column_stack((triples, site_index(end)))
    sort = 3 if mixed else 4
    keys = np.column_stack((np.sort(words[:, :sort], axis=1), words[:, sort:]))
    _, reps, ids, sizes = np.unique(keys, axis=0, return_index=True,
                                   return_inverse=True, return_counts=True)
    m = np.empty((len(reps), len(reps)), dtype=complex)
    for i,r in enumerate(reps):
        d = (mod[r] - mod) % 5
        did = triple_index(d)
        source_end = end if mixed else end[r]
        # Undo the canonical displacement map on Fourier positions.
        diff = mod[r] - source_end[..., None, :] - 3*(d + d.sum(axis=1, keepdims=True))
        xyz = triple_index(diff @ inv[did].transpose(0, 2, 1))
        vals = fft[lookup[did], xyz]
        m[:, i] = (np.bincount(ids, weights=vals.real)
                   + 1j*np.bincount(ids, weights=vals.imag)) * np.sqrt(sizes[i] / sizes)
    assert np.max(np.abs(m-m.conj().T)) < 1e-12
    if np.abs(m.imag).max() < 1e-12:
        m = m.real.copy()
    t = perf_counter()
    eig = np.linalg.eigvalsh(m)
    print(f"mixed={mixed}, order={len(m)}, trace={np.trace(m).real:.12g}, "
          f"minimum={eig[0]:.12g}, negative_count={np.count_nonzero(eig < -1e-12)}, "
          f"eigensolve={perf_counter()-t:.3f}s", flush=True)
    assert abs(np.trace(m)-1/25) < 1e-12


if __name__ == "__main__":
    t = perf_counter()
    labels, y, *_ = flat_moments()
    ker = kernel(labels, np.array(y, dtype=float))
    for mixed in (False, True):
        gram(ker, mixed)
    print(f"elapsed={perf_counter()-t:.3f}s")
