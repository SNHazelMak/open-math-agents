"""Build all lifted equations by representatives; matrix-free numerical diagnostic."""
import argparse
from time import perf_counter

from analysis.team_sdp_r7_gram import P, PERMS, Q, local_rows, np, orbit_codes, triples
from analysis.team_sdp_r7_orbits import NEG, Orbits
from scipy.sparse.linalg import LinearOperator, lsqr


def representatives(q, b=None):
    if b is None:
        x = np.stack((np.broadcast_to(P[q], P.shape), P), axis=-1)
        return np.unique(orbit_codes(x), return_index=True)[1]
    labels = triples(q)
    score = np.full(len(labels), np.iinfo(np.int64).max)
    qrows = np.broadcast_to(P[q], P[labels[:, 0]].shape)
    brows = np.broadcast_to(P[b], qrows.shape)
    for a, c, _ in PERMS:
        x = np.stack((qrows, brows, P[labels[:, a]], P[labels[:, c]]), axis=-1)
        np.minimum(score, orbit_codes(x), out=score)
    return labels[np.unique(score, return_index=True)[1]]


def exact_blocks(orbit):
    for q in Q:
        for b in representatives(q):
            t, A, B = local_rows(q, b)
            cols = representatives(q, b)
            ids = np.empty((len(cols), len(t)), dtype=np.int32)
            pows = np.empty_like(ids, dtype=np.int8)
            for low in range(0, len(cols), 80):
                cols_sub = cols[low:low+80]
                x = np.empty((len(cols_sub), len(t), 6), dtype=np.int16)
                x[:, :, :3] = NEG[t]
                x[:, :, 3:] = cols_sub[:, None, :]
                ids0, pows0 = orbit.pinned(x.reshape(-1, 6))
                ids[low:low+len(cols_sub)] = ids0.reshape(len(cols_sub), len(t))
                pows[low:low+len(cols_sub)] = pows0.reshape(len(cols_sub), len(t))
            yield q, b, ids, pows, A, B


def system(start, orbit):
    m = orbit.size
    identity = orbit.ids(np.zeros((1, 6), dtype=int))[0]
    variable_ids = np.sort(orbit.normal_id)
    assert variable_ids[0] == identity
    eliminated = np.full(m, -1, dtype=int)
    eliminated[variable_ids] = np.arange(len(variable_ids))
    blocks, rhs, cuts = [], [], [0]
    for q, b, ids, pows, A, B in exact_blocks(orbit):
        ids = eliminated[ids]
        assert (ids >= 0).all()
        weights = (1/26.)**pows
        op = (A + np.sqrt(5.)*B) / 100
        blocks.append((ids, weights, op))
        cuts.append(cuts[-1] + ids.size)
        rhs.append(-(((ids == 0)*weights) @ op.T).ravel())
        print(f"charge={q} multiplier={b} columns={len(ids)} equations={ids.size}", flush=True)
    rhs = np.concatenate(rhs)
    active = len(variable_ids)
    col_scale = np.zeros(active)
    for i, w, _ in blocks:
        col_scale += np.bincount(i.ravel(), (w*w).ravel(), minlength=active)
    col_scale = np.sqrt(np.maximum(col_scale, 1e-30))
    print(f"exact affine representation {cuts[-1]} equations, {active-1} nonconstant variables "
          f"preparation={perf_counter()-start:.3f}s", flush=True)
    def matvec(v):
        a = np.r_[0., v / col_scale[1:]]
        return np.concatenate([((a[i]*w) @ K.T).ravel() for i, w, K in blocks])

    def rmatvec(v):
        a = np.zeros(active)
        for (i, w, K), u, z in zip(blocks, cuts[:-1], cuts[1:]):
            c = (v[u:z].reshape(i.shape) @ K) * w
            a += np.bincount(i.ravel(), c.ravel(), minlength=active)
        return a[1:] / col_scale[1:]

    op = LinearOperator((len(rhs), active-1), matvec=matvec, rmatvec=rmatvec, dtype=float)
    return op, rhs, variable_ids, col_scale


def run(iterations, candidate=None):
    start = perf_counter()
    orbit = Orbits()
    op, rhs, variable_ids, col_scale = system(start, orbit)
    if iterations == 0:
        return
    probe = np.random.default_rng(72)
    a, b = probe.standard_normal(op.shape[1]), probe.standard_normal(len(rhs))
    assert np.allclose((op @ a) @ b, a @ op.rmatvec(b))
    t = perf_counter()
    x = lsqr(op, rhs, iter_lim=iterations, atol=1e-12, btol=1e-12)
    r = op @ x[0]-rhs
    print(f"numerical affine LSQR stop={x[1]} iters={x[2]} max residual={abs(r).max():.12g} "
          f"l2 residual={np.linalg.norm(r):.12g}; wall={perf_counter()-t:.3f}s")
    if candidate:
        y = np.zeros(orbit.size)
        y[variable_ids] = np.r_[1., x[0] / col_scale[1:]]
        np.save(candidate, y)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--iterations", default=60, type=int)
    parser.add_argument("--candidate")
    args = parser.parse_args()
    run(args.iterations, args.candidate)
