"""Look for identities supported on near pairs after imposing the far-pair equations."""
from blocks import block, roots, G, T, M, good, np, matrix, samples, syzygies
from orbits import compatible
import flint
from threadpoolctl import threadpool_limits

P = 65537


def exact(a):
    return flint.nmod_mat((a.astype(np.int64) % P).tolist(), P)


def dense(f):
    return np.fromiter(map(int, f.entries()), dtype=float).reshape(f.nrows(), f.ncols())


def constraints():
    out = []
    for i in roots:
        offset, live, stab = block[i]
        js = np.unique(G[stab][:, compatible(good, i)].min(axis=0))
        a = sum(T[live][:, G[k, js]].astype(float) for k in stab)
        q, d = exact(a @ a.T).nullspace()
        u = dense(q)[:, :d].astype(np.int64)
        assert not ((a.T @ u.astype(float)).astype(np.int64) % P).any()
        print(good[i], d, len(np.unique(u)), flush=True)
        out.append(u)
    return out


def calc(ks):
    A = matrix(10342, 90000, 1821)
    D = []
    for i, k in zip(roots, ks):
        offset, live, stab = block[i]
        B = A[offset:offset+len(live)]
        D.append((k.T.astype(float) @ B.astype(float)).astype(np.int64) % P)
    D = np.vstack(D)
    del A
    h = D.astype(float)
    q, d = exact(h @ h.T).nullspace()
    u = dense(q)[:, :d].astype(np.int64)
    assert not ((h.T @ u.astype(float)).astype(np.int64) % P).any()
    print("global", D.shape, "kernel", d, "values", len(np.unique(u)), flush=True)
    rows = np.zeros((d, M), dtype=np.int32)
    z = 0
    for i, k in zip(roots, ks):
        offset, live, stab = block[i]
        r = k.shape[1]
        rows[:, offset:offset+len(live)] = (u[z:z+r].T @ k.T) % P
        z += r
    print("rows", rows.shape, len(np.unique(rows)), flush=True)
    z = (16*rows+32768) % P-32768
    skew = np.array([r for j, r in enumerate(syzygies()) if j >= 26*36 and np.any(r)])
    D = np.vstack([skew, z])
    assert abs(D).max() <= 1024
    np.savez_compressed("relations.npz", D=D.astype(np.int16), **samples())


if __name__ == "__main__":
    with threadpool_limits(8):
        calc(constraints())
