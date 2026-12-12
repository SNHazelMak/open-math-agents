"""Short integer identities for the seven last-level, identity-component branches."""


def subtract(a, q, b):
    return [x-q*y for x, y in zip(a, b)]


def extract(H, sel, pos, active, axes, block, insert):
    # Each source is (physical block index, axis index, one of its 20 faces).
    # Keep only generators which enlarged the integer row lattice.
    basis = {}
    keep = []
    seen = set()
    diag = ()
    for i, ax in zip(active, axes):
        for j, (v, s) in enumerate(zip(sel[i, ax], pos[i, ax])):
            eq = int(v), int(s) & 1
            if eq in seen:
                continue
            seen.add(eq)
            assert not insert(basis, H[:, eq[0]].tolist(), eq[1])
            now = tuple((k, f[k]) for k, (f, _) in basis.items())
            if diag != now:
                keep.append((int(i), int(ax), j))
                diag = now
    result = []
    for axis in range(9):
        refs = keep + [(block, axis, j) for j in range(20)]
        B = {}
        proof = None
        for j, ref in enumerate(refs):
            f = H[:, sel[ref]].tolist()
            tr = [int(i == j) for i in range(len(refs))]
            for col in range(len(f)):
                if not f[col]:
                    continue
                if col not in B:
                    B[col] = f, tr
                    break
                g, gt = B[col]
                if not f[col] % g[col]:
                    q = f[col]//g[col]
                    f, tr = subtract(f, q, g), subtract(tr, q, gt)
                else:
                    while f[col]:
                        q = g[col]//f[col]
                        g, f = f, subtract(g, q, f)
                        gt, tr = tr, subtract(gt, q, tr)
                    B[col] = g, gt
            else:
                if sum(t*(int(pos[r]) & 1) for t, r in zip(tr, refs)) % 2:
                    proof = [[*r, t] for t, r in zip(tr, refs) if t]
                    break
        assert proof
        result.append(proof)
    return result


def verify(H, sel, pos, active, axes, block, proofs):
    allowed = dict(zip(active, axes))
    assert len(proofs) == 9
    for axis, proof in enumerate(proofs):
        v = [0]*len(H)
        rhs = 0
        for i, a, j, t in proof:
            assert (i == block and a == axis) or allowed.get(i) == a
            assert 0 <= j < 20 and isinstance(t, int)
            v = [x+t*int(y) for x, y in zip(v, H[:, sel[i, a, j]])]
            rhs += t*(int(pos[i, a, j]) & 1)
        assert not any(v) and rhs % 2 == 1
