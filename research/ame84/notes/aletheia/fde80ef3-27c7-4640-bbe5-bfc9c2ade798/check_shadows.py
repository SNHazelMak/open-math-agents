"""Rebuild the final class without orbit pruning, a SAT oracle, or either SQLite checkpoint."""
import itertools as it
import json
import sys

import numpy as np

from check_census import HERE, rows
from check_fourier import physical, planes
from native_runtime import load
import shadow_cores

M = 4096
KEY = 85848042902006


def par(w):
    return int(w).bit_count() & 1


def reduction(vectors):
    basis = {}
    for v in vectors:
        v = int(v)
        while v:
            p = v.bit_length()-1
            if p not in basis:
                basis[p] = v
                break
            v ^= basis[p]
    return basis


def chart(H, saturate):
    W, piv, Q, T, D = saturate(H, True)
    assert D*Q == 2**30 and Q % M == 0
    assert np.array_equal(W[:, piv], np.eye(len(H), dtype=np.int64))
    # Each stored row has a genuine real preimage T/D, congruent to
    # that row modulo Q. Products in this check fit signed 64 bits.
    assert int(np.max(abs(T)))*len(H)*int(np.max(abs(H))) < 2**61
    assert not ((T @ H - D*W) % (2**30)).any()
    return W, piv


def build(solver, row, geom, saturate):
    geo = solver.r.Geo(2, 6, 2)
    assert geom == solver.geometry(geo, row)
    allow = solver.backbone.solve_row(geo, row, True)
    rel = solver.global_phase.fixed(allow)
    P, free = solver.characters.gauge(allow)
    assert not np.any(P[0])
    for d, e, s in rel:
        assert s == 0
        x = np.arange(1024)
        assert not ((P[:, x]+P[:, x^d^e]-P[:, x^d]-P[:, x^e]) % M).any()
    H0 = np.array([[1-2*par(k & x) for x in range(1024)] for k in free], dtype=np.int64)
    W, piv = chart(H0, saturate)
    R = (P[1:] - P[1:, piv] @ (W % M)) % M
    assert not (R % (M//2)).any()
    B = list(reduction(sum((int(v) != 0) << j for j, v in enumerate(row)) for row in R).values())
    nz = len(B)
    assert nz == 6 and len(free) == 68 and len(P)-1 == 76
    sign = [sum(((b >> x) & 1) << i for i, b in enumerate(B)) for x in range(1024)]
    dirs = [(d, e) for t, A in geom.items() for d in A for e in geom[255^t]]
    freq = [k for k in free if any(par(k & d) and par(k & e) for d, e in dirs)]
    neg = [sum(par(k & x) << j for j, k in enumerate(freq)) for x in range(1024)]
    ids = {}
    blocks = []
    for t, A in sorted(geom.items()):
        if t & 128:
            continue
        C = geom[255 ^ t]
        ab = [d^e for d in (0, *A) for e in (0, *C)]
        for root in range(1024):
            if root != min(root ^ h for h in ab):
                continue
            block = []
            for d, e in it.product(A, C):
                loc = neg[d] & neg[e]
                cell = []
                for y in sorted(root ^ h for h in ab):
                    if y != min(y, y^d, y^e, y^d^e):
                        continue
                    minus = neg[y] & loc
                    form = (loc, min(minus, minus ^ loc))
                    i = ids.setdefault(form, len(ids))
                    cell.append((i, sign[y]^sign[y^d]^sign[y^e]^sign[y^d^e]))
                assert len(cell) == 4
                block.append(cell)
            blocks.append(block)
    H = np.array([[(1-2*((s >> j) & 1))*((v >> j) & 1) for v, s in ids]
                  for j in range(len(freq))], dtype=np.int64)
    assert H.shape == (43, 27896)
    W, piv = chart(H, saturate)
    masks = ((1 << np.arange(len(H))) @ (W & 1)).astype(np.uint64)
    blocks = np.array(blocks, dtype=np.int32)
    assert blocks.shape == (2240, 9, 4, 2)
    return H, piv, masks, blocks, nz


def systems(masks, blocks, nz, dim):
    expr = (masks[blocks[..., 0]] << nz) | blocks[..., 1].astype(np.uint64)
    rep = expr[:, :, 0]
    grids = rep.reshape(-1, 3, 3)
    constraints = np.unique(np.concatenate([
        (expr ^ rep[:, :, None]).ravel(), np.bitwise_xor.reduce(grids, axis=1).ravel(),
        np.bitwise_xor.reduce(grids, axis=2).ravel()]))
    B = reduction(constraints)
    zMask = (1 << nz)-1
    allowed = [z for z in range(1 << nz) if all(not par(z & v) for p, v in B.items() if p < nz)]
    free = [j+nz for j in range(dim) if nz+j not in B]
    def shorten(a):
        x = int(a)
        for p in sorted(B, reverse=True):
            if p >= nz and x >> p & 1:
                x ^= B[p]
        return (sum(((x>>j) & 1) << i for i, j in enumerate(free)) << nz) | (x & zMask)
    det = {tuple(shorten(v) for v in r[[0, 1, 3, 4]]) for r in rep}
    print("Real components passing linear tests:", allowed, "; free bits:", len(free),
          "; distinct reduced determinant tuples (before fixing z):", len(det), flush=True)

    def search(z, required):
        eq = sorted({tuple(((v >> nz) << 1) | par(z & (v & zMask)) for v in poly) for poly in det})
        points = []
        for start in range(0, 1 << len(free), 1 << 16):
            w = (np.arange(start, min(start+(1<<16), 1<<len(free)), dtype=np.uint32) << 1) | 1
            for a, b, c, d in eq:
                def bit(v):
                    return np.bitwise_count(w & v) & 1
                w = w[((bit(a) & bit(d)) ^ (bit(b) & bit(c))) == required]
                if not len(w):
                    break
            for x in (w >> 1).tolist():
                lift = z | sum(((x >> i) & 1) << j for i, j in enumerate(free))
                for p in sorted(B):
                    if p >= nz:
                        lift |= par(B[p] & lift) << p
                assert all(not par(lift & v) for v in B.values())
                points.append(lift >> nz)
        return points
    for z in allowed:
        assert not search(z, 1)
    points = search(0, 0)
    assert 0 in points and len(set(points)) == len(points) == 1928
    return set(points)-{0}


def insert(pivots, f, rhs):
    """Unimodular elimination. The RHS carries one half-turn bit per component."""
    for j in range(len(f)):
        if not f[j]:
            continue
        if j not in pivots:
            pivots[j] = f, rhs
            return 0
        g, b = pivots[j]
        if not f[j] % g[j]:
            q = f[j]//g[j]
            f = [x-q*y for x, y in zip(f, g)]
            rhs ^= b if q % 2 else 0
            continue
        while f[j]:
            q = g[j]//f[j]
            rem = [x-q*y for x, y in zip(g, f)]
            g, f = f, rem
            b, rhs = rhs, b ^ (rhs if q % 2 else 0)
        pivots[j] = g, b
    return rhs


def mandatory_elimination(H, ids, vals, uncovered):
    pivots = {}
    domain = uncovered
    for i, rhs in dict.fromkeys((int(i), int(v) & domain) for i, v in zip(ids, vals)):
        uncovered &= ~insert(pivots, H[:, i].tolist(), rhs)
        if not uncovered:
            break
    return uncovered, pivots


def block_test(H, base, sel, pos, z):
    # Try all nine templates in each block. No origin or axis is fixed WLOG.
    # Reject only if every one implies an actual integer relation 0 = 1/2.
    single = {}
    for bi in range(len(sel)):
        for ax in range(9):
            eq = {(int(i), (int(v) >> z) & 1) for i, v in zip(sel[bi, ax], pos[bi, ax])}
            clash = False
            for i, b in eq:
                if (i, b) not in single:
                    single[i, b] = insert(base.copy(), H[:, i].tolist(), b)
                if single[i, b]:
                    clash = True
                    break
            if not clash:
                new = base.copy()
                if not any(insert(new, H[:, i].tolist(), b) for i, b in eq):
                    break
        else:
            return bi
    return None


def main():
    sol = load()
    from components import saturate
    row = next(r for r in rows() if r["key"] == KEY)
    H, piv, masks, blocks, nz = build(sol, row, planes(physical(row["conf"]), 8), saturate)
    points = systems(masks, blocks, nz, len(H))
    simple = {}
    for j in range(len(H)):
        for k, s in [(j, 0)] + [(k, s) for k in range(j) for s in (-1, 1)]:
            v = H[j]+s*H[k]
            if not (v & 1).any():
                v = v//2
            if np.max(abs(v)) <= 1 and v.any():
                h = sum(int(a & 1) << i for i, a in enumerate(v[piv]))
                assert np.array_equal(np.bitwise_count(masks & h) & 1, v & 1)
                simple[h] = (j, k, s)
    deform = points & simple.keys()
    labels = 1 << nz
    all_z = (1 << labels)-1
    half = np.array([sum(par(z & u) << z for z in range(labels)) for u in range(labels)], np.uint64)
    sel = []
    pos = []
    for r, c in it.product(range(3), repeat=2):
        cells = [i for i in range(9) if i//3 == r or i%3 == c]
        chosen = blocks[:, cells]
        sel.append(chosen[..., 0].reshape(len(blocks), -1))
        p = half[chosen[..., 1]].copy()
        for i, cell in enumerate(cells):
            if cell != 3*r+c:
                p[:, i] = ~p[:, i]
        pos.append(p.reshape(len(blocks), -1))
    sel, pos = np.stack(sel, axis=1), np.stack(pos, axis=1)
    rejection = 0
    lattice_excluded = 0
    blocked = []
    unresolved = []
    core_file = HERE / "last_seven_cores.json"
    stored = "--stored" in sys.argv
    proofs = json.loads(core_file.read_text()) if stored else {}
    for h in points-deform:
        bad = (np.bitwise_count(masks & h) & 1).astype(bool)
        F = bad[blocks[:, :, 0, 0]].reshape(-1, 3, 3)
        active = np.flatnonzero(F.any(axis=(1, 2)))
        zeroR = ~F[active].any(axis=2)
        zeroC = ~F[active].any(axis=1)
        assert (zeroR.sum(axis=1) == 1).all() and (zeroC.sum(axis=1) == 1).all()
        axes = 3*zeroR.argmax(axis=1)+zeroC.argmax(axis=1)
        for limit in (32, len(active)):
            ids = sel[active[:limit], axes[:limit]].ravel()
            vals = pos[active[:limit], axes[:limit]].ravel()
            yes = np.zeros(len(masks), np.uint64)
            no = np.zeros_like(yes)
            np.bitwise_or.at(yes, ids, vals)
            np.bitwise_or.at(no, ids, ~vals)
            cover = int(np.bitwise_or.reduce(yes & no))
            if cover == all_z:
                break
        else:
            residual = all_z ^ cover
            rest, base = mandatory_elimination(H, ids, vals, residual)
            lattice_excluded += residual.bit_count()-rest.bit_count()
            for z in range(labels):
                if rest >> z & 1:
                    bz = {j: (f, (b >> z) & 1) for j, (f, b) in base.items()}
                    bi = block_test(H, bz, sel, pos, z)
                    if bi is None:
                        unresolved.append((h, z))
                    else:
                        assert z == 0
                        key = str(h)
                        if not stored:
                            proofs[key] = {"block": bi, "axes": shadow_cores.extract(H, sel, pos, active, axes, bi, insert)}
                        assert proofs[key]["block"] == bi
                        shadow_cores.verify(H, sel, pos, active, axes, bi, proofs[key]["axes"])
                        blocked.append((h, z, bi))
        rejection += cover.bit_count()
    print("Simple deflations:", len(deform), "; direct collision exclusions:", rejection,
          "; further mandatory lattice exclusions:", lattice_excluded,
          "; nine-axis contradictions (h,z,block):", blocked, "; uncovered:", unresolved, flush=True)
    assert len(deform) == 46 and rejection + lattice_excluded + len(blocked) == 1881*64
    assert proofs.keys() == {str(h) for h, z, block in blocked}
    if not stored:
        core_file.write_text(json.dumps(proofs, sort_keys=True, separators=(",", ":"))+"\n")
    print("Explicit integer identities verified for", 9*len(blocked), "final axis tests.")
    print("Last key:", KEY, "; components:", labels, "; real solutions: 0",
          "; homogeneous shadows including 0:", len(points)+1)
    print("Nonzero shadows:", len(deform), "deflatable;", len(points)-len(deform),
          "branched on EACH component;", rejection + lattice_excluded + len(blocked), "conditional exclusions")


if __name__ == "__main__":
    main()
