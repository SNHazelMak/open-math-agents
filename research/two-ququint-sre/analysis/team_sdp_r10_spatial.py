"""Computational-basis Clifford reduction and general spatial cut screen."""
import argparse
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations_with_replacement
from time import process_time

from analysis.team_sdp_r10_amplitude import (
    BASE, COS_A, COS_B, Line, Orbits, W, cert_block, exact_value, frozen,
    np, padded, scaled_center, spaces,
)
from analysis.team_sdp_r7_gram import INV
from analysis.team_sdp_r7_orbits import G, reduce_space


POINTS = np.indices((5, 5)).reshape(2, -1).T
CHARS = np.column_stack((POINTS, POINTS[:, 0]**2, POINTS.prod(axis=1), POINTS[:, 1]**2)) % 5
REP = [(0,0,0), (1,0,0), (2,0,0), (1,0,1), (1,0,2)]


def cat_spaces(r):
    return np.concatenate([x for _, x in spaces(r)])


def shift_rows(r):
    x = cat_spaces(r)
    keys, piv, _ = reduce_space(x)
    order = keys.argsort()
    x, keys, piv = x[order], keys[order], piv[order,:r]
    xp = padded(x)
    edges = np.array([np.searchsorted(keys, reduce_space(xp[:,:,g[:5]])[0]) for g in G])
    rep = np.full(len(x), -1, dtype=int)
    tau = np.zeros((len(x), 6), dtype=np.int16)
    for pos in range(len(x)):
        if rep[pos] >= 0:
            continue
        rep[pos], tau[pos] = pos, np.arange(6)
        todo = deque([pos])
        while todo:
            node = todo.popleft()
            for j, g in enumerate(G):
                dest = edges[j,node]
                if rep[dest] == -1:
                    rep[dest] = pos
                    tau[dest] = tau[node,g]
                    todo.append(dest)
    assert len(np.unique(rep)) == {1: 13, 2: 77}[r]
    return keys, rep, np.argsort(tau), xp, piv


def inv(m):
    a,b,c,d = m.reshape(-1,4).T
    return (INV[(a*d-b*c) % 5,None]*np.array([d,-b,-c,a]).T % 5).reshape(m.shape)


class Spatial:
    def __init__(self, orbit, a, b, den):
        self.orbit, self.a, self.b, self.den = orbit, a, b, den
        self.y = np.array(a/den, dtype=float) + np.sqrt(5.)*np.array(b/den, dtype=float)
        self.groups0 = Line(orbit).stencil((0,)*6)
        self.shifts = [None, shift_rows(1), shift_rows(2)]
        self.cache0 = {}

    def reduce(self, a, b):
        (r,j,_,m), = list(self.signatures(a[None],b[None]))
        return r,j,m[0]

    def signatures(self, a, b):
        u = (b-a) % 5
        m = 3*(a+b) % 5
        assert not np.any(u.sum(axis=1) % 5)
        key, _, ranks = reduce_space(u.transpose(0,2,1)[:,:,:5])
        take = np.flatnonzero(ranks == 0)
        if len(take):
            yield 0, -1, take, m[take]
        for r in (1,2):
            take = np.flatnonzero(ranks == r)
            if not len(take):
                continue
            keys, rep, perm, xp, piv = self.shifts[r]
            pos = np.searchsorted(keys, key[take])
            j = rep[pos]
            p = perm[pos]
            uu = u[take[:,None],p]
            cols = uu[np.arange(len(take))[:,None],piv[j]].transpose(0,2,1)
            if r == 1:
                flag = cols[:,0,0] == 0
                other = np.column_stack((flag,~flag))
                cols = np.concatenate((cols,other[:,:,None]),axis=2)
            k = inv(cols)
            target = k @ uu.transpose(0,2,1) % 5
            assert np.array_equal(target[:,:r], xp[j]) and not target[:,r:].any()
            mm = m[take[:,None],p] @ k.transpose(0,2,1) % 5
            for group in np.unique(j):
                good = j == group
                yield r,int(group),take[good],mm[good]

    @lru_cache(None)
    def stencil(self, r, j):
        _, _, _, xp, piv = self.shifts[r]
        u = np.zeros((2,6), dtype=np.int16)
        u[:r] = xp[j]
        i = int(piv[j,0])
        zero = {i, 5+i}
        if r == 2:
            zero.add(5+int(piv[j,1]))
        free = sorted(set(range(10))-zero)
        freq = np.indices((5,)*len(free), dtype=np.int16).reshape(len(free), -1).T
        v = np.zeros((len(freq),10), dtype=np.int16)
        v[:,free] = freq
        v = padded(v.reshape(-1,2,5))
        raw = 125*u[0]+25*u[1]+5*v[:,0]+v[:,1]
        ids, power = self.orbit.pinned(raw)
        return free, freq, ids, W[power]

    @lru_cache(None)
    def numeric(self, r, j):
        free, _, ids, weight = self.stencil(r, j)
        val = self.y[ids]*weight
        fft = np.fft.fftn(val.reshape((5,)*len(free)))
        assert abs(fft.imag).max() < 1e-8
        return free, fft.real.copy() * (4*5**(10-len(free))/BASE)

    def row0(self, m):
        ix = np.zeros(self.orbit.size, dtype=np.int64)
        ix[0] = 4*W[0]
        for rank, (x, ids, w) in enumerate(self.groups0, 1):
            val = x @ m % 5
            nz = val.any(axis=(1,2))
            if rank == 1:
                c = np.where(nz, -4, 96)
            else:
                det = (val[:,0,0]*val[:,1,1]-val[:,0,1]*val[:,1,0]) % 5
                c = np.where(det, 20, np.where(nz, -80, 1920))
            np.add.at(ix, ids, w*c)
        i = np.flatnonzero(ix)
        return i, ix[i], np.zeros(len(i), dtype=np.int64)

    def row(self, r, j, m):
        if r == 0:
            return self.row0(m)
        free, freq, ids, weights = self.stencil(r, j)
        v = ((m[:5]-m[5]).T.ravel() % 5)[free]
        e = freq @ v % 5
        scale = 5**(10-len(free))
        a, b = [np.zeros(self.orbit.size, dtype=np.int64) for _ in range(2)]
        np.add.at(a, ids, (scale*weights)*COS_A[e])
        np.add.at(b, ids, (scale*weights)*COS_B[e])
        i = np.flatnonzero(a | b)
        return i, a[i], b[i]

    def val(self, r, j, m):
        if r == 0:
            # Spatial affine normalization of six positions is unnecessary for
            # correctness; a sorted translation representative saves repeats.
            k = min(tuple(sorted(moved @ np.array([5,1]))) for moved in (m[None]-m[:,None]) % 5)
            if k not in self.cache0:
                i, c, _ = self.row0(m)
                self.cache0[k] = (c @ self.y[i])/BASE
            return self.cache0[k]
        free, table = self.numeric(r,j)
        return table[tuple(((m[:5]-m[5]).T.ravel() % 5)[free])]


def all_rows(r, s, support, quad=None):
    out = defaultdict(list)
    left = np.array(list(combinations_with_replacement(support, r)), dtype=np.int16).reshape(-1,r)
    right = list(combinations_with_replacement(support, s))
    charges = CHARS[left].sum(axis=1) % 5
    for b in right:
        kval = CHARS[list(b)].sum(axis=0) % 5
        ix = np.flatnonzero((charges[:,:2] == kval[:2]).all(axis=1))
        for i in ix:
            char = tuple(int(c) for c in (charges[i,2:]-kval[2:]) % 5)
            if quad is None or char == quad:
                out[char].append((tuple(left[i]), b))
    return out


def gather(sp, basis, i=None, j=None):
    n = len(basis)
    if i is None:
        i,j = np.tril_indices(n)
    aa,bb = (np.array(x,dtype=int) for x in zip(*basis))
    a = POINTS[np.sort(np.concatenate((aa[i],bb[j]),axis=1),axis=1)]
    b = POINTS[np.sort(np.concatenate((bb[i],aa[j]),axis=1),axis=1)]
    return i,j,list(sp.signatures(a,b))


def matrix(sp, basis):
    n = len(basis)
    m = np.empty((n,n), dtype=float)
    all_i,all_j = np.tril_indices(n)
    for low in range(0,len(all_i),200000):
        sli = slice(low,low+200000)
        i,j,groups = gather(sp,basis,all_i[sli],all_j[sli])
        if low == 0:
            print(f" shift quotient groups in first chunk={len(groups)}",flush=True)
        for r,k,ix,mm in groups:
            if r == 0:
                val = [sp.val(r,k,x) for x in mm]
            else:
                free, table = sp.numeric(r,k)
                index = ((mm[:,:5]-mm[:,5:]).transpose(0,2,1).reshape(-1,10) % 5)[:,free]
                val = table[tuple(index.T)]
            m[i[ix],j[ix]] = m[j[ix],i[ix]] = val
        if low:
            print(f" entries={min(low+200000,len(all_i))}/{len(all_i)}",flush=True)
    return m


def exact_block(sp, basis):
    matrix = np.empty((len(basis),len(basis)), dtype=object)
    for i, (a,b) in enumerate(basis):
        for j, (c,d) in enumerate(basis[:i+1]):
            sig = sp.reduce(POINTS[list(sorted(a+d))], POINTS[list(sorted(b+c))])
            val = scaled_center(*exact_value(sp.row(*sig), sp.a, sp.b), sp.den)
            matrix[i,j] = matrix[j,i] = val
    return cert_block(matrix)


def audit(sp):
    for r in (1,2):
        assert sp.stencil(r, 0)[0]
    line = Line(sp.orbit)
    from analysis.team_sdp_r10_amplitude import rows, key
    block = rows(6,0)[0,0]
    for i, ri in enumerate(block):
        for rj in block[:i+1]:
            a,b = key(ri,rj)
            a1,b1 = (np.column_stack((x, np.zeros(6,dtype=int))) for x in (a,b))
            sig = sp.reduce(a1,b1)
            exact = exact_value(sp.row(*sig), sp.a, sp.b)
            assert exact == exact_value(line.row(a,b), sp.a, sp.b)
            assert abs(sp.val(*sig) - (exact[0]/sp.den+np.sqrt(5.)*(exact[1]/sp.den))/BASE) < 1e-18
    print("exact line overlap agrees; numerical FFT checked on line", flush=True)


def run(args):
    t = process_time()
    if args.counts:
        for r in (6,5,4):
            grouped = all_rows(r,6-r,range(25))
            print(f"({r},{6-r}) total centered rows={sum(map(len,grouped.values()))}"
                  f" representative orders={[len(grouped[quad]) for quad in REP]}",flush=True)
        return
    sp = Spatial(Orbits(), *frozen())
    if args.audit:
        audit(sp)
    quad = tuple(args.quad)
    support = [5*x+y for x in range(5) for y in range(args.lines)]
    basis = all_rows(args.r, 6-args.r, support, quad)[quad]
    print(f"bidegree=({args.r},{6-args.r}) quad={quad} lines={args.lines} full order={len(basis)}", flush=True)
    if args.cap and len(basis) > args.cap:
        rng = np.random.default_rng(103)
        basis = [basis[i] for i in sorted(rng.choice(len(basis), args.cap, replace=False))]
    m = matrix(sp, basis)
    vals, vec = np.linalg.eigh(m)
    print(f"numerical min={vals[0]:.12g} negatives={(vals < -1e-15).sum()} max={vals[-1]:.12g}"
          f" CPU={process_time()-t:.3f}s", flush=True)
    if args.exact:
        ids = np.argsort(abs(vec[:,0]))[-min(len(basis),args.exact):]
        status = exact_block(sp, [basis[j] for j in ids])
        print(f"exact check: order={len(ids)} {status}; CPU={process_time()-t:.3f}s", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--r", type=int, choices=(4,5,6), default=6)
    p.add_argument("--lines", type=int, choices=range(1,6), default=5)
    p.add_argument("--quad", type=int, nargs=3, default=[0,0,0])
    p.add_argument("--cap", type=int, default=0)
    p.add_argument("--exact", type=int, default=0)
    p.add_argument("--audit", action="store_true")
    p.add_argument("--counts", action="store_true")
    run(p.parse_args())
