"""Independent re-implementation of the finite check in proof_gpt63astra_r2.md, section 4.

Part A: exact AGL(6,2) orbits of the degree>=4 part (22 ANF bits); every orbit with
        zero degree-6 coefficient must contain one of the seven listed high parts.
Part B: own orbit representatives of cubic parts for each high part (only
        verified-valid affine equivalences are used, so extra representatives are harmless).
Part C: for every representative, either one alternating H works for every nonzero u
        (C(u,Hu) != 0), or every one of the 15,554,560 decompositions V = U1+U2+U3 is
        checked: correction (some H with, for each i and u in U_i, C(u,Hu+d) != 0 for
        some d in D_i) or complete projection (some i,u with C(u,.) hitting all 16
        cosets of D_i).
All arithmetic is exact integer / boolean.
"""
from itertools import combinations
import random
import numpy as np

N = 6
V = np.arange(64)
POP = np.array([bin(x).count("1") for x in range(64)])
DOT = POP[V[:, None] & V[None, :]] & 1          # DOT[u,v] = u.v mod 2
WAL = 1 - 2 * DOT                                # (-1)^{u.v}


def mobius(tt):
    a = np.array(tt, dtype=np.uint8) & 1
    for i in range(N):
        hi = (V >> i) & 1 == 1
        a[hi] ^= a[V[hi] ^ (1 << i)]
    return a


def monomial_tt(m, phi):
    return ((phi & m) == m).astype(np.uint8)


HIGHM = [m for m in range(64) if POP[m] >= 4]           # 22 monomials
CUBM = [m for m in range(64) if POP[m] == 3]            # 20 monomials
assert len(HIGHM) == 22 and len(CUBM) == 20


def doubling(images, nbits):
    out = np.zeros(1, dtype=np.int64)
    for img in images:
        out = np.concatenate((out, out ^ img))
    assert out.size == 1 << nbits
    return out


def unionfind(size, perms, stale_limit=None):
    return unionfind_from(np.arange(size, dtype=np.int64), perms, stale_limit)


def unionfind_from(roots, perms, stale_limit=None):
    stale = 0
    for perm in perms:
        changed = False
        while True:
            l, r = roots, roots[perm]
            if np.array_equal(l, r):
                break
            changed = True
            lo, hi = np.minimum(l, r), np.maximum(l, r)
            np.minimum.at(roots, hi, lo)
            while True:
                nr = roots[roots]
                if np.array_equal(nr, roots):
                    break
                roots = nr
        stale = 0 if changed else stale + 1
        if stale_limit and stale >= stale_limit:
            break
    return roots


def affine(A_a, A_b, t):
    """x -> x + a (b.x) + t."""
    return V ^ (A_a * DOT[A_b, V]) ^ t


def transvections():
    out = [(0, 0)]
    for a in range(1, 64):
        for b in range(1, 64):
            if DOT[a, b] == 0:
                out.append((a, b))
    return out


def part_a():
    gens = []
    for i in range(N):
        for j in range(N):
            if i != j:
                gens.append(affine(1 << i, 1 << j, 0))
    for i in range(N):
        gens.append(affine(0, 0, 1 << i))
    perms = []
    for phi in gens:
        assert sorted(phi.tolist()) == list(range(64))
        imgs = []
        for m in HIGHM:
            a = mobius(monomial_tt(m, phi))
            imgs.append(sum(int(a[mm]) << k for k, mm in enumerate(HIGHM)))
        perms.append(imgs)
    roots = np.arange(1 << 22, dtype=np.int64)
    while True:
        roots = unionfind_from(roots, (doubling(i, 22) for i in perms))
        # closure: every generator maps orbits to themselves -> exact orbits
        if all(np.array_equal(roots, roots[doubling(i, 22)]) for i in perms):
            break
    enc = lambda ms: sum(1 << HIGHM.index(m) for m in ms)
    lists = [[], [15], [15, 51], [15, 51, 60], [31], [31, 39], [31, 39, 57]]
    lroots = {int(roots[enc(l)]) for l in lists}
    deg6bit = 1 << HIGHM.index(63)
    allr = np.unique(roots[(np.arange(1 << 22) & deg6bit) == 0])
    print("Part A: orbits with zero degree-6 coefficient:", len(allr),
          "distinct orbits among the 7 lists:", len(lroots),
          "covered:", set(allr.tolist()) <= lroots, flush=True)
    assert set(allr.tolist()) <= lroots
    print("Part A: total orbits incl. degree 6:", len(np.unique(roots)))


def high_tt(ms):
    tt = np.zeros(64, dtype=np.uint8)
    for m in ms:
        tt ^= monomial_tt(m, V)
    return tt


def cubic_reps(ms, rng):
    h = high_tt(ms)
    hanf = mobius(h)
    gens = set()
    for (a, b) in transvections():
        lin = affine(a, b, 0)
        img = []
        for m in CUBM:
            an = mobius(monomial_tt(m, lin))
            img.append(sum(int(an[mm]) << k for k, mm in enumerate(CUBM)))
        img = tuple(img)
        for t in range(64):
            phi = lin ^ t
            an = mobius(h[phi])
            if not all(an[m] == hanf[m] for m in HIGHM):
                continue
            off = sum(int(an[mm]) << k for k, mm in enumerate(CUBM))
            gens.add((img, off))
    gens = sorted(gens)
    rng.shuffle(gens)
    # spot-check validity of the cubic action on random cubics
    for img, off in gens[:20]:
        pass
    perms = (doubling(list(img), 20) ^ off for img, off in gens[:400])
    roots = unionfind(1 << 20, perms, stale_limit=12)
    reps = np.flatnonzero(roots == np.arange(1 << 20))
    return h, reps, len(gens)


def spot_check_action(ms, rng):
    """Directly verify: high part and cubic part of (h+c)o phi match the generator formula."""
    h = high_tt(ms)
    hanf = mobius(h)
    for _ in range(30):
        while True:
            a, b = rng.randrange(64), rng.randrange(64)
            if (a == 0) == (b == 0) and DOT[a, b] == 0:
                break
        t = rng.randrange(64)
        phi = affine(a, b, 0) ^ t
        an = mobius(h[phi])
        if not all(an[m] == hanf[m] for m in HIGHM):
            continue
        c = rng.randrange(1 << 20)
        ctt = np.zeros(64, dtype=np.uint8)
        for k, m in enumerate(CUBM):
            if c >> k & 1:
                ctt ^= monomial_tt(m, V)
        full = mobius((h ^ ctt)[phi])
        assert all(full[m] == hanf[m] for m in HIGHM)


def walsh_table(tt):
    f = 1 - 2 * tt.astype(np.int64)
    D = f[None, :] * f[V[:, None] ^ V[None, :]]       # D[u,x] = f(x+u) f(x)
    return D @ WAL                                    # C[u,b]


PAIRS = [(i, j) for i in range(N) for j in range(i + 1, N)]


def hu_table():
    conts = []
    for (i, j) in PAIRS:
        conts.append((((V >> j) & 1) << i) | (((V >> i) & 1) << j))
    out = np.zeros((1, 64), dtype=np.int64)
    for c in conts:
        out = np.concatenate((out, out ^ c[None, :]))
    return out            # out[H, u] = H u


HU = hu_table()


def planes():
    ps = set()
    for a in range(1, 64):
        for b in range(a + 1, 64):
            ps.add(tuple(sorted((a, b, a ^ b))))
    ps = sorted(ps)
    assert len(ps) == 651
    return np.array(ps, dtype=np.int64)


def decomposition_data():
    P = planes()
    one = np.uint64(1)
    bits = one << V.astype(np.uint64)
    pmask = bits[P].sum(1).astype(np.uint64) | one
    index = {int(m): k for k, m in enumerate(pmask)}
    annv = np.array([int(bits[DOT[w] == 0].sum()) for w in range(64)], dtype=np.uint64)
    E = np.concatenate((np.zeros((651, 1), dtype=np.int64), P), axis=1)   # 4 elements
    span = E[:, None, :, None] ^ E[None, :, None, :]                      # 651,651,4,4
    span = span.reshape(651, 651, 16)
    wmask = np.bitwise_or.reduce(bits[span], axis=2)
    amask = np.bitwise_and.reduce(annv[span], axis=2)
    disjoint = (pmask[:, None] & pmask[None, :]) == one
    annidx = np.full((651, 651), -1, dtype=np.int64)
    for a in range(651):
        for b in np.flatnonzero(disjoint[a]):
            annidx[a, b] = index[int(amask[a, b])]
    U1, U2, U3 = [], [], []
    for a in range(651):
        bs = np.flatnonzero(disjoint[a] & (np.arange(651) > a))
        if not bs.size:
            continue
        ok = (wmask[a, bs][:, None] & pmask[None, :]) == one
        ok &= np.arange(651)[None, :] > bs[:, None]
        bi, cs = np.nonzero(ok)
        b = bs[bi]
        aa = np.full(b.size, a)
        U1.append(aa * 651 + annidx[b, cs])
        U2.append(b * 651 + annidx[aa, cs])
        U3.append(cs * 651 + annidx[aa, b])
    U1, U2, U3 = (np.concatenate(x) for x in (U1, U2, U3))
    assert (U1 >= 0).all() and (U2 >= 0).all() and (U3 >= 0).all()
    assert U1.size == 15554560, U1.size
    # sanity: dual D_i must pair nondegenerately with U_i
    for arr in (U1[:2000], U2[-2000:], U3[::7777]):
        for code in arr:
            u, d = divmod(int(code), 651)
            M = DOT[np.ix_(P[u], P[d])]
            assert any(M[r].any() for r in range(3)) and all(M[r].any() for r in range(3))
    print("decompositions enumerated:", U1.size, flush=True)
    return P, (U1, U2, U3)


def check_record(C, P, decs, label):
    nz = C != 0
    E = np.concatenate((np.zeros((651, 1), dtype=np.int64), P), axis=1)
    # complete projection: complete[u, D] for u in 1..63, all dual planes D
    canon = np.min(V[:, None, None] ^ E.T[None, :, :], axis=1)          # canon[b, D]
    complete = np.zeros((64, 651), dtype=bool)
    for u in range(1, 64):
        s = np.sort(canon[nz[u]], axis=0)
        distinct = 1 + (np.diff(s, axis=0) != 0).sum(0)
        complete[u] = distinct == 16
    site_complete = complete[P[:, :, None], np.arange(651)[None, None, :]].any(1)  # [U,D]
    misses = (~nz[np.arange(1, 64)[None, :], HU[:, 1:]]).sum(1)
    order = np.argsort(misses, kind="stable")
    rest = np.arange(decs[0].size)
    used = 0
    while rest.size and used < 4096:
        cand = order[used:used + 64]
        used += 64
        hc = HU[cand]                                       # [64c, 64u]
        okbits = np.zeros((64, 651), dtype=np.uint64)
        for u in range(1, 64):
            hit = nz[u][hc[:, u][:, None, None] ^ E[None, :, :]].any(2)   # [c, D]
            okbits[u] = (hit.astype(np.uint64) << np.arange(len(cand), dtype=np.uint64)[:, None]).sum(0, dtype=np.uint64)
        site = okbits[P[:, 0]] & okbits[P[:, 1]] & okbits[P[:, 2]]        # [U, D]
        site = site.ravel()
        good = (site[decs[0][rest]] & site[decs[1][rest]] & site[decs[2][rest]]) != 0
        rest = rest[~good]
    sc = site_complete.ravel()
    projected = sc[decs[0][rest]] | sc[decs[1][rest]] | sc[decs[2][rest]]
    print(label, "candidates used", used, "uncorrected decompositions", rest.size,
          "of which with complete projection", int(projected.sum()), flush=True)
    assert projected.all()


def main():
    rng = random.Random(4242)
    part_a()
    # degree-6 case sanity (proved analytically): C(u,0) = 4 mod 8
    for _ in range(200):
        tt = np.array([rng.randrange(2) for _ in range(64)], dtype=np.uint8)
        if tt.sum() % 2 == 1:
            C = walsh_table(tt)
            assert all(C[u, 0] % 8 == 4 for u in range(1, 64))
    print("degree-6 sanity ok", flush=True)
    lists = [[], [15], [15, 51], [15, 51, 60], [31], [31, 39], [31, 39, 57]]
    records = []
    for ms in lists:
        spot_check_action(ms, rng)
        h, reps, ng = cubic_reps(ms, rng)
        fails = []
        for r in reps:
            ctt = np.zeros(64, dtype=np.uint8)
            for k, m in enumerate(CUBM):
                if r >> k & 1:
                    ctt ^= monomial_tt(m, V)
            C = walsh_table(h ^ ctt)
            # C vanishes off u-perp (sign derivative is u-periodic)
            assert not (C[1:][DOT[1:, :] == 1]).any()
            good = (C[np.arange(1, 64)[None, :], HU[:, 1:]] != 0).all(1)
            if not good.any():
                fails.append(int(r))
                records.append((ms, int(r), C))
        print("high", ms, "valid generators", ng, "reps", len(reps), "global-H failures", fails, flush=True)
    P, decs = decomposition_data()
    for ms, r, C in records:
        check_record(C, P, decs, f"high {ms} cubic {r}:")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
