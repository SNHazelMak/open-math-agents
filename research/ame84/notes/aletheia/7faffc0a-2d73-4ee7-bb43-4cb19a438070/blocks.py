"""Exact representation sizes of the full *section*, for signed and unsigned rows."""
from collections import Counter
from itertools import product
from census import D, FS, PAR, ZZ, np


def y(i):
    return ((i & 3) & (i >> 2)).bit_count()


def e(i, j):
    return (y(i) + y(j) - y(i ^ j) + 2*((i >> 2) & j & 3).bit_count()) % 4


def b(i, j):
    return (e(i, j) - e(j, i)) % 4 // 2


def characters():
    forms = [v for v in range(16) if y(v) == 1]
    Q = lambda t, i: y(i) % 2 ^ b(t, i)
    orbs = sorted([[v for v in forms if Q(v, D) == which] for which in (0, 1)], key=len)
    assert list(map(len, orbs)) == [2, 4]
    out = []
    signs = []
    for f in FS.tolist():
        perm = {t: next(s for s in forms if all(Q(s, f[i]) == Q(t, i) for i in range(16)))
                for t in forms}
        pair, four = orbs
        ident = sum(perm[t] == t for t in four)
        invol = sum(perm[perm[t]] == t for t in four)
        odd = ident == 2 or (ident == 0 and invol == 0)
        sgn = 1-2*odd
        chi2 = 2 if invol == 4 and ident != 2 else (-1 if ident == 1 else 0)
        out.append([s*t for s in (1, 1-2*(perm[pair[0]] != pair[0]))
                    for t in (1, sgn, ident-1, sgn*(ident-1), chi2)])
        eta = []
        for i in range(16):
            phase, src = y(i), 0
            for u in (1, 2, 4, 8):
                if i & u:
                    phase += e(src, f[u])
                    src ^= f[u]
            assert src == f[i] and not phase % 2
            eta.append((-1)**((phase % 4)//2))
        assert eta[D] == 1
        signs.append(eta)
    chars = np.array(out, int)
    assert np.array_equal(chars.T @ chars, 48*np.eye(10))
    return chars, np.array(signs)


PS = [(r, t) for r, t in product(range(4), range(10))]
conj = lambda p: ((-p[0]) % 4, p[1])


def halves(h, signed, chars, etas, global_labels=False):
    if global_labels and signed:
        xy = ZZ[np.bitwise_xor.reduce(ZZ, axis=1) == h]
    elif global_labels:
        xy = ZZ[PAR == int(h == D)]
    else:
        xy = np.array([(i, j, i ^ h, j ^ h) for i, j in product(range(16), repeat=2)])
    tau = np.array([(-1)**y(i) for i in range(16)])
    expd = np.array([e(i, D) for i in range(16)])
    traces = np.zeros((2, 4, 48, 2), int)
    for rev, a in product(range(2), range(4)):
        base = xy[:, ::-1] if rev else xy
        orig_sign = tau[xy].prod(axis=1) if signed and rev else np.ones(len(xy), int)
        for fi, (f, eta) in enumerate(zip(FS, etas)):
            z = f[base]
            signs = orig_sign * (eta[base].prod(axis=1) if signed else 1)
            for _ in range(a):
                z = np.roll(z, 1, axis=1)
                if signed:
                    signs = signs * (1-(z[:, 0].astype(int) & 2))
            for tx in range(2):
                s = signs
                if tx and signed:
                    ex = expd[z].sum(axis=1) % 4
                    assert not (ex % 2).any()
                    s = s*(1-ex)
                traces[rev, a, fi, tx] = s[(z == (xy ^ (tx*D))).all(axis=1)].sum()
    ans = []
    for parity in (1, -1):
        diff = traces[..., 0] + parity*traces[..., 1]
        assert not (diff % 2).any()
        tr = (diff//2) @ chars
        d, revs = {}, {}
        for r, t in PS:
            c = [(1, 0, -1, 0)[(k*r) % 4] for k in range(4)]
            n = sum(c[k]*tr[0, k, t] for k in range(4))
            assert n % 192 == 0
            d[r, t] = n//192
            if not r % 2:
                n = sum(c[k]*tr[1, k, t] for k in range(4))
                assert n % 192 == 0
                revs[r, t] = n//192
                assert not (d[r, t] - revs[r, t]) % 2
        assert sum(d[p]*chars[0, p[1]] for p in PS) == len(xy)//2
        ans.append((d, revs))
    return ans


def all_blocks(signed, chars, etas, global_labels=False):
    result = Counter()
    hs = sum((halves(h, signed, chars, etas, global_labels) for h in (0, D)), [])
    for p, q in product(PS, repeat=2):
        orbit = [(p, q), (q, p), (conj(p), conj(q)), (conj(q), conj(p))]
        if (p, q) != min(orbit):
            continue
        stab = [j for j, k in enumerate(orbit) if k == (p, q)]
        vs = [sum(x for x in
                  (d[p]*d[q] if j == 0 else f[p]*f[q] if j == 2 else d[p] for d, f in hs))
              for j in stab]
        cs = sorted({tuple((-1)**((v & j).bit_count()) for j in stab) for v in range(4)})
        for s in cs:
            n = sum(i*j for i, j in zip(vs, s))
            assert not n % len(stab) and n >= 0
            result[p, q, s] = n//len(stab)
    return result


def main(global_labels=False):
    c, eta = characters()
    x, yb = (all_blocks(s, c, eta, global_labels) for s in (True, False))
    for name, ds in (("signed X", x), ("unsigned Y", yb), ("X+Y", x+yb)):
        pos = [int(u) for u in ds.values() if u]
        print(name, "nonempty complex irrep blocks", len(pos), "max", max(pos),
              "sum squares", sum(a*a for a in pos), "sum dimensions",
              sum(k*c[0,p[1]]*c[0,q[1]]*len({(p,q),(q,p),(conj(p),conj(q)),(conj(q),conj(p))})
                  for (p,q,s),k in ds.items()))
    assert sum(i*i for i in yb.values()) == (8265806778076 if global_labels else 292348)
    print("dimension of signed-to-unsigned intertwiners", sum(x[k]*v for k,v in yb.items()))


if __name__ == "__main__":
    print("H, all physically indexed rows prior to zero-diagonal deletion")
    main()
    print("Global even quotient, trivial repeated-Pauli signed top / all unsigned bottom")
    main(True)
