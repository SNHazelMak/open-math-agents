"""Finite binary check for O4.equalEven EE1, [I:U]=2 (no dependencies)."""
from functools import lru_cache


def choices(a):
    return range(1 + (1 << max(a).bit_length()))


def sums(xs):
    s = [0]
    for x in xs:
        s.extend([v ^ x for v in s])
    return s


def canon(xs):
    """Choose coordinates for the span, in order of first independence."""
    d = {0: 0}
    for x in xs:
        if x not in d:
            d.update({u ^ x: v + len(d) for u, v in d.items()})
    return tuple(d[x] for x in xs)


@lru_cache(None)
def test(row):
    a, b, d, t, z, h = row
    mat = [sums([a, b, 0, t]), sums([0, a, 0, d]), sums([0, 0, z, h])]
    cols = [sums(c)[1:] for c in zip(*mat)][1:]
    rows = list(zip(*cols))
    if min(len(set(r) | {0}) for r in rows) < 4:
        return None
    n = 1 << max(row).bit_length()
    def cov(y):
        return sum(y in r for r in rows), sum(y in c for c in cols)
    ys = [cov(y) for y in range(1, n)]
    return tuple(sorted(ys)), ys[0]


def triples():
    for d in (2, 3, 4):
        for t in choices([2, d]):
            xs = (1, 2, d, t)
            for z in choices(xs):
                if not z:
                    continue
                for h in choices((*xs, z)):
                    if h in (0, z):
                        continue
                    r = test(canon((*xs, z, h)))
                    if not r:
                        continue
                    for Z in choices((*xs, z, h)):
                        if Z in (0, z):
                            continue
                        for H in choices((*xs, z, h, Z)):
                            if H in (0, Z) or H ^ h in (0, Z ^ z):
                                continue
                            s = test(canon((*xs, Z, H)))
                            if not s or s[0] != r[0]:
                                continue
                            v = test(canon((*xs, Z ^ z, H ^ h)))
                            if not v or v[0] != r[0]:
                                continue
                            yield r, s, v


if __name__ == "__main__":
    count = 0
    for data in triples():
        for profile, alpha in data:
            assert profile[-2] < alpha == profile[-1] and alpha[0] == 6
        count += 1
    print("equal-profile triples:", count)
