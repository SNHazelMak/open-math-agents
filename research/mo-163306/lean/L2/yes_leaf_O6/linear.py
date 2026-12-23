"""F2 layer constraints for a triangle coupled to J3 and an extra direction d."""
from itertools import product


def span(xs):
    out = {0}
    for x in xs:
        out |= {x ^ y for y in out}
    return out


def linear(x, images):
    value = 0
    for i, image in enumerate(images):
        if x >> i & 1:
            value ^= image
    return value


z = [1, 2, 3]
edges = [(0, 1), (0, 2), (1, 2)]
vectors = range(16)
for q1, q2, r in product(range(4), repeat=3):
    q = [linear(i, [q1, q2, q1 ^ q2, r]) for i in vectors]
    for u in product(vectors, repeat=3):
        s = u[0] ^ u[1] ^ u[2]
        if not q[s] or not s & 8:
            continue
        t = [q[u[i]] ^ (z[i] if u[i] >> i & 1 else 0) for i in range(3)]
        if max(t) > 1:
            continue
        extra = [(z[j] if u[i] >> j & 1 else 0) ^ (z[i] if u[j] >> i & 1 else 0)
                 for i, j in edges]
        if max(extra) > 1:
            continue
        for tri in [0, 1]:
            lists = [[x for x in vectors if x >> 3 == extra[k] and (x >> (3 - i - j) & 1) == tri
                      and q[x] == linear(x & (1 << i | 1 << j), z)]
                     for k, (i, j) in enumerate(edges)]
            for v in product(*lists):
                if len(span(v)) != 4 or len({q[x] for x in span(v)}) != 2:
                    continue
                p = [8 * x for x in t]
                for x, (i, j) in zip(v, edges):
                    p[i] ^= x & (1 << j)
                    p[j] ^= x & (1 << i)
                y2 = p[0] ^ p[1] ^ p[2] ^ v[0] ^ v[1] ^ v[2]
                if len(span([*v, *p])) != 4 * len(span([s, y2])):
                    continue
                if len(span([*v, *u])) != 16:
                    continue
                w = [v[0] ^ v[1], v[0] ^ v[2], v[1] ^ v[2]]
                lines = [span([s, u[i], w[i]]) for i in range(3)]
                phi = [span([*lines[i], y2, p[i]]) for i in range(3)]
                if any(len(set(map(len, groups))) != 1 or len({len({q[x] for x in g}) for g in groups}) != 1
                       for groups in [lines, phi]):
                    continue
                if any(w[i] in span([s, y2]) for i in range(3)):
                    continue
                print(q1, q2, r, 'u', u, 'v', v, 'p', p, 's', s, 'y2', y2, 'w', w,
                      'ranks', [len(lines[0]), len(phi[0])])
