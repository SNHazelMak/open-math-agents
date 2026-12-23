"""Elementary K_D models with distinct [K_M,M] and [K_N,N]."""
from collections import Counter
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


edges = [(0, 1), (0, 2), (1, 2)]
L = range(16)
for first, last in [([2, 2, 1, 0], [3, 2, 1, 1]), ([2, 0, 3, 0], [3, 0, 3, 1])]:
    act = [[linear(x, v) for x in L] for v in [first, [0, 2, 0, 0], [0, 0, 3, 0], last]]
    A, B, C, T = act
    Y = [A[x] ^ B[x] ^ C[x] for x in L]
    count = Counter()
    examples = []
    for ps in product(*[[x for x in L if not f[x]] for f in act[:3]]):
        vs = [[x for x in L if act[i][x] == act[j][ps[i]]
               and act[j][x] == act[i][ps[j]]] for i, j in edges]
        us = [[x for x in L if act[i][x] == T[ps[i]]] for i in range(3)]
        for v in product(*vs):
            if C[v[0]] ^ B[v[1]] ^ A[v[2]]:
                continue
            p = span([*v, *ps])
            w = [v[0] ^ v[1], v[0] ^ v[2], v[1] ^ v[2]]
            y2 = ps[0] ^ ps[1] ^ ps[2] ^ v[0] ^ v[1] ^ v[2]
            for u in product(*us):
                if any(T[v[k]] ^ act[i][u[j]] ^ act[j][u[i]] for k, (i, j) in enumerate(edges)):
                    continue
                if len(span([*p, *u, 8])) != 16:
                    continue
                s = u[0] ^ u[1] ^ u[2]
                pn = span([8, s, y2])
                lines = [span([8, s, u[i], w[i]]) for i in range(3)]
                phi = [span([*lines[i], y2, ps[i]]) for i in range(3)]
                mv = span(v)
                losses = (len(mv) != len(span([8, s])), len(p) != 2 * len(pn),
                          any(x in pn for x in w), len(set(map(len, lines))) > 1,
                          len(set(map(len, phi))) > 1,
                          len(span([act[i][x] for i in range(3) for x in mv])) != len(span([1, Y[s], T[s]])))
                count[losses] += 1
                if all(len(g) > len(span([8, s])) for g in lines) and not losses[0] and not losses[1]:
                    examples.append((sum(losses), u, v, ps, s, y2, w, losses))
    print(first, 'layer rows', sum(count.values()), 'E faithful', sum(k for key,k in count.items() if not key[2]))
    print('examples', len(examples), sorted(examples)[:2])
