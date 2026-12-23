"""F2 consistency screen: h1=g1*t is odd, h2=g2 and h3=g3 are even."""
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
actions = [[linear(x, v) for x in L] for v in
           [[1, 0, 0, 2], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 2]]]
A, B, C, T = actions
Y = [A[x] ^ B[x] ^ C[x] for x in L]
for q1, q2, r in product(range(4), repeat=3):
    Q = [linear(i, [q1, q2, q1 ^ q2, r]) for i in L]
    for ps in product(*[[x for x in L if not f[x]] for f in actions[:3]]):
        if ps[0] & 8:
            continue
        vs = [[x for x in L if (Q[x] ^ actions[i][x]) == actions[j][ps[i]]
               and (Q[x] ^ actions[j][x]) == actions[i][ps[j]]] for i, j in edges]
        if not all(vs):
            continue
        us = [[x for x in L if (Q[x] ^ actions[i][x]) == T[ps[i]]] for i in range(3)]
        for v in product(*vs):
            if C[v[0]] ^ B[v[1]] ^ A[v[2]]:
                continue
            mv = span(v)
            if len(mv) != 4 or len({Q[x] for x in mv}) > 2:
                continue
            p = span([*v, *ps])
            y2 = ps[0] ^ ps[1] ^ ps[2] ^ v[0] ^ v[1] ^ v[2]
            w = [v[0] ^ v[1], v[0] ^ v[2], v[1] ^ v[2]]
            for u in product(*us):
                if any(T[v[k]] ^ actions[i][u[j]] ^ actions[j][u[i]]
                       for k, (i, j) in enumerate(edges)):
                    continue
                s = u[0] ^ u[1] ^ u[2]
                if not s or len(span([*p, *u])) != 16:
                    continue
                pn = span([s, y2])
                if len(p) != 4 * len(pn) or any(x in pn for x in w):
                    continue
                if len({Q[x] for x in mv}) != len({0, Q[s]}):
                    continue
                lines = [span([s, u[i], w[i]]) for i in range(3)]
                phi = [span([*lines[i], y2, ps[i]]) for i in range(3)]
                if any(len(set(map(len, groups))) != 1 or len({len({Q[x] for x in g}) for g in groups}) != 1
                       for groups in [lines, phi]):
                    continue
                if len(span([actions[i][x] for i in range(3) for x in mv])) != len(span([1, Y[s], T[s]])):
                    continue
                print(q1, q2, r, 'u', u, 'v', v, 'p', ps, 's', s, 'y2', y2, 'w', w,
                      'ranks', [len(lines[0]), len(phi[0])])
