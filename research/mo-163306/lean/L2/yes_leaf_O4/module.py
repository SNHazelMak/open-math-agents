"""Search the strict model with elementary CD factors and central action images.

Four-bit vectors are I/R with coordinates u,p,q,r. Two-bit vectors are R.
The two ambient operators D,E vanish on u. T is projection onto u,p;
[X,t] and [Y,t] are u,p. All three operators annihilate R.
"""
from itertools import product
from random import Random


def span(vectors):
    s = {0}
    for v in vectors:
        if v not in s:
            s.update([v ^ w for w in s])
    return s


def operator(cols):
    return [(cols[0] if x & 1 else 0) ^ (cols[1] if x & 2 else 0)
            ^ (cols[2] if x & 4 else 0) ^ (cols[3] if x & 8 else 0)
            for x in range(16)]


def table():
    ops = [operator((0,) + c) for c in product(range(4), repeat=3)
           if len(span(c)) > 1]
    for d, e in product(ops, repeat=2):
        if sum(a == b == 0 for a, b in zip(d, e)) != 2:
            continue
        def lifts(p):
            # [d,t]=w+b, [e,t]=c; [w,X]=2, [w,Y]=3.
            return [(x, y) for x in range(d[p] ^ (p+1), 16, 4) for y in range(e[p], 16, 4)
                    if not d[x] and not e[y] and e[x] == d[y]]
        for (fx, gx), (fy, gy) in product(lifts(1), lifts(2)):
            f = [fx, fy, gx, gy]
            # Faithful action on D Phi(N)/Phi(N) needs independent f-matrices.
            for b, c in product(range(16), repeat=2):
                if any(len(span(col)) < 4 for col in
                       (d + [b%4], e + [c%4], [i^j for i,j in zip(d,e)] + [(b^c)%4])):
                    continue
                if any((d[i], e[i]) == (b % 4, c % 4) for i in range(0, 16, 4)):
                    continue  # v corrected by i is central in N
                for z in range(e[b] ^ d[c], 16, 4):
                    m, n = span(f + [z]), span([16+b, c, z])
                    if len(m) != len(n) or len(m) < 4:
                        continue
                    for s in range(d[b], 16, 4):
                        if d[s] or e[s] != d[z]:
                            continue
                        for h in range(e[c], 16, 4):
                            if e[h] or d[h] != e[z]:
                                continue
                            pm, pn = span(m | {s,h}), span(n | {s,h})
                            if len(pm) != 2 * len(pn):
                                continue
                            if len(span(pm | pn | {1,2})) < 32:
                                continue
                            if any(i in pn and j in pn for i,j in [(fx,gx),(fy,gy),(fx^fy,gx^gy)]):
                                continue
                            yield [d[2],d[4],d[8],e[2],e[4],e[8],fx,fy,gx,gy,b,c,z,s,h]


if __name__ == '__main__':
    count, sample = 0, []
    rnd = Random(4)
    for row in table():
        count += 1
        if count <= 12:
            sample.append(row)
        elif rnd.randrange(count) < 12:
            sample[rnd.randrange(12)] = row
    print(count)
    print(*sample, sep='\n')
