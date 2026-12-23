"""Referee: enumerate all least q-tails (condition (i)) for prefixes with digits <= BMAX, every t,
and run the tail_check analysis (genuine orbits with a = 1 and a = b_1)."""
import sys
from collections import Counter
from flint import fmpz

from tail_check import analyse


def divisors(n):
    res = [1]
    for p, e in fmpz(n).factor():
        p = int(p)
        cur = list(res)
        for _ in range(e):
            cur = [x*p for x in cur]
            res.extend(cur)
    return res


def tails_of_prefix(prefix):
    A, B, C, D = 1, 0, 0, 1
    for b in prefix:
        A, B, C, D = A*b + B, A*b, C*b + D, C*b
    N = 2*A*(A + C)
    al = A*D + B*C + 2*A*B
    ga = 2*B*(B + D)
    out = []
    for dl in divisors(N*ga*ga):
        if dl <= ga or (dl - ga) % al:
            continue
        t = (dl - ga)//al
        if t < prefix[-1]:
            continue
        num = N*t*t
        if num % dl:
            continue
        q = num//dl
        if q > t:
            out.append((tuple(prefix) + (t,), q))
    return out


def prefixes(n, bmax):
    def rec(p, lo):
        if len(p) == n:
            yield list(p)
            return
        for b in range(lo, bmax+1):
            p.append(b)
            yield from rec(p, b)
            p.pop()
    yield from rec([], 1)


if __name__ == '__main__':
    cnt, bad = Counter(), []
    args = list(map(int, sys.argv[1:]))
    nonunit = []
    for L, bmax in zip(args[::2], args[1::2]):
        n = 0
        for pre in prefixes(L-1, bmax):
            for word, q in tails_of_prefix(pre):
                n += 1
                before = cnt['tails']
                for a in sorted({1, word[0]}):
                    c0 = sum(v for k, v in cnt.items() if k.startswith('nonunit'))
                    analyse(word, q, a, cnt, bad)
                    if sum(v for k, v in cnt.items() if k.startswith('nonunit')) > c0 and a == 1:
                        nonunit.append((word, q))
        print('L', L, 'BMAX', bmax, 'tails', n, flush=True)
    print(dict(cnt))
    print('nonunit words:', nonunit[:30])
    print('violations:', len(bad))
    for x in bad[:40]:
        print(x)
