# Independent re-implementation of T2 Section 6 from the text (not from T2_check_arith.g).
# Loops use only crude a-priori ranges; all pruning is by the exact tests of the text.
# Mutant flags let us see which ingredients are load-bearing.
import sys, functools, itertools

INF = 10**9

def parts(k, hi, total):
    """nonincreasing lists of length k, entries in [1,hi], sum <= total"""
    if k == 0:
        yield ()
        return
    for i in range(min(hi, total - (k - 1)), 0, -1):
        for rest in parts(k - 1, i, total - i):
            yield (i,) + rest

def make(flags):
    @functools.lru_cache(maxsize=None)
    def rows(q, e, a, cap):
        out = []
        for r in range(2, cap + 1):
            if r > cap:  # crude
                break
            any_r = False
            for tail in parts(r - 1, e, cap - e):
                if r == 2 and tail[0] > a:
                    continue
                z = (e,) + tail
                n = sum(z)
                L = sum(min(a, x) for x in z)
                if L + n > cap:   # D0 >= n (crude, proven in text)
                    continue
                any_r = True
                g0 = 1 if (r == 2 and a == 1 and flags.get('g_rank2', True)) else 0
                for d in range(3, cap + 1):
                    if L + n + (d - 1) > cap:  # crude
                        break
                    dmax = min(d - 2, len(set(tail)))
                    if r == 2 or (r == 3 and d == 3):
                        dmax = 0
                    for delta in sorted(set([0, dmax])):
                        branch = delta > 0
                        s = r
                        if branch and 1 in tail:
                            s = r - 1
                        m0 = d * s
                        for b in parts(d - 1, e, cap):
                            D0 = n - delta + sum(sum(min(bi, zj) for zj in z) for bi in b)
                            if L + D0 + g0 > cap:
                                continue
                            b2 = b[0]
                            for v in [0] + list(range(2, cap - L - D0 - g0 + 1)):
                                if r == 2 and v < flags.get('v2min', 5):
                                    continue
                                if r == 3 and v < flags.get('v3min', 2):
                                    continue
                                if v == 0:
                                    ub = n + b2 + sum(b)
                                    c3 = ub
                                elif b2 < e:
                                    ub = n + 1 + v * (v - 1) // 2 + b2 + sum(b)
                                    c3 = n + 2 * b2 + sum(b) + sum((j + 1) * b[j] for j in range(d - 1))
                                else:
                                    ub = INF
                                    c3 = INF
                                if not flags.get('use_ub', True):
                                    ub = INF
                                if ub < q:
                                    continue
                                lam = 2 if (c3 < q and flags.get('lam', True)) else 0
                                if branch:
                                    c0 = d + r - 2
                                elif a == 1:
                                    c0 = r if flags.get('c_r', True) else 1
                                else:
                                    c0 = 1
                                ctrl = r == 2 and (d == 3 or tail[0] == 1)
                                out.append(dict(r=r, d=d, n=n, L=L, D0=D0, v=v, g0=g0, c0=c0,
                                                m0=m0, lam=lam, ub=ub, ctrl=ctrl))
            if not any_r and r > 2:
                # larger r only increases n and L
                break
        return out

    def h0(m, w):
        h = 0
        while w * 2 ** h < m:
            h += 1
        return h

    def cap_of(q, G, X, C):
        g = G['g0']
        if X is not None:
            h = h0(G['m0'], X['r'] - 1)
            if flags.get('eq1', True) and X['r'] <= 3:
                if X['v'] < h + max(0, G['m0'] - (X['r'] - 1) * X['d']) + G['lam']:
                    return -1
            if flags.get('graise', True) and G['ctrl']:
                g = max(g, h)
        if G['L'] + G['D0'] + G['v'] + g > C:
            return -1
        return min(G['ub'], C + G['n'] - G['L'] - G['c0'] - g)

    def sweep(q, depth=3):
        cnt = [0, 0, 0]
        for e in range(3, q + 1):
            for a in range(1, e):
                for X in rows(q, e, a, q):
                    if X['v'] == 0:
                        continue
                    cx = cap_of(q, X, None, q)
                    if cx < q:
                        continue
                    cnt[0] += 1
                    for P in rows(q, e, a, cx):
                        cp = cap_of(q, P, X, cx)
                        if cp < q:
                            continue
                        cnt[1] += 1
                        for R in rows(q, e, a, cp):
                            cr = cap_of(q, R, P, cp)
                            if cr < q:
                                continue
                            cnt[2] += 1
        return cnt
    return sweep

if __name__ == '__main__':
    variants = {
        'faithful': {},
        'no_eq1': {'eq1': False},
        'no_lambda': {'lam': False},
        'v2min4': {'v2min': 4},
        'no_graise': {'graise': False},
        'no_ub': {'use_ub': False},
        'no_c_r': {'c_r': False},
    }
    which = sys.argv[1:] or list(variants)
    for name in which:
        sweep = make(variants[name])
        for q in range(17, 23):
            print(name, q, sweep(q), flush=True)
