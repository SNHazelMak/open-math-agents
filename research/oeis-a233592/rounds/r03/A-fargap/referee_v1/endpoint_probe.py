"""Probe the endpoint candidates of caps.py before/after the final refinement (C3 remark)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from caps import shape, coset, prod, affine, sub, F


def probe(L, cutoff, depth, s, n, p=None, r=None, path=()):
    if p is None:
        p, r = [F(1), F(-1)], [F(1)]
    t = F(1, cutoff)
    a, b, el, eu = shape(p, r, t)
    B = cutoff / L - 2
    if len(path) == depth:
        return
    for end in ([False, True] if len(path) >= 2 else [False]):
        f = 2 if end else 1
        lo = B / (f * B + 1) - eu
        hi = max(a * L / f, (a * cutoff + b + eu) / (f * B + 1)) - el
        if not path:
            lo = max(lo, F(2))
        for h, ss, nn in coset(a, b, s, n, lo, hi):
            u = prod(affine(a, b - h), r)
            v = sub(p, u)
            if not end:
                probe(L, cutoff, depth, ss, nn, u, v[1:], path + (h,))
            else:
                A, C, EL, EU = shape(u, v[1:], t)
                for z, sss, nnn in coset(A / 2, (C - 1) / 2, ss, nn, (-EU - 1 / (B + 1)) / 2, -EL / 2):
                    q0 = cutoff + (sss - cutoff) % nnn
                    _, _, ELL, EUU = shape(u, v[1:], F(1, q0))
                    ok = -EUU - 1 / (q0 / L - 1) <= 2 * z <= -ELL
                    print('endpoint cand path', [str(x) for x in path + (h,)], 'res', sss, 'mod', nnn,
                          'diff 2z =', 2 * z, 'refined window [%s, %s]' % (float(-EUU - 1 / (q0 / L - 1)), float(-ELL)),
                          'q0', q0, 'survives' if ok else 'fails')


probe(F(13, 4), 10000, 5, 1, 2)
print('--- even 169/50')
probe(F(169, 50), 10000, 4, 0, 2)
