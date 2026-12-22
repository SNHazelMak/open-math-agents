"""Independent matrix and automorphism-stabilizer enumeration for C5."""
from itertools import product


def verify(a, b):
    n, m = 2**a, 2**b
    d = n // m
    I = (1, 0, 0, 1)

    # (u,v,w,z) denotes the matrix [[u,d*v],[w,z]] on columns.
    def mul(g, h):
        u, v, w, z = g
        i, j, k, l = h
        return ((u*i+d*v*k) % n, (u*j+v*l) % m,
                (w*i+z*k) % m, (d*w*j+z*l) % m)

    def act(g, p):
        u, v, w, z = g
        i, j = p
        return ((u*i+d*v*j) % n, (w*i+z*j) % m)

    A = list(product(range(n), range(m)))
    U = list(product(range(1, n, 2), range(m), range(m), range(1, m, 2)))
    inv = {}
    for g in U:
        u, v, w, z = g
        s = pow(u*z - d*v*w, -1, n)
        inv[g] = (s*z % n, -s*v % m, -s*w % m, s*u % m)
        assert mul(g, inv[g]) == I
    left = {g for g in U if mul(g, g) == I}
    total, orbits, split, other, minimum = len(left), 0, [], [], None
    while left:
        g = min(left)
        orbits += 1
        orbit = {mul(mul(h, g), inv[h]) for h in U}
        assert orbit <= left
        left -= orbit
        C = [h for h in U if mul(h, g) == mul(g, h)]
        assert len(C)*len(orbit) == len(U)
        norm = set()
        fixed = set()
        for p in A:
            i, j = act(g, p)
            norm.add(((i+p[0]) % n, (j+p[1]) % m))
            if (i, j) == p:
                fixed.add(p)
        assert norm <= fixed
        ker = len(A)//len(norm)
        size = ker*len(C)
        if size <= 2*len(A):
            split.append((g, size, 'C4' if b == 1 and (1+n//4, 1, 1, 1) in orbit else 'other'))
        else:
            minimum = size if minimum is None else min(size, minimum)
        # Extra check: allow t^2=p modulo the norm subgroup, up to C-action.
        rest = fixed - norm
        while rest:
            p = min(rest)
            images = {act(h, p) for h in C}
            cosets = {((i+x) % n, (j+y) % m) for i, j in images for x, y in norm}
            assert cosets <= rest
            rest -= cosets
            stab = size//(len(cosets)//len(norm))
            if stab <= 2*len(A):
                other.append((g, p, stab))
    print(f'{a},{b} |P|={2*n*m} actions={total} classes={orbits} '
          f'min_nonhit={minimum} split={split} nonsplit={other}')


for b in range(1, 4):
    for a in range(8-b, 12-b):
        verify(a, b)
