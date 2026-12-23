"""Test the componentwise, rather than single-component, reading of D1."""
from itertools import product
from A2_ver1_check import table, isos, d8, q8, s3, v4


def cyclic(n):
    return table(range(n), lambda x, y: (x + y) % n)


def direct(g, h):
    return table(product(range(len(g)), range(len(h))),
                 lambda x, y: (g[x[0]][y[0]], h[x[1]][y[1]]))


def automorphisms(g, gens):
    return set(isos(g, g, gens))


base = automorphisms(s3, [1, 2])
assert len(base) == 6
for label, x, gens in [("C2", cyclic(2), [1]), ("C4", cyclic(4), [1]),
                      ("V4", v4, [1, 2]), ("D8", d8, [1, 2]),
                      ("Q8", q8, [1, 2])]:
    m = len(x)
    ax = automorphisms(x, gens)
    central = [z for z in range(m) if x[z][z] == 0
               and all(x[z][a] == x[a][z] for a in range(m))]
    for p in (3, 5):
        odd = cyclic(p)
        ap = automorphisms(odd, [1])
        n = direct(x, odd)
        ngens = [a*p for a in gens] + [1]
        an = automorphisms(n, ngens)
        assert an == {tuple(f[i]*p + h[j] for i, j in product(range(m), range(p)))
                      for f, h in product(ax, ap)}
        if p != 3:
            continue
        g = direct(s3, n)
        ag = automorphisms(g, [m*p, 2*m*p] + ngens)
        # S3 elements are indexed 2*i+j for a rotation i and reflection bit j.
        expected = {
            tuple((b[k]*m + x[z if k % 2 else 0][f[i]])*p + h[j]
                  for k, i, j in product(range(6), range(m), range(p)))
            for b, z, f, h in product(base, central, ax, ap)
        }
        assert ag == expected
        print(label, "x C3: |Aut(N)|", len(an), "|Aut(S3 x N)|", len(ag))
print("PRODUCT CHECK PASS")
