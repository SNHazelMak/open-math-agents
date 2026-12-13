"""EXACT finite search: permutation-ansatz AME(4,4) factors for the coarse twisted-swap symmetry.

For a 4-letter alphabet with diagonal labels lambda_x = i^{l(x)} and a self-orthogonal Latin square f
of order 4, the vector psi(a,b,c,d) = phi(a,b)[c=f(a,b)][d=f(b,a)]/4 is AME(4,4) and satisfies
lambda_a lambda_c psi(b,a,d,c) = kappa psi(a,b,c,d) for suitable unimodular phi iff
  l(a) + l(f(a,a)) = k  and  l(a)+l(b)+l(f(a,b))+l(f(b,a)) = 2k  (mod 4)  (kappa = i^k).
Lists achievable k for every label multiset, then the product decompositions of the coarse Lambda
(uniform over fourth roots, multiplicity 4) into two order-4 factors, and their achievable kappa products.
"""
from itertools import permutations, product
from collections import defaultdict

rows = list(permutations(range(4)))
sq = []
for r0 in rows:
    for r1 in rows:
        if any(r0[i] == r1[i] for i in range(4)):
            continue
        for r2 in rows:
            if any(r2[i] in (r0[i], r1[i]) for i in range(4)):
                continue
            r3 = tuple(6 - r0[i] - r1[i] - r2[i] for i in range(4))
            sq.append((r0, r1, r2, r3))
sols = [f for f in sq if len({(f[a][b], f[b][a]) for a in range(4) for b in range(4)}) == 16]
print("Latin squares of order 4:", len(sq), " self-orthogonal:", len(sols))

achievable = defaultdict(set)
for labels in product(range(4), repeat=4):
    key = tuple(sorted(labels))
    for f in sols:
        for k in range(4):
            if all((labels[a] + labels[f[a][a]]) % 4 == k for a in range(4)) and \
               all((labels[a] + labels[b] + labels[f[a][b]] + labels[f[b][a]]) % 4 == (2 * k) % 4
                   for a in range(4) for b in range(4)):
                achievable[key].add(k)
for key in sorted(set(tuple(sorted(l)) for l in product(range(4), repeat=4))):
    print("label multiset", key, "achievable k:", sorted(achievable[key]))

target = (0,) * 4 + (1,) * 4 + (2,) * 4 + (3,) * 4
print("\nfactorisations Lambda = Lambda_a (x) Lambda_b with uniform product spectrum:")
seen = set()
for A in set(tuple(sorted(l)) for l in product(range(4), repeat=4)):
    for B in set(tuple(sorted(l)) for l in product(range(4), repeat=4)):
        if (B, A) in seen:
            continue
        if tuple(sorted((x + y) % 4 for x in A for y in B)) == target:
            seen.add((A, B))
            ks = sorted({(ka + kb) % 4 for ka in achievable[A] for kb in achievable[B]})
            print(" ", A, B, "achievable mu exponents:", ks)
