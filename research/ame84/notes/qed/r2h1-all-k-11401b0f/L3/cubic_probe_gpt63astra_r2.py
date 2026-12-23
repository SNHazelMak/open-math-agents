"""Exploratory exact tests of the cubic consistency system from round 1."""
from itertools import combinations
from random import Random


def probe(n, rng, density, paired):
    sites = [(3 if paired else 1) << j for j in range(0, n, 2 if paired else 1)]
    vectors = list(range(1 << n))
    weight = [sum(bool(x & s) for s in sites) for x in vectors]
    permitted = [x for x in vectors if 0 < weight[x] <= len(sites) // 2]
    tri = [sum(1 << i for i in ijk) for ijk in combinations(range(n), 3)
           if rng.random() < density]
    f = [sum((x & mask) == mask for mask in tri) % 2 for x in vectors]
    df = [sum((f[x] ^ f[x ^ (1 << i)]) << i for i in range(n))
          for x in vectors]
    width = n * n
    basis = {}
    constraints = 0
    inconsistent = False
    for u in permitted:
        complement = sum(s for s in sites if u & s == 0)
        v = complement
        while v > u:
            if weight[v] <= len(sites) // 2 and df[u] ^ df[v] ^ df[u ^ v] == 0:
                constraints += 1
                row = sum(((v if (u >> i) & 1 else 0) ^ (u if (v >> i) & 1 else 0))
                          << (i*n) for i in range(n))
                row = (row << 1) | (f[u] ^ f[v] ^ f[u ^ v])
                while row > 1:
                    pivot = row.bit_length()
                    if pivot not in basis:
                        basis[pivot] = row
                        break
                    row ^= basis[pivot]
                if row == 1:
                    inconsistent = True
            v = (v - 1) & complement
    return len(tri), constraints, len(basis), inconsistent


if __name__ == "__main__":
    rng = Random(1)
    print("n, paired, density: (monomials, constraints, rank, inconsistent)")
    for n in [6, 8, 10, 12, 14, 16]:
        for paired in ([False, True] if n <= 12 else [True]):
            for density in [0.05, 0.15, 0.5]:
                print(n, paired, density, [probe(n, rng, density, paired) for _ in range(3)])
