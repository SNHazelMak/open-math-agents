"""Exact supplemental checks for the independent S3 round-2 review."""

from itertools import combinations, product

from verify_toy_certificate_claudeopus55_r2 import check_cert


CYCLES = ((0, 4, 2, 6), (1, 3, 7, 5))
PI = {c[t]: c[(t + 1) % 4] for c in CYCLES for t in range(4)}
POSITION = {s: (c, t) for c in CYCLES for t, s in enumerate(c)}


def check_local_support():
    actual = set()
    for size in range(9):
        for sites in combinations(range(8), size):
            s = frozenset(sites)
            if len(s | {PI[t] for t in s}) <= 4 and not any(set(c) <= s for c in CYCLES):
                actual.add(s)
    expected = {frozenset(s) for size in range(3) for s in combinations(range(8), size)}
    expected |= {frozenset(set(c) - {t}) for c in CYCLES for t in c}
    assert actual == expected
    print(f"Admissible local supports: {len(actual)} (all sizes <=2 and eight triples)")


def check_positive_controls():
    def graph_check(n, edges):
        for small in combinations(range(n), n // 2):
            large = set(range(n)) - set(small)
            for size in range(1, len(small) + 1):
                for rows in combinations(small, size):
                    assert any(sum(frozenset((i, j)) in edges for i in rows) % 2 for j in large)

    pentagon = {frozenset((i, (i + 1) % 5)) for i in range(5)}
    graph_check(5, pentagon)
    graph_check(6, pentagon | {frozenset((i, 5)) for i in range(5)})
    ternary = [(a, b, (a + b) % 3, (a + 2 * b) % 3) for a, b in product(range(3), repeat=2)]
    for i, j in combinations(range(4), 2):
        assert len({(x[i], x[j]) for x in ternary}) == 9
    print("Positive controls: exact cut-rank checks for the 5-cycle and 6-vertex wheel; "
          "all 6 two-coordinate ternary projections are bijective")


def check_terminal_examples():
    # Wires are (ket vertex, ket port, bra vertex, bra port, D exponent).
    def turn(wires, r_k, r_b):
        result = set()
        for i, s, j, v, e in wires:
            c, a = POSITION[s]
            d, b = POSITION[v]
            x, y = r_k[i], r_b[j]
            e ^= (sum(t % 4 == a for t in range(x)) + sum(t % 4 == b for t in range(y))) % 2
            result.add((i, c[(a - x) % 4], j, d[(b - y) % 4], e))
        return result

    example = {
        (i, s, (i + (s // 3)) % 3, s, 0)
        for i in range(3) for s in range(8)
    }
    max_edges = max(sum((i, j) == (a, b) for i, _, j, _, _ in example)
                    for a, b in product(range(3), repeat=2))
    assert max_edges == 3
    reflection = {
        (0, c[t], 0, c[(-t) % 4], int(t != 0)) for c in CYCLES for t in range(4)
    }
    max_aligned = max(sum(s == v and e == 0 for _, s, _, v, e in turn(reflection, (x,), (y,)))
                      for x, y in product(range(8), repeat=2))
    assert max_aligned == 2
    assert turn(reflection, (1,), (7,)) == reflection and (1 - 7) % 4 == 2
    print("Twisted terminals: a three-pair example has at most 3 edges per pair; "
          "a one-pair reflection has at most 2 aligned identity edges and a phase -1 stabilizer")


if __name__ == "__main__":
    check_local_support()
    check_positive_controls()
    check_terminal_examples()
    print(check_cert("toy_certificate_n4_d2_m4.json", 4, 2))
