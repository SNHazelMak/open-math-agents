"""Verify the cut representatives in L2, using integer masks only."""

from itertools import combinations


def mask(sites):
    return sum(1 << s for s in sites)


def digits(c):
    return "".join(str(s) for s in range(8) if c & (1 << s))


def canonical(c):
    return c if c & 1 else c ^ 255


def main():
    pi = {}
    for cycle in ((0, 4, 2, 6), (1, 3, 7, 5)):
        pi.update(zip(cycle, cycle[1:] + cycle[:1]))

    cuts = {mask((0,) + rest) for rest in combinations(range(1, 8), 3)}
    representatives = (
        "0123 0124 0126 0127 0134 0135 0136 0145 0147 0235 0236 0246 0367"
    ).split()
    covered = set()
    for rep in representatives:
        start = c = mask(map(int, rep))
        orbit = []
        for _ in range(4):
            if c in orbit:
                break
            orbit.append(c)
            c = canonical(mask(pi[s] for s in range(8) if c & (1 << s)))
        assert c == start and not covered.intersection(orbit)
        covered.update(orbit)
        print(" ".join(map(digits, orbit)))
    assert covered == cuts and len(covered) == 35
    print("Verified: 13 disjoint orbits cover all 35 unordered cuts.")


if __name__ == "__main__":
    main()
