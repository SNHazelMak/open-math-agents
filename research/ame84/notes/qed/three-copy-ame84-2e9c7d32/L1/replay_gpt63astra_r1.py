"""Exact L1 replay: Appendix B expansion and state-derived Appendix A controls."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, lcm, prod
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_baseline as blocks


class Poly(dict):
    """Each of six exponents fits in four bits (total degree at most 15)."""

    def __add__(self, other):
        p = Counter(self)
        p.update(other)
        return Poly((i, x) for i, x in p.items() if x)

    def __sub__(self, other):
        return self + (-1) * other

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly((i, x * other) for i, x in self.items())
        p = defaultdict(int)
        for i, x in self.items():
            for j, y in other.items():
                p[i + j] += x * y
        return Poly((i, x) for i, x in p.items() if x)

    __rmul__ = __mul__

    def __pow__(self, n):
        p = Poly({0: 1})
        for _ in range(n):
            p *= self
        return p


def symmetric(x, y, z):
    f, g, h = x + y + z, x*y + y*z + z*x, x*y*z
    a = f**2 - 3*g
    p = 2*f**3 - 9*f*g + 27*h
    return a, p, p**2 - 2*a**3


def factored():
    e, r, t, s, u, v = (Poly({16**i: 1}) for i in range(6))
    X, Y = e+r+t+s+u+v, e+r+t-s-u-v
    a, p, L = symmetric(e, r, t)
    b, q, H = symmetric(s, u, v)
    delta = a-b
    ordinary = Y**7 * (
        Y**6 * (46320*X*Y + 1022336*delta)
        + Y**4 * (556192*X*Y + 14728896*delta) * (a+b)
        + Y**2 * (4132128*X*Y + 62462400*delta) * (a**2 + 4*a*b + b**2)
        + Y * (6506500*X*Y + 76636560*delta) * (p*(a+4*b) - q*(b+4*a))
        + Y**3 * (755664*Y**2*(p+q) + 26970944*delta*(p-q))
        + 25309284*Y**2*(L-H) + 40401504*(L*(a+7*b) - H*(b+7*a))
    )
    X, Y = 4*(e+s)-r-t-u-v, 2*(e-s)+r+t-u-v
    A, B, C, D = r+t+u+v, t-r+u-v, r-t+u-v, u+v-r-t
    transposed = 243*A**10 * (
        49868*Y**3*(A*D + 11*B*C) + 36361*Y*A**2*(A*D - B*C)
        + 5509*Y**2*A**3 + 2010*X*A**4
    )
    return ordinary, transposed


def evaluate(p):
    free = Counter()
    constant = 0
    for key, value in p.items():
        counts = [(key >> (4*i)) & 15 for i in range(6)]
        assert sum(counts) == 15
        (x, y, z), (u, v, w) = sorted([sorted(counts[:3]), sorted(counts[3:])])
        k, h = 15-z-w, x+y+w
        if k <= 7:
            constant += value * 3**(15-k-min(h, 15-h))
        else:
            free[x, y, z, u, v, w] += value
    return constant, {k: v for k, v in free.items() if v}


def positive_control():
    print("Factored Appendix B, direct polynomial expansion:")
    (o, f), (t, g) = map(evaluate, factored())
    assert len(f) == 34 and g == {k: -v for k, v in f.items()}
    assert all(15-k[2]-k[5] == 8 for k in f)
    assert (o, t) == (-162437100831360, 162421843199616)
    assert Fraction(o+t, 3**15) == Fraction(-775168, 729)
    print("3^15 constants", o, t, "sum / 3^15 =", Fraction(o+t, 3**15))
    print("Active free coordinates: sorted triples (lex order), ordinary, transposed")
    for k in sorted(f):
        print(k, f[k], g[k])
    print("Archive contraction replay via ../check_baseline.py:")
    with ZipFile(blocks.ARCHIVE) as z:
        blocks.control15(z.read("witness15.json"))


PARITY = {3: ((1, 1), (1, 2)), 4: ((1, 1, 1), (1, 2, 3), (1, 3, 2))}
GRAPH = (
    (0, 4, 0, 0, 4, 1, 4, 4), (4, 0, 1, 4, 1, 3, 3, 0),
    (0, 1, 0, 1, 2, 4, 1, 4), (0, 4, 1, 0, 2, 2, 1, 0),
    (4, 1, 2, 2, 0, 1, 3, 2), (1, 3, 4, 2, 1, 0, 2, 2),
    (4, 3, 1, 1, 3, 2, 0, 0), (4, 0, 4, 0, 2, 2, 0, 0),
)
# Source replica at each output slot for e, r, r^2, s, rs, r^2s.
PERM = ((0, 1, 2), (2, 0, 1), (1, 2, 0), (1, 0, 2), (2, 1, 0), (0, 2, 1))


def code(d):
    B = PARITY[d]
    k = len(B)
    mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    for x in product(range(d), repeat=k):
        y = [0]*k
        for a, row in zip(x, B):
            for i, b in enumerate(row):
                y[i] = y[i] ^ mul[a][b] if d == 4 else (y[i] + a*b) % d
        yield x + tuple(y)


def verify_cuts(d):
    n = {3: 4, 4: 6, 5: 8}[d]
    cuts = list(combinations(range(n), n//2))
    if d in PARITY:
        words = set(code(d))
        assert len(words) == d**(n//2)
        for cut in cuts:
            assert len({tuple(w[i] for i in cut) for w in words}) == len(words)
    else:
        assert all(GRAPH[i][i] == 0 for i in range(n))
        assert all(GRAPH[i][j] == GRAPH[j][i] for i, j in combinations(range(n), 2))
        signs = [(p, (-1)**sum(p[i] > p[j] for i, j in combinations(range(4), 2)))
                 for p in permutations(range(4))]
        for cut in cuts:
            t = sorted(set(range(n)) - set(cut))
            det = sum(s*prod(GRAPH[i][t[p[j]]] for j, i in enumerate(cut))
                      for p, s in signs)
            assert det % 5
    print(f"AME({n},{d}): {len(cuts)} ordered-side balanced projections checked")
    return n


def assignments(counts):
    if not any(counts):
        yield ()
    for i, c in enumerate(counts):
        if c:
            new = list(counts)
            new[i] -= 1
            for w in assignments(new):
                yield (PERM[i],) + w


def code_moment(word, words):
    # Shift all replicas by the third input codeword; test the first two outputs.
    count = 0
    for x, y in product(words, repeat=2):
        inputs = (x, y, (0,)*len(word))
        if all(tuple(inputs[p[t]][i] for i, p in enumerate(word)) in words
               for t in (0, 1)):
            count += 1
    return count, 0  # d^n times the expectation


def graph_moment(word):
    n = len(word)
    b = [[0]*(2*n) for _ in range(2*n)]
    for i, j in combinations(range(n), 2):
        a = GRAPH[i][j]
        for x in (0, 1):
            for y in (0, 1):
                match = word[i].index(x) == word[j].index(y)
                z = (3*a*((x == y) - match)) % 5  # 1/2 = 3
                b[2*i+x][2*j+y] = b[2*j+y][2*i+x] = z
    sign = 1
    r = 0
    while b:
        h = len(b)
        pivot = next((i for i in range(h) if b[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i, j in combinations(range(h), 2) if b[i][j]), None)
            if pair is None:
                break
            pivot, j = pair
            for l in range(h):
                b[pivot][l] = (b[pivot][l] + b[j][l]) % 5
            for l in range(h):
                b[l][pivot] = (b[l][pivot] + b[l][j]) % 5
        b[pivot], b[-1] = b[-1], b[pivot]
        for row in b:
            row[pivot], row[-1] = row[-1], row[pivot]
        z = b.pop()
        sign *= 1 if z[-1] in (1, 4) else -1
        inv = pow(z[-1], -1, 5)
        for row in b:
            w = row.pop() * inv % 5
            if w:
                for j in range(h-1):
                    row[j] = (row[j] - w*z[j]) % 5
        r += 1
    a = sign * 5**(n - (r+1)//2)
    return (a, 0) if r % 2 == 0 else (0, a)


def actual_moments(n, d):
    free = []
    checked = 0
    words = set(code(d)) if d in PARITY else None

    def moment(w):
        return graph_moment(w) if d == 5 else code_moment(w, words)

    for h in blocks.orbits(n):
        e = blocks.fixed_exponent(n, h)
        if e is not None:
            assert moment(next(assignments(h))) == (d**(n-e), 0)
            checked += 1
            continue
        freq = Counter(map(moment, assignments(h)))
        count = sum(freq.values())
        assert count * prod(map(factorial, h)) == factorial(n)
        assert sum(c*b for (a, b), c in freq.items()) == 0
        free.append(Fraction(sum(c*a for (a, b), c in freq.items()), count))
        print(f"  {h}: {count} assignments; (rational, sqrt(5)) histogram {dict(sorted(freq.items()))}")
    print("  state/deletion matches on one representative of each fixed orbit:", checked)
    scale = lcm(*(x.denominator for x in free))
    return " ".join(map(str, [scale] + [x*scale for x in free]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    positive_control()
    for d in (3, 4, 5):
        n = verify_cuts(d)
        blocks.check_trial(n, d, actual_moments(n, d))
    print("PASS: exact L1 certificate and all three state controls")
