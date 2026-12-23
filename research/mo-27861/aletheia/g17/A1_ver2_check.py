"""Recount Aut and distinguish P5 types by lifts on quotient Cayley graphs."""
import ast
import re
from collections import Counter
from itertools import product
from math import prod

import numpy as np

from A1_ver1_check import closure, pc_table, text, verify_table


def signature(t):
    x = np.arange(len(t))
    order = np.ones(len(t), dtype=int)
    for _ in range(len(t).bit_length()):
        order[x != 0] *= 2
        x = t[x, x]
    assert not x.any()
    return np.stack((order, (t == t.T).sum(1), np.bincount(t.diagonal(), minlength=len(t))), 1)


class Model:
    def __init__(self, t):
        self.t = t
        self.sig = signature(t)
        freq = Counter(map(tuple, self.sig))
        self.gens, self.steps = [], []
        seen = {0}
        phi = closure(t, np.unique(t.diagonal()))
        span = set(phi)
        for g in sorted(range(len(t)), key=lambda x: freq[tuple(self.sig[x])]):
            if g in span:
                continue
            span.update(t[g, list(span)])
            self.gens.append(g)
            queue = [0] + sorted(seen - {0})
            steps = []
            for x in queue:
                for j, y in enumerate(self.gens):
                    v = t[x, y]
                    steps.append((x, j, v, v in seen))
                    if v not in seen:
                        queue.append(v)
                        seen.add(v)
            self.steps.append(steps)
        self.tree = [(x, j, v) for stage in self.steps for x, j, v, known in stage if not known]
        assert len(self.tree) == len(t) - 1

    def isos(self, t):
        sig = signature(t)
        choices = np.all(self.sig[:, None] == sig[None, :], axis=2)
        f = np.zeros((1, len(t)), dtype=np.int16)
        for g, steps in zip(self.gens, self.steps):
            opts = np.flatnonzero(choices[g])
            f = np.repeat(f, len(opts), axis=0)
            f[:, g] = np.tile(opts, len(f) // len(opts))
            for x, j, v, known in steps:
                y = t[f[:, x], f[:, self.gens[j]]]
                if known:
                    valid = f[:, v] == y
                else:
                    f[:, v] = y
                    valid = choices[v, y]
                if not valid.all():
                    f = f[valid]
        assert len(f) and (np.sort(f, axis=1) == np.arange(len(t))).all()
        return f

    def voltages(self, t, gens):
        """For quotient edges u -> ug return s(u) x_g s(ug)^-1, using tree words."""
        s = np.zeros((len(gens), len(self.t)), dtype=np.int16)
        for x, j, v in self.tree:
            s[:, v] = t[s[:, x], gens[:, j]]
        inv = np.argmin(t, axis=1)
        return t[t[s[:, :, None], gens[:, None, :]], inv[s[:, self.t[:, self.gens]]]].reshape(len(gens), -1)


def tables(t):
    z = np.flatnonzero((t == t.T).all(1))
    loc = np.full(len(t), -1, dtype=np.int16)
    loc[z] = np.arange(len(z))
    lifts, cosets = np.unique(t[:, z].min(1), return_inverse=True)
    cosets = cosets.ravel()
    return loc[t[np.ix_(z, z)]], cosets[t[np.ix_(lifts, lifts)]], loc, lifts


def shifts(i, z):
    # Translate generator lifts independently. Each distinct relation-vector
    # translation occurs |Hom(I,Z)| times. Keep a stabilizer chain by coordinate.
    choices = np.array(list(product(range(len(z)), repeat=len(i.gens))), dtype=np.int16)
    rows, freq = np.unique(i.voltages(z, choices), axis=0, return_counts=True)
    assert np.all(freq == freq[0])
    chain = []
    while len(rows) > 1:
        j = np.flatnonzero(rows.any(0))[0]
        values, indexes = np.unique(rows[:, j], return_index=True)
        best = np.argmin(z[:, values], axis=1)
        chain.append((j, rows[indexes[best]]))
        rows = rows[rows[:, j] == 0]
    return int(freq[0]), chain


def orbit(i, z, chain, t, tz, ti, loc, lifts):
    a, b = i.isos(ti), z.isos(tz)
    rel = loc[i.voltages(t, lifts[a[:, i.gens]])]
    assert rel.min() >= 0
    # All quotient and centre markings; reduce by the possible generator shifts.
    rows = np.argsort(b, axis=1).astype(np.int16)[:, rel].reshape(len(a)*len(b), -1)
    for j, by_value in chain:
        rows = z.t[rows, by_value[rows[:, j]]]
    marked = Counter(map(bytes, rows))
    assert len(set(marked.values())) == 1
    return marked


def kernel_count(matrix, d):
    """Number of solutions modulo a power of two by unit pivots and division by 2."""
    count = 1
    a = matrix & (d - 1)
    while d > 1 and a.size:
        pos = (a & 1).argmax()
        r, c = divmod(pos, a.shape[1])
        if not a[r, c] & 1:
            count *= 2**a.shape[1]
            d //= 2
            a //= 2
            continue
        a[[0, r]] = a[[r, 0]]
        a[:, [0, c]] = a[:, [c, 0]]
        row = a[0, 1:] * pow(int(a[0, 0]), -1, d)
        a = (a[1:, 1:] - a[1:, :1]*row) & (d - 1)
    return count * d**a.shape[1]


def extension_bound(i, center):
    """Upper-bound exact-centre voltage tables without the Schur multiplier."""
    n, r = len(i.t), len(i.gens)
    assert all((0, j, g) in i.tree for j, g in enumerate(i.gens))
    # Independent variables on non-tree edges; rows of c are word displacements.
    free = np.ones((n, r), dtype=bool)
    for x, j, _ in i.tree:
        free[x, j] = False
    size = int(free.sum())
    edges = np.zeros((n, r, size), dtype=np.int32)
    edges[free] = np.eye(size, dtype=np.int32)
    c = np.zeros((n, n, size), dtype=np.int32)
    for x, j, v in i.tree:
        c[:, v] = c[:, x] + edges[i.t[:, x], j]
    # Necessary associativity for triples (generator, arbitrary, generator).
    equations = np.vstack([c[g, :, None] + edges[i.t[g]] - edges - c[g, i.t[:, i.gens]]
                           for g in i.gens]).reshape(-1, size)
    bad = [c[b, i.gens] - c[i.gens, b] for b in range(1, n)
           if i.t[b, b] == 0 and np.array_equal(i.t[b], i.t[:, b])]
    total = 0
    for mask in range(1 << len(bad)):
        mat = np.vstack([equations] + [v for j, v in enumerate(bad) if mask >> j & 1])
        total += (-1)**mask.bit_count() * prod(kernel_count(mat, d) for d in center)
    return total


def controls():
    for n, b in product([4, 8, 16], [1, 2, 4, 8]):
        x = np.arange(2*n*b)
        a, s, c = x % n, x//n % 2, x//(2*n)
        m = (a[:, None]+(1-2*s[:, None])*a) % n + n*(s[:, None]^s) + 2*n*((c[:, None]+c) % b)
        tz, ti, loc, lifts = tables(m)
        i, z = Model(ti), Model(tz)
        h, chain = shifts(i, tz)
        marks = orbit(i, z, chain, m, tz, ti, loc, lifts)
        order = h * next(iter(marks.values()))
        assert order == len(verify_table(m, [2, b], True)[0])
    print("12 dihedral x cyclic controls agree with direct automorphism enumeration")


def audit():
    controls()
    census = text("g16", "P5_check_?.out")
    raw = [ast.literal_eval(line) for line in re.findall(r"^SURVIVOR (.*)$", text("g15", "P4_check_small.out"), re.M)]
    expected = {(n, k, tuple(z)): (g, q) for n, k, z, g, q, *_ in raw}
    counts = Counter()
    totals = Counter()
    for pair, spec in re.findall(r"^BEGIN (\d+) (.*)$", census, re.M):
        n, k, center = ast.literal_eval(spec)
        good, q = expected[n, k, tuple(center)]
        seen = set()
        orders = []
        for length, code, recorded in re.findall(rf"^ROW {pair} \d+ (\d+) (\d+) (\d+) ", census, re.M):
            t = pc_table(int(code), n*prod(center))
            tz, ti, loc, lifts = tables(t)
            assert len(ti) == n
            if not orders:
                i, z = Model(ti), Model(tz)
                h, chain = shifts(i, tz)
            marks = orbit(i, z, chain, t, tz, ti, loc, lifts)
            assert sum(marks.values()) == q
            assert len(marks) == int(length) and seen.isdisjoint(marks)
            seen.update(marks)
            aut = h * next(iter(marks.values()))
            assert aut == int(recorded)
            orders.append(aut)
            counts[aut] += 1
        bound = extension_bound(i, center)
        assert len(seen) * len(tz)**len(i.gens) == h * bound
        assert len(seen) == h*good and min(orders) >= 1024
        totals["marks"] += len(seen)
        totals["types"] += len(orders)
        totals["pairs"] += 1
        print(pair, "H,q,g", h, q, good, "voltage bound", bound,
              "marks,types,min", len(seen), len(orders), min(orders), flush=True)
    assert totals == dict(marks=4248, types=469, pairs=21)
    assert counts[1024] == 6
    print("Orders:", sorted(counts.items()))
    print("CAYLEY LIFT PASS", totals)


if __name__ == "__main__":
    audit()
