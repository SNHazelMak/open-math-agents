"""Independent DIMACS reconstruction. No PySAT, NumPy, team code or filter DLL."""
from collections import Counter
from itertools import combinations as choose, permutations, product

SITES = tuple(range(8))
CUTS = list(choose(SITES, 4))
LETTERS = (1, 2, 3)


def put(i, a):
    return a << (2*i)


def get(x, i):
    return (x >> (2*i)) & 3


def mask(s):
    return sum(put(i, 3) for i in s)


def minus(s, i):
    return tuple(j for j in s if j != i)


def plus(s, i):
    return tuple(sorted(s + (i,)))


def complement(s):
    return tuple(i for i in SITES if i not in s)


def assignments(s, letters):
    words = [0]
    for i in s:
        words = [w + put(i, a) for a in letters for w in words]
    return words


class Writer:
    def __init__(self, out):
        self.out = out
        self.top = 0
        self.count = Counter()
        out.write(b' '*64 + b'\n')

    def new(self):
        self.top += 1
        return self.top

    def emit(self, family, *lits):
        self.count[family] += 1
        self.out.write((' '.join(map(str, lits)) + ' 0\n').encode('ascii'))

    def finish(self):
        n = sum(self.count.values())
        self.out.seek(0)
        self.out.write(f'p cnf {self.top} {n}'.encode('ascii'))
        return dict(variables=self.top, clauses=n, families=self.count)

    def atmost(self, family, xs, k):
        # Bit (r,j): >= j true among the first r+j literals, j starts at 1.
        n = len(xs)
        assert 0 < k < n - 1
        bits = {}

        def bit(r, j):
            if (r, j) not in bits:
                bits[r, j] = self.new()
            return bits[r, j]

        for r in range(n-k):
            self.emit(family, -xs[r], bit(r, 1))
            for j in range(1, k+1):
                if r+1 < n-k:
                    self.emit(family, -bit(r, j), bit(r+1, j))
                rhs = [bit(r, j+1)] if j < k else []
                self.emit(family, -xs[r+j], -bit(r, j), *rhs)

    def exact(self, family, xs, k):
        self.atmost(family, [-x for x in xs], len(xs)-k)
        self.atmost(family, xs, k)

    def one(self, family, xs):
        self.emit(family, *xs)
        for x, y in choose(xs, 2):
            self.emit(family, -x, -y)


def encode(out, basis, strengthened):
    w = Writer(out)
    emit = w.emit
    group = [0]
    for g in basis:
        group += [x ^ g for x in group]
    assert all(sum(bool(get(x, i)) for i in SITES) >= 7 for x in group[1:])

    def orbits(s, allocate=True):
        shifts = {g & mask(s) for g in group}
        reps = []
        var = {}
        for a in assignments(s, range(4)):
            if a in var:
                continue
            index = w.new() if allocate else len(reps)
            reps.append(a)
            for h in shifts:
                var[a ^ h] = index
        return reps, var

    reps, v = orbits(SITES)
    forbidden = {v[x] for k in (1, 2, 3) for s in choose(SITES, k)
                 for x in assignments(s, LETTERS)}
    assert len(forbidden) == 1788
    emit('root', v[0])
    for idx in sorted(forbidden):
        emit('short', -idx)
    partners = {s: [x for x in assignments(s, LETTERS) if v[x] not in forbidden]
                for s in CUTS}
    for words in partners.values():
        ids = [v[a] for a in words]
        emit('four', *ids)
        w.atmost('four', ids, 1)
    for s in CUTS[:35]:
        for a, b in product(partners[s], partners[complement(s)]):
            emit('diagonal', -v[a], -v[b], v[a+b])

    letter = {}
    for i in SITES:
        for s in CUTS:
            if i not in s:
                continue
            for a in LETTERS:
                z = letter[s, i, a] = w.new()
                uses = [v[x] for x in partners[s] if get(x, i) == a]
                emit('letter', -z, *uses)
                for x in uses:
                    emit('letter', -x, z)
        for j, k in choose(minus(SITES, i), 2):
            for a in LETTERS:
                entries = [letter[s, i, a] for s in CUTS if {i, j, k} <= set(s)]
                emit('split', *entries)
                for tri in choose(entries, 3):
                    emit('split', *[-x for x in tri])

    for s, t in choose(CUTS[:35], 2):
        diff = []
        for i in SITES:
            diff.append(w.new())
            a = s if i in s else complement(s)
            b = t if i in t else complement(t)
            for c in LETTERS:
                emit('distinct', -diff[-1], -letter[a, i, c], -letter[b, i, c])
        emit('distinct', *diff)

    special = [[] for _ in SITES]
    for s in choose(SITES, 5):
        full = assignments(s, LETTERS)
        missing = []
        for i in s:
            for a in LETTERS:
                miss = w.new()
                missing.append(miss)
                uses = [letter[minus(s, j), i, a] for j in s if j != i]
                emit('missing', miss, *uses)
                for y in uses:
                    emit('missing', -miss, -y)
                for tri in choose(uses, 3):
                    emit('cap', *[-x for x in tri])
                for x in full:
                    if get(x, i) != a:
                        emit('force', -miss, -v[x])
            flag = w.new()
            special[i].append(flag)
            emit('special', -flag, *missing[-3:])
            for y in missing[-3:]:
                emit('special', -y, flag)
        w.one('unique', missing)
        w.exact('full', [v[x] for x in full], 2)
        if strengthened:
            edge = {}
            for i, j in choose(s, 2):
                edge[i, j] = w.new()
                opts = [edge[i, j]]
                for k in s:
                    if k in (i, j):
                        continue
                    eq = w.new()
                    opts.append(eq)
                    for a in LETTERS:
                        x, y = (letter[minus(s, u), k, a] for u in (i, j))
                        emit('graph', -x, -y, eq)
                        emit('graph', -eq, -x, y)
                        emit('graph', -eq, -y, x)
                w.one('graph', opts)
            choices = []
            for edges in choose(edge, 4):
                adj = {i: {j for j in s if tuple(sorted((i, j))) in edges} for i in s}
                if any(len(a) > 2 for a in adj.values()) or any(adj[i] & adj[j] for i, j in edges):
                    continue
                choices.append(w.new())
                for e, z in edge.items():
                    emit('graph', -choices[-1], z if e in edges else -z)
            assert len(choices) == 75
            emit('graph', *choices)
    for col in special:
        w.exact('seven', col, 7)

    coords = [(s, i) for s in CUTS for i in s]
    moves = []
    for i, j in choose(SITES, 2):
        if all(get(g, i) == get(g, j) for g in group):
            swap = list(SITES)
            swap[i], swap[j] = j, i
            moves.append((swap, LETTERS))
    for perm in permutations(LETTERS):
        lut = (0,) + perm
        if perm != LETTERS and {sum(put(i, lut[get(g, i)]) for i in SITES)
                                for g in group} == set(group):
            moves.append((SITES, perm))
    for swap, perm in moves:
        prefix = v[0]
        for s, i in coords[:80]:
            t = tuple(sorted(swap[j] for j in s))
            lhs = [letter[s, i, a] for a in LETTERS]
            rhs = [letter[t, swap[i], a] for a in perm]
            if lhs == rhs:
                continue
            tied = w.new()
            for a, b in choose(range(3), 2):
                emit('lex', -prefix, -lhs[b], -rhs[a])
            for x, y in zip(lhs, rhs):
                emit('lex', -prefix, -x, -y, tied)
            prefix = tied
    for i in SITES:
        free = sorted(set(LETTERS) - {get(g, i) for g in group})
        prev = {a: [] for a in free}
        for s in CUTS:
            if i not in s:
                continue
            uses = {a: [v[x] for x in partners[s] if get(x, i) == a] for a in free}
            for a, b in zip(free, free[1:]):
                for x in uses[b]:
                    emit('first', -x, *prev[a])
            for a in free[:-1]:
                seen = w.new()
                emit('first', -seen, *prev[a], *uses[a])
                for x in prev[a]+uses[a]:
                    emit('first', -x, seen)
                prev[a] = [seen]

    layer = {SITES: v}
    bases = {}
    for size in (7, 6, 5):
        for s in choose(SITES, size):
            bases[s], z = orbits(s)
            layer[s] = z
            i = complement(s)[0]
            child = layer[plus(s, i)]
            rows = [(z[x], [child[x+put(i, a)] for a in range(4)]) for x in bases[s]]
            for p, row in rows:
                emit('projection', -p, *row)
            for j in range(4):
                for p, row in rows:
                    emit('projection', p, -row[j])
            for j, k in choose(range(4), 2):
                for p, row in rows:
                    emit('projection', -row[j], -row[k])
    for s in choose(SITES, 6):
        rows = [(layer[s][x], [layer[minus(s, i)][x & ~put(i, 3)] for i in s])
                for x in bases[s]]
        for cols in choose(range(6), 5):
            for p, row in rows:
                emit('six_lower', *(row[j] for j in cols))
        for cols in choose(range(6), 4):
            for p, row in rows:
                emit('six_upper', p, *(-row[j] for j in cols))
    for s in CUTS:
        base, _ = orbits(s, False)
        for i in complement(s):
            child = layer[plus(s, i)]
            rows = [[child[x+put(i, a)] for a in range(4)] for x in base]
            for j, k, l in choose(range(4), 3):
                for sign in (1, -1):
                    for row in rows:
                        emit('balance', sign*row[j], sign*row[k], sign*row[l])

    live = [x for x in reps if v[x] not in forbidden]
    for s in CUTS[:35]:
        base, idx = orbits(s, False)
        rows = [(v[x], idx[x & mask(s)], x) for x in live]
        for i in s:
            delta = [[w.new() for _ in LETTERS] for _ in base]
            for ds in delta:
                emit('delta', *ds)
            for j, k in choose(range(3), 2):
                for ds in delta:
                    emit('delta', -ds[j], -ds[k])
            face = plus(complement(s), i)
            fmask, z = mask(face), layer[face]
            for a in LETTERS:
                shift = put(i, a)
                for literal, j, x in rows:
                    out.write(b'-%d -%d %d 0\n' % (literal, delta[j][a-1], z[(x & fmask) ^ shift]))
                w.count['square'] += len(rows)
    return w.finish()
