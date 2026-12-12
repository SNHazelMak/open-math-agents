"""Single-process symbolic search for the eight classes at a collision-free (8,4) root."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import json
from pathlib import Path

from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
I = tuple(range(8))
D = ((0, 1, 2), (3, 5, 7), (0, 3, 4), (1, 6, 7),
     (0, 5, 6), (2, 4, 7), (1, 4, 5), (2, 3, 6))
SIDES = tuple(combinations(I, 4))
ROT = (1, 5, 4, 2, 0, 6, 7, 3)


def comp(s):
    return tuple(i for i in I if i not in s)


def on(w, s):
    return tuple(w[i] for i in s)


class Model:
    def __init__(self, cycle=1, latin=False):
        self.n = 0
        self.clauses = []
        self.digits = {}
        self.eq_gate = {}
        self.alias_gate = {}
        self.slots = []

        def atom(s):
            w = [0] * 8
            for i in s:
                token = len(self.digits) + 1
                v = tuple(self.var() for _ in range(3))
                self.digits[token] = v
                self.clauses.append(list(v))
                self.clauses.extend([-a, -b] for a, b in combinations(v, 2))
                w[i] = token
            return tuple(w)

        # A nonzero coordinate is a token; digit 0 is constant.
        center = (0,) * 8
        twins = {s: atom(s) for s in D}
        longs = {s: atom(s) for s in SIDES if not any(set(d) <= set(s) for d in D)}
        self.slots = [center, *twins.values(), *longs.values()]
        opposite = set()
        for s in SIDES:
            if 0 not in s:
                continue
            h = comp(s)
            a, = [w for k, w in (twins | longs).items() if set(k) <= set(s)]
            b, = [w for k, w in (twins | longs).items() if set(k) <= set(h)]
            w = tuple(x or y for x, y in zip(a, b))
            if w not in opposite:
                self.slots.append(w)
                opposite.add(w)
        assert len(self.slots) == 70
        extras = {d: [atom(comp(d)) for _ in range(3)] for d in D}
        for d in D:
            self.slots.extend(extras[d])
        for d in D:
            self.slots.extend(tuple(x or y for x, y in zip(twins[d], w)) for w in extras[d])
        assert len(self.slots) == 118

        # Name the first nonzero token at each site 1. No inequalities between tokens assumed.
        perm = I
        for _ in range(8 // cycle):
            perm = tuple(ROT[i] for i in perm)
        if cycle > 1:
            for family in [twins, longs, *({d: extras[d][j] for d in D} for j in range(3))]:
                for s, w in family.items():
                    images = family[tuple(sorted(perm[i] for i in s))]
                    for i in I:
                        if w[i] and w[i] != images[perm[i]]:
                            self.clauses.append([self.equal(w[i], images[perm[i]])])
        seen = set()
        for i in I:
            if i in seen:
                continue
            first = next(w[i] for w in self.slots if w[i])
            self.clauses.append([self.digits[first][0]])
            j = i
            while j not in seen:
                seen.add(j)
                j = perm[j]
        for d in D:
            u0 = [w for w in self.slots if not any(on(w, d))]
            assert len(u0) == 8
            for i in comp(d):
                active = [w[i] for w in u0 if w[i]]
                assert len(active) == len(set(active)) == 6
                for a, b, c in combinations(active, 3):
                    for j in range(3):
                        self.clauses.append([-self.digits[t][j] for t in (a, b, c)])
                if latin:
                    for a, b in combinations([w[i] for w in extras[d]], 2):
                        self.clauses.append([-self.equal(a, b)])

        # Distance constraints over physical words, and distinctness only where justified.
        for a, b in combinations(range(118), 2):
            wa, wb = self.slots[a], self.slots[b]
            flags = [self.equal(x, y) for x, y in zip(wa, wb) if x and y and x != y]
            fixed = sum(x == y for x, y in zip(wa, wb))
            if len(flags) + fixed < 6:
                continue
            guard = self.alias(a, b)
            for subset in combinations(flags, max(0, 6 - fixed)):
                self.clauses.append([-t for t in subset] + ([guard] if guard else []))

        # Eager implications for structurally filled fibres; the rest of the cap is lazy.
        for s in SIDES:
            groups = defaultdict(list)
            patterns = defaultdict(list)
            for a, w in enumerate(self.slots):
                k = on(w, s)
                groups[k].append(a)
                patterns[tuple(bool(x) for x in k)].append(a)
            for k, members in groups.items():
                for a, b in combinations(members, 2):
                    for c in patterns[tuple(bool(x) for x in k)]:
                        if c not in (a, b):
                            self.clauses.append(self.cap_clause(s, a, b, c))

    def var(self):
        self.n += 1
        return self.n

    def equal(self, a, b):
        assert a and b and a != b
        return self._equal(min(a, b), max(a, b))

    @cache
    def _equal(self, a, b):
        e = self.var()
        self.eq_gate[e] = a, b
        for x, y in zip(self.digits[a], self.digits[b]):
            self.clauses.extend(([-x, -y, e], [-e, -x, y], [-e, x, -y]))
        return e

    @cache
    def alias(self, a, b):
        if a > b:
            return self.alias(b, a)
        # Only the last 24 (q side) may coincide with a star slot or each other.
        if b < 94 or (a >= 94 and (a - 94) // 3 == (b - 94) // 3):
            return 0
        wa, wb = self.slots[a], self.slots[b]
        if any(bool(x) != bool(y) for x, y in zip(wa, wb)):
            return 0
        eq = [self.equal(x, y) for x, y in zip(wa, wb) if x != y]
        v = self.var()
        self.alias_gate[v] = a, b
        self.clauses.extend([-v, e] for e in eq)
        self.clauses.append([v, *(-e for e in eq)])
        return v

    def cap_clause(self, s, a, b, c):
        parts = set()
        for j in (b, c):
            for i in s:
                x, y = self.slots[a][i], self.slots[j][i]
                if x != y:
                    parts.add(-self.equal(x, y))
        for u, v in combinations([a, b, c], 2):
            alias = self.alias(u, v)
            if alias:
                parts.add(alias)
        return sorted(parts)

    def decode(self, m):
        yes = {p for p in m if p > 0}
        digits = {0: "0"} | {k: str(next(i for i, p in enumerate(v, 1) if p in yes))
                            for k, v in self.digits.items()}
        return ["".join(digits[x] for x in w) for w in self.slots]

    def witness(self, words):
        """A total satisfying assignment to the unrestricted base from a physical set."""
        key = lambda w: tuple(bool(c) for c in w)
        bag = defaultdict(list)
        for w in sorted(tuple(map(int, w)) for w in words):
            bag[key(w)].append(w)
        primary = [(w, bag[key(w)][0]) for w in self.slots[1:39]]
        for k in range(8):
            ws = self.slots[70 + 3*k:73 + 3*k]
            assert len(bag[key(ws[0])]) == 3
            primary.extend(zip(ws, bag[key(ws[0])]))
        digits = {0: 0}
        for i in I:
            first = next(w[i] for s, w in primary if s[i])
            for s, w in primary:
                if s[i]:
                    digits[s[i]] = {first: 1, 1: first}.get(w[i], w[i])
        truth = {v: digits[t] == k for t, nodes in self.digits.items() for k, v in enumerate(nodes, 1)}
        truth.update({e: digits[t] == digits[u] for e, (t, u) in self.eq_gate.items()})
        ws = [tuple(digits[t] for t in s) for s in self.slots]
        truth.update({v: ws[a] == ws[b] for v, (a, b) in self.alias_gate.items()})
        assert len(truth) == self.n
        assert all(any(truth[abs(k)] == (k > 0) for k in clause) for clause in self.clauses)
        return [v if truth[v] else -v for v in range(1, self.n + 1)]

    def cap_errors(self, words):
        representatives = {}
        for a, w in enumerate(words):
            representatives.setdefault(w, a)
        for s in SIDES:
            buckets = defaultdict(list)
            for w, a in representatives.items():
                buckets[on(w, s)].append(a)
            for bucket in buckets.values():
                for a, b, c in combinations(bucket, 3):
                    yield self.cap_clause(s, a, b, c)

    def full_cap(self):
        for s in SIDES:
            groups = defaultdict(list)
            for a, w in enumerate(self.slots):
                groups[tuple(bool(x) for x in on(w, s))].append(a)
            for group in groups.values():
                for a, b, c in combinations(group, 3):
                    self.clauses.append(self.cap_clause(s, a, b, c))

    @cache
    def all_equal(self, flags):
        if len(flags) == 1:
            return flags[0]
        assert flags
        v = self.var()
        self.clauses.extend([-v, e] for e in flags)
        self.clauses.append([v, *(-e for e in flags)])
        return v

    def match_terms(self, a, b, s):
        return {self.equal(a[i], b[i]) for i in s if a[i] != b[i]}

    def closed_root_errors(self, words):
        # Optional discovery target, not a condition on the star in a full support.
        index = {w: i for i, w in enumerate(words[:70])}
        assert len(index) == 70
        for s in SIDES:
            if 0 not in s:
                continue
            t = comp(s)
            rows, cols = defaultdict(list), defaultdict(list)
            for a, w in enumerate(words[:70]):
                rows[on(w, s)].append(a)
                cols[on(w, t)].append(a)
            for a, w in enumerate(words[:70]):
                row, col = rows[on(w, s)], cols[on(w, t)]
                if len(row) != 2 or len(col) != 2:
                    continue
                b, = set(row) - {a}
                c, = set(col) - {a}
                if "".join(words[c][i] if i in s else words[b][i] for i in I) in index:
                    continue
                x, y, z = (self.slots[j] for j in (a, b, c))
                cond = self.match_terms(x, y, s) | self.match_terms(x, z, t)
                mixed = tuple(z[i] if i in s else y[i] for i in I)
                options = set()
                for cand in self.slots[:70]:
                    if all(bool(v) == bool(u) for v, u in zip(cand, mixed)):
                        flags = self.match_terms(cand, mixed, I)
                        assert flags
                        options.add(self.all_equal(tuple(sorted(flags))))
                yield sorted({-e for e in cond} | options)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", default=150, type=int)
    parser.add_argument("--budget", default=20000, type=int, help="conflicts per solve")
    parser.add_argument("--eager", action="store_true", help="materialize the full physical-word cap first")
    parser.add_argument("--cycle", default=1, choices=[1, 2, 4, 8], type=int,
                        help="positive discovery only: impose a party symmetry")
    parser.add_argument("--latin", action="store_true", help="positive discovery only: Latin context halves")
    parser.add_argument("--closed-root", action="store_true", help="positive discovery only: closed bare star")
    parser.add_argument("--replay", action="store_true", help="verify all literals against the unrestricted base")
    parser.add_argument("--out", default="joint_words.json",
                        choices=["joint_words.json", "symmetric_words.json", "latin_words.json", "closed_words.json"])
    args = parser.parse_args()
    model = Model(args.cycle, args.latin)
    if args.eager:
        model.full_cap()
    print(f"before solve: tokens={len(model.digits)}, slots={len(model.slots)}, "
          f"vars={model.n}, clauses={len(model.clauses)}, literals={sum(map(len, model.clauses))}", flush=True)
    print("clause lengths:", dict(sorted(Counter(map(len, model.clauses)).items())), flush=True)
    if not args.rounds:
        return
    if args.replay:
        assert args.eager and args.cycle == 1 and not args.latin and not args.closed_root
        for name in ("symmetric", "latin", "closed"):
            literal = json.loads((HERE / (name + "_words.json")).read_text())
            hint = model.witness(literal)
            print(f"{name}: all {len(model.clauses)} unrestricted clauses true", flush=True)
            with Solver(name="m22", bootstrap_with=model.clauses) as solver:
                solver.set_phases(hint)
                assert solver.solve_limited()
                ws = model.decode(solver.get_model())
                assert not list(model.cap_errors(ws))
                print("  fresh unrestricted solver, no assumptions: SAT;", len(set(ws)), "words", flush=True)
        return
    with Solver(name="cadical195", bootstrap_with=model.clauses) as solver:
        for iteration in range(1, args.rounds + 1):
            solver.conf_budget(args.budget)
            result = solver.solve_limited()
            if result is not True:
                print("STOP:", result, "(None = unknown; no certified negative conclusion)", flush=True)
                break
            words = model.decode(solver.get_model())
            n = len(model.clauses)
            cuts = sorted(set(tuple(clause) for clause in model.cap_errors(words)))
            root = []
            if args.closed_root and not cuts:
                root = sorted(set(tuple(clause) for clause in model.closed_root_errors(words)))
            for clause in model.clauses[n:]:
                solver.add_clause(clause)
            for clause in cuts + root:
                solver.add_clause(clause)
            if iteration <= 5 or iteration % 10 == 0 or not (cuts or root):
                tail = f" new_root={len(root)}" if args.closed_root else ""
                print(f"round={iteration} physical_words={len(set(words))} new_cap={len(cuts)}{tail}", flush=True)
            if not (cuts or root):
                (HERE / args.out).write_text(json.dumps(sorted(set(words)), indent=2) + "\n", encoding="utf-8")
                return
        else:
            print("Round limit; no certified negative conclusion.")


if __name__ == "__main__":
    main()
