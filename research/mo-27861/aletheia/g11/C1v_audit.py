"""Read-only verification of the g10 C1 census and graph; run with py -B."""
from ast import literal_eval
from collections import Counter, defaultdict
from graphlib import TopologicalSorter
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
GEN = HERE.parent / "g10"
DB = HERE.parents[1] / "search" / "out"
rows = {}
for file in DB.glob("ag_*_*.txt"):
    if int(file.stem.split("_")[1]) > 511:
        continue
    for line in file.read_text().splitlines():
        n, i, flag, a, m, j, z = line.split()
        key = int(n), int(i)
        assert key not in rows
        rows[key] = flag, int(a), (int(m), int(j))
ids = {(n, i) for n in range(1, 512)
       for i in range(1, 1 + int((DB / f"nr_{n}.txt").read_text().strip()))}
assert ids == rows.keys()
cyc = {n: i for (n, i), (flag, a, _) in rows.items() if flag == "cyc"}
assert cyc.keys() == set(range(1, 512))
assert sum(flag == "cyc" for flag, a, _ in rows.values()) == 511
print("Census:", len(rows), Counter(flag for flag, a, _ in rows.values()))


def source(n, i):
    return (n, i or cyc[n])


def phi(n):
    return sum(gcd(k, n) == 1 for k in range(1, n + 1))


def largest_prime(n):
    last = 1
    for p in range(2, n + 1):
        while n % p == 0:
            n //= p
            last = p
    return last


def classes(z, bound):
    """Enumerate primary elementary divisors by adjoining one at a time."""
    candidates = sorted({d for m in z for d in range(2, m + 1) if m % d == 0})
    costs = {d: prod(gcd(d, m) for m in z) for d in candidates}
    stack = [((), 1)]
    while stack:
        inv, size = stack.pop()
        yield inv, size
        for d in candidates:
            if (not inv or d >= inv[-1]) and size * costs[d] <= bound:
                stack.append((inv + (d,), size * costs[d]))


zdata = {}
zout = HERE / "C1v_centres.out"
if zout.exists():
    for line in zout.read_text().splitlines():
        if line.startswith("Z "):
            _, n, i, z = line.split()
            zdata[int(n), int(i)] = literal_eval(z)
edges = defaultdict(dict)
parents = defaultdict(set)
passed = defaultdict(dict)
for tag, capk, capf in (("A", 511, 511), ("B", 200, 2000)):
    required = {(n, i): a for (n, i), (flag, a, _) in rows.items()
                if n <= capk and flag in ("ok", "big") and 0 < a <= capf}
    nodes = literal_eval((GEN / f"C1_list{tag.lower()}.g").read_text().split(":=")[1].strip(" ;\n"))
    assert len(nodes) == len(required) and {(n, i): a for n, i, a in nodes} == required
    required.update({(n, cyc[n]): phi(n) for n in range(2, capk + 1)})
    done, hits, output = {}, [], Counter()
    drops = 0
    for file in sorted(GEN.glob(f"C1_check2_out_{tag}_*.txt")):
        lines = file.read_text().splitlines()
        assert lines[-1] == "FINISHED"
        for line in lines[:-1]:
            op, n, i, *fields = line.split()
            key = source(int(n), int(i))
            assert key in required
            output[op] += 1
            if op == "D":
                assert key not in done
                done[key] = tuple(map(int, fields))
            elif op == "E":
                inv, w, m, j, z, e = fields
                t = tuple(sorted(literal_eval(inv)))
                dst = int(m), int(j)
                assert t not in edges[key] and dst in ids
                assert int(w) * required[key] == int(m) <= capf
                assert int(m) % int(z) == 0 and int(n) % int(e) == 0
                assert largest_prime(int(z)) <= largest_prime(int(e))
                drops += largest_prime(int(z)) < largest_prime(int(e))
                assert all(int(e) % d == 0 for d in t)
                if not t and rows[key][0] != "cyc":
                    assert rows[key][2] == dst
                edges[key][t] = int(w), dst, int(e)
                if key != dst:
                    parents[dst].add(key)
            elif op == "P":
                inv, m, z, a, *lb = fields
                t = tuple(sorted(literal_eval(inv)))
                assert t not in passed[key]
                assert int(m) <= capf and int(m) % int(z) == 0 and int(z) > 1
                assert int(n) % (int(m) // int(z)) == 0
                if lb:
                    assert int(lb[0]) <= min(int(a), int(n))
                passed[key][t] = int(m), int(a)
            elif op == "HIT":
                b, a, m, j, ek, el = fields
                assert key == (int(m), int(j))
                hits.append((key, b, a))
            else:
                raise ValueError(line)
    assert done.keys() == required.keys()
    print(tag, "verified sources", len(done), "rows", output)
    if zdata:
        for key, a in required.items():
            expected = dict(classes(zdata[key], capf // a))
            if tag == "A":
                assert {t: v[0] for t, v in edges[key].items()} == expected
            else:
                assert done[key][0] == len(expected)
                assert all(expected[t] * a == m for t, (m, _) in passed[key].items())
        print(tag, "checked all twist counts from independent centres")
    if tag == "A":
        assert edges.keys() == required.keys() and all(() in d for d in edges.values())
        topo = list(TopologicalSorter(parents).static_order())
        loops = sorted((k, t) for k, d in edges.items() for t, (_, dst, _) in d.items() if k == dst)
        print("Topological sort after deleting loops:", len(topo), "nonisolated vertices; loops", loops)
        print("Largest centre prime strictly decreased on", drops, "edges")
    else:
        discrepancy = {k: (len(passed[k]), count) for k, (_, count) in done.items()
                       if len(passed[k]) != count}
        print("P rows vs D counts:", discrepancy)
        assert all(actual > claimed == 0 for actual, claimed in discrepancy.values())
        assert all(a > k[0] for k in discrepancy for m, a in passed[k].values())
        checks = [(k, m, a) for k, d in passed.items() for m, a in d.values()]
        print("pairs", sum(v[0] for v in done.values()), "actual returns", sorted(hits))
        for low, high in ((1, 511), (512, 2000)):
            subset = [(k, m, a) for k, m, a in checks if low <= m <= high]
            print(f"{low}..{high} tested", len(subset), "divisibility passes",
                  sum(k[0] % a == 0 for k, m, a in subset))

covered = set()
for file in DB.glob("fm_*_*.txt"):
    if int(file.stem.split("_")[1]) > 511 or not Path(str(file) + ".done").exists():
        continue
    for line in file.read_text().splitlines():
        m, n, i, flag, _, q, j, _ = line.split()
        key = int(n), int(i)
        if flag != "ok" or int(q) > 511:
            continue
        e = edges[key][()][2]
        d = gcd(int(m), e)
        found = [(t, dst) for t, (w, dst, _) in edges[key].items()
                 if prod(t) == d and all(gcd(x, y) == 1 for a, x in enumerate(t) for y in t[:a])]
        assert len(found) == 1 and found[0][1] == (int(q), int(j))
        covered.add((key, found[0][0]))
print("Distinct nonempty twist edges crosschecked against independent F_m data:", len(covered))


def truncate(t, e):
    return tuple(sorted(gcd(x, e) for x in t if gcd(x, e) > 1))


def primary_types(e):
    powers = tuple(d for d in range(2, e + 1) if e % d == 0 and d in (2, 3, 4, 5, 8, 9))
    return {tuple(sorted(word)) for n in range(4) for word in product(powers, repeat=n)}


for exps in [(1, 1), (2, 3), (4, 6, 12), (8, 9, 6), (4, 9, 12, 18)]:
    compatible = total = 0
    for data in product(*(primary_types(e) for e in exps)):
        total += 1
        if not all(truncate(x, gcd(e, f)) == truncate(y, gcd(e, f))
                   for e, x in zip(exps, data) for f, y in zip(exps, data)):
            continue
        glued = []
        for p in (2, 3, 5):
            powers = [max(d for d in (1, p, p**2, p**3) if e % d == 0) for e in exps]
            top = max(powers)
            glued.extend(truncate(data[powers.index(top)], top))
        assert all(truncate(glued, e) == t for t, e in zip(data, exps))
        compatible += 1
    print("Gluing", exps, "compatible", compatible, "/", total)

for e, factors in [(1, ()), (3, (1, 3)), (8, (2, 4, 8)), (12, (2, 12)), (12, (6, 6, 2)),
                   (20, (10, 4)), (45, (3, 5, 15)), (72, (2, 6, 72))]:
    primes = []
    for t in factors:
        p = max([20, e, *primes]) + 1
        while (gcd(p - 1, e) != t or any((p - 1) % q == 0 for q in primes)
               or any(p % d == 0 for d in range(2, isqrt(p) + 1))):
            p += 1
        primes.append(p)
    assert all((p-1) % q != 0 for p in primes for q in primes if p != q)
    assert [gcd(p - 1, e) for p in primes] == list(factors)
    print("Prime check", e, factors, primes)
