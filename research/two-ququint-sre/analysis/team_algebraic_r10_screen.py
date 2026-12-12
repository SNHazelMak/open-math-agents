"""Coefficient slices of the unrestricted (7,7) Macaulay system."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, gcd, isqrt, prod
import argparse

from .team_algebraic_r9_orbits import REL, transform, act
from .team_algebraic_r8_exact import PTS

SIZE = 25
PERMS = list(product(range(5), repeat=4))
GL = [t for t in PERMS if (t[0] * t[3] - t[1] * t[2]) % 5]


def encode(point):
    a, b = point
    return 5 * a + b


LIN = {t: tuple(encode(transform(x, t)) for x in PTS) for t in GL}
TRANS = tuple(tuple(encode(((a + c) % 5, (b + d) % 5)) for a, b in PTS)
              for c, d in PTS)
NEG = tuple(encode((-a % 5, -b % 5)) for a, b in PTS)


def permute(xs, p):
    return tuple(sorted(p[x] for x in xs))


LABELS = list(product(REL, repeat=2))
REPS = sorted({min((act(d, t), act(e, t)) for t in GL) for d, e in LABELS})
STAB = {rep: [LIN[t] for t in GL if (act(rep[0], t), act(rep[1], t)) == rep]
        for rep in REPS}
MOVES = {}
for d, e in LABELS:
    rep, t = min(((act(d, t), act(e, t)), t) for t in GL)
    MOVES[(d, e)] = (rep, LIN[t])


@lru_cache(maxsize=100_000)
def first_orbit(xs, rep):
    best = None
    ties = set()
    mult = Counter(xs)
    maximum = max(mult.values())
    anchors = [x for x, m in mult.items() if m == maximum]
    for p in STAB[rep]:
        ys = permute(xs, p)
        for x in anchors:
            delta = NEG[p[x]]
            out = permute(ys, TRANS[delta])
            if best is None or out < best:
                best, ties = out, {(p, delta)}
            elif out == best:
                ties.add((p, delta))
    return best, ties


@lru_cache(maxsize=100_000)
def normalize_translation(xs, ys):
    return min((permute(xs, TRANS[NEG[x]]), permute(ys, TRANS[NEG[x]]))
               for x in set(xs))


@lru_cache(maxsize=150_000)
def orbit_label(rep, xs, ys):
    best, ties = first_orbit(xs, rep)
    return rep, best, min(permute(permute(ys, p), TRANS[delta]) for p, delta in ties)


def col(d, e, xs, ys):
    rep, p = MOVES[d, e]
    xs, ys = normalize_translation(permute(xs, p), permute(ys, p))
    return orbit_label(rep, xs, ys)


def moments(xs):
    xy = [PTS[x] for x in xs]
    return tuple(v % 5 for v in (sum(x for x, y in xy), sum(y for x, y in xy),
                                  sum(x*x for x, y in xy), sum(x*y for x, y in xy),
                                  sum(y*y for x, y in xy)))


def pair_info(a, b):
    a0, a1 = PTS[a]
    b0, b1 = PTS[b]
    s = ((a0 + b0) * 3 % 5, (a1 + b1) * 3 % 5)
    d = ((a0 - b0) * 3 % 5, (a1 - b1) * 3 % 5)
    return s, min(d, PTS[NEG[encode(d)]])


@lru_cache(maxsize=10_000)
def splits(xs):
    return [(a, pair_info(*a), rest) for a, rest in sorted({
        ((xs[i], xs[j]), xs[:i] + xs[i+1:j] + xs[j+1:])
        for i, j in combinations(range(len(xs)), 2)})]


def coefficient_row(xs, ys):
    assert moments(xs) == moments(ys)
    row = Counter()
    for a, (s, d), u in splits(xs):
        for b, (t, e), v in splits(ys):
            if s == t:
                row[col(d, e, u, v)] += 26
            if a == b:
                factor = 2 if a[0] != a[1] else 1
                for f in REL:
                    row[col(f, f, u, v)] -= factor * (1 + (f == (0, 0)))
    return {k: v for k, v in row.items() if v}


def norm_coeff(xs, ys):
    return factorial(7) // prod(map(factorial, Counter(xs).values())) if xs == ys else 0


def affine_reps(k):
    """An affine orbit representative of each multiset."""
    fixed_frames = [((0,), [0]), ((0, 1), list(range(5))), ((0, 1, 5), range(25))]
    for frame, allowed in fixed_frames:
        if len(frame) > k:
            continue
        pending = {tuple(sorted(frame + tail))
                   for tail in combinations_with_replacement(allowed, k - len(frame))}
        while pending:
            m = pending.pop()
            hit = set()
            for p in LIN.values():
                transformed = permute(m, p)
                for x in set(transformed):
                    image = permute(transformed, TRANS[NEG[x]])
                    if set(frame) <= set(image):
                        hit.add(image)
            pending.difference_update(hit)
            yield min(hit)


def matched_rows():
    return ((a, a) for a in affine_reps(7))


def apply(xs, p, shift):
    return permute(xs, tuple(TRANS[shift][x] for x in p))


def offdiagonal_rows(k):
    groups = defaultdict(list)
    for ys in combinations_with_replacement(range(25), k):
        groups[moments(ys)].append(ys)
    for xs in sorted(affine_reps(k)):
        xs_set = set(xs)
        stab = [(p, shift) for p in LIN.values() for shift in
                {TRANS[xs[0]][NEG[p[z]]] for z in xs}
                if apply(xs, p, shift) == xs]
        pending = {ys for ys in groups[moments(xs)] if xs_set.isdisjoint(ys)}
        while pending:
            ys = min(pending)
            images = {(p, t): apply(ys, p, t) for p, t in stab}
            pending.difference_update(images.values())
            pair_stab = [(p, t) for (p, t), y in images.items() if y == ys]
            for shared in combinations_with_replacement(range(25), 7-k):
                if any(apply(shared, p, t) < shared for p, t in pair_stab):
                    continue
                yield tuple(sorted(xs + shared)), tuple(sorted(ys + shared))


def peel(rows):
    by_column = defaultdict(set)
    for i, row in enumerate(rows):
        for k in row:
            by_column[k].add(i)
    queue = deque(k for k, v in by_column.items() if len(v) == 1)
    gone = set()
    while queue:
        k = queue.popleft()
        if len(by_column[k]) != 1:
            continue
        i = next(iter(by_column[k]))
        gone.add(i)
        for j in rows[i]:
            by_column[j].remove(i)
            if len(by_column[j]) == 1:
                queue.append(j)
    return [i for i in range(len(rows)) if i not in gone]


def modular_dependencies(rows, p, target):
    """Row elimination, with a row dependency lifted to selected coordinates."""
    incidence = Counter(k for row in rows for k, v in row.items() if v % p)
    ids = {k: i for i, k in enumerate(sorted(incidence, key=incidence.get))}
    pivot = {}
    deps = []
    for i, raw in enumerate(rows):
        row = {ids[k]: v % p for k, v in raw.items() if v % p}
        combination = {i: 1}
        while row:
            j = min(row)
            if j not in pivot:
                inv = pow(row[j], -1, p)
                pivot[j] = ({k: v * inv % p for k, v in row.items()},
                            {k: v * inv % p for k, v in combination.items()})
                break
            r, c = pivot[j]
            factor = row[j]
            for dest, source in ((row, r), (combination, c)):
                for k, v in source.items():
                    new = (dest.get(k, 0) - factor*v) % p
                    if new:
                        dest[k] = new
                    else:
                        dest.pop(k, None)
        if not row and sum(target[k] * v for k, v in combination.items()) % p:
            return len(pivot), len(ids), combination, deps
        if not row:
            deps.append(combination)
    return len(pivot), len(ids), None, deps


def small_rational(x, modulus):
    bound = isqrt(modulus//2)
    a, b = modulus, x
    u, v = 0, 1
    while abs(b) > bound:
        q, r = divmod(a, b)
        a, b = b, r
        u, v = v, u-q*v
    if 0 < abs(v) <= bound and gcd(v, modulus) == 1:
        return Fraction(b, v)
    return None


def check_reconstructed(rows, target, weights, modulus):
    relation = {i: small_rational(v, modulus) for i, v in weights.items()}
    if None in relation.values():
        return False
    check = Counter()
    for i, w in relation.items():
        for k, v in rows[i].items():
            check[k] += w*v
    return not any(check.values()) and not sum(target[i]*w for i, w in relation.items())


def exact_slice_rank(rows, target, runs):
    """Check exact dependencies by small rational reconstruction, with optional CRT."""
    verified = set()
    previous = None
    for p, rank, deps in runs:
        if len(deps) + rank != len(rows):
            continue
        by_last = {max(w): w for w in deps}
        for last, w in by_last.items():
            if last in verified:
                continue
            if check_reconstructed(rows, target, w, p):
                verified.add(last)
                continue
            if previous is None or last not in previous[1]:
                continue
            q, old = previous
            inv = pow(q, -1, p)
            v = old[last]
            joined = {i: v.get(i, 0) + q*((w.get(i, 0)-v.get(i, 0))*inv % p)
                      for i in (w.keys() | v.keys())}
            if check_reconstructed(rows, target, joined, p*q):
                verified.add(last)
        previous = p, by_last
    lower = max((rank for _, rank, _ in runs), default=0)
    upper = len(rows)-len(verified)
    assert lower <= upper
    print(f"rational peeled slice: {len(verified)} verified independent "
          f"augmented row dependencies; rank(A) >= {lower}, rank([A|target]) <= {upper}",
          flush=True)


def exact_dual(rows, target, support):
    from sympy import ZZ
    from sympy.polys.matrices import DomainMatrix

    ids = {}
    eqs = {}
    for j, i in enumerate(support):
        for col, v in rows[i].items():
            eqs.setdefault(ids.setdefault(col, len(ids)), {})[j] = v
    width = len(support)
    eqs[len(ids)] = {j: target[i] for j, i in enumerate(support) if target[i]}
    eqs[len(ids)][width] = 1
    m = DomainMatrix(eqs, (len(ids)+1, width+1), ZZ)
    rref, den, pivots = m.rref_den()
    if width in pivots:
        return None
    entries = rref.to_dok()
    dual = {support[j]: int(entries[i, width]) for i, j in enumerate(pivots)
            if (i, width) in entries}
    check = Counter()
    for i, v in dual.items():
        for k, c in rows[i].items():
            check[k] += v*c
    assert not any(check.values())
    assert sum(target[i]*v for i, v in dual.items()) == den != 0
    return dual, den


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--prime", type=int, action="append")
    parser.add_argument("--offdiag", type=int, action="append", default=[])
    parser.add_argument("--cap", type=int, default=3000)
    args = parser.parse_args()
    print("GL residual reps and stabilizer sizes:", [(rep, len(STAB[rep])) for rep in REPS], flush=True)
    monomials = sorted(set(matched_rows()))
    print("matched coefficient representatives:", len(monomials), flush=True)
    for k in args.offdiag:
        from random import Random

        additional = list(offdiagonal_rows(k))
        print(f"degree-{k} unmatched support: {len(additional)} affine orbits", flush=True)
        if len(additional) > args.cap:
            additional = Random(10).sample(sorted(additional), args.cap)
        monomials.extend(additional)
    rows = [coefficient_row(xs, ys) for xs, ys in monomials]
    target = [norm_coeff(xs, ys) for xs, ys in monomials]
    print("selected slice:", len(rows), "rows,", len(set().union(*rows)),
          "columns,", sum(map(len, rows)), "nonzero entries", flush=True)
    active = peel(rows)
    print("rows after exact singleton peeling:", len(active), flush=True)
    reduced_rows, reduced_target = [rows[i] for i in active], [target[i] for i in active]
    runs = []
    for p in args.prime or [1009, 1013]:
        rank, ncols, dep, deps = modular_dependencies(reduced_rows, p, reduced_target)
        print(f"mod {p} peeled slice: {len(active)} x {ncols}; "
              f"pivot count {rank}; separating row dependency {None if dep is None else len(dep)}",
              flush=True)
        if dep:
            exact = exact_dual(rows, target, sorted(active[i] for i in dep))
            print(f"exact verification: {None if exact is None else (len(exact[0]), exact[1])}",
                  flush=True)
            if exact:
                for i, v in exact[0].items():
                    print(monomials[i], v, flush=True)
                break
        else:
            runs.append((p, rank, deps))
    exact_slice_rank(reduced_rows, reduced_target, runs)


if __name__ == "__main__":
    main()
