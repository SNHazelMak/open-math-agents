"""Exact distinguished-branch lower-bound data for round 5.

Run with: py -X utf8 -B scan.py
Every mathematical decision uses Python integers or fractions.  SymPy is
used only to factor integers and never for floating-point decisions.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, isqrt
from pathlib import Path
import json
import sys

from sympy import factorint, integer_nthroot


BOXES = {
    4: (100, 300),
    5: (30, 300),
    6: (20, 200),
    7: (12, 200),
    8: (9, 150),
    9: (7, 120),
    10: (6, 100),
    11: (5, 100),
    12: (4, 100),
}


def continuants(word):
    al, ga = [1, 1], [0, 1]
    previous = 1
    for b in word:
        al.append(b * al[-1] + previous * al[-2])
        ga.append(b * ga[-1] + previous * ga[-2])
        previous = b
    return al, ga


def square_split(n):
    root = 1
    core = 1
    for p, e in factorint(n).items():
        root *= int(p) ** (int(e) // 2)
        if int(e) & 1:
            core *= int(p)
    return root, core


def square_multiple_part(n):
    ans = 1
    for p, e in factorint(n).items():
        ans *= int(p) ** ((int(e) + 1) // 2)
    return ans


def pell_standard_unit(u):
    a0 = isqrt(u)
    m, d, a = 0, 1, a0
    pm2, pm1 = 0, 1
    qm2, qm1 = 1, 0
    while True:
        p = a * pm1 + pm2
        q = a * qm1 + qm2
        if p * p - u * q * q == 1:
            return 2 * p, 2 * q
        pm2, pm1 = pm1, p
        qm2, qm1 = qm1, q
        m = d * a - m
        d = (u - m * m) // d
        a = (a0 + m) // d


def pell_mul(first, second, u):
    x1, y1 = first
    x2, y2 = second
    x = (x1 * x2 + u * y1 * y2)
    y = (x1 * y2 + y1 * x2)
    assert x % 2 == y % 2 == 0
    return x // 2, y // 2


def root_candidate(x, y, u, degree):
    if degree == 2:
        trace2 = 2 * (x // 2 + 1)
        trace, exact = integer_nthroot(trace2, 2)
        if exact:
            if (trace2 - 4) % u == 0:
                coeff, exact_y = integer_nthroot((trace2 - 4) // u, 2)
                if exact_y and trace * trace - u * coeff * coeff == 4:
                    return int(trace), int(coeff)
        return None
    target = x
    lo, hi = 1, max(2, integer_nthroot(target, 3)[0] + 3)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 3 - 3 * mid <= target:
            lo = mid
        else:
            hi = mid
    for trace in (lo, hi):
        if trace ** 3 - 3 * trace == target and (trace * trace - 4) % u == 0:
            coeff, exact_y = integer_nthroot((trace * trace - 4) // u, 2)
            if exact_y and trace * trace - u * coeff * coeff == 4:
                return int(trace), int(coeff)
    return None


def pell_generator(u):
    standard = pell_standard_unit(u)
    candidates = [standard]
    z2 = root_candidate(standard[0], standard[1], u, 2)
    if z2 is not None:
        candidates.append(z2)
    z3 = root_candidate(standard[0], standard[1], u, 3)
    if z3 is not None:
        candidates.append(z3)
    return min(candidates)


_pell_generators = {}


def pell_index(u, target_x, target_y):
    if u not in _pell_generators:
        _pell_generators[u] = pell_generator(u)
    generator = _pell_generators[u]
    assert target_x * target_x - u * target_y * target_y == 4
    if generator == (target_x, target_y):
        return 1
    power = generator
    index = 1
    while power[0] < target_x:
        index += 1
        power = pell_mul(power, generator, u)
        if power == (target_x, target_y):
            return index
    raise AssertionError(("not a power of the recovered generator", u, target_x, target_y, generator))


def B_u(H, u):
    ans = 1
    for ell, e in factorint(H).items():
        ell = int(ell)
        if ell > 2 and (u % ell == 0 or pow(-u % ell, (ell - 1) // 2, ell) != 1):
            ans *= ell ** int(e)
    return ans


def word_record(prefix, L):
    al, ga = continuants(prefix)
    A, g = al[L], ga[L]
    ap, gm = al[L - 1], ga[L - 1]
    p = 1
    for x in prefix[:-1]:
        p *= x
    b_last = prefix[-1]
    t_raw = 2 * b_last * ap * gm
    if t_raw % p:
        return None
    t = t_raw // p
    q_raw = 2 * ap * g if L % 2 == 0 else 2 * A * gm
    if q_raw % p:
        return None
    q = q_raw // p
    if not (b_last <= t < q):
        return None
    rho = (
        Fraction(ap * (ap * g + 2 * p), g * gm * gm)
        if L % 2 == 0
        else Fraction(A * ap * ap, gm * (A * gm + 2 * p))
    )
    den = rho.denominator
    a_min = square_multiple_part(den)
    b1 = prefix[0]
    if a_min <= b1:
        return None
    k = a_min * a_min * rho
    assert k.denominator == 1
    j, u = square_split(k.numerator)
    assert a_min * a_min * rho == j * j * u
    if L % 2 == 0:
        H = a_min
        z_raw = Fraction(a_min * p, gm)
    else:
        H = j
        z_raw = Fraction(j * p, ap)
    assert z_raw.denominator == 1
    z = z_raw.numerator
    f = H - z
    c2 = q * (q + 4)
    c, u_q = square_split(c2)
    assert u_q == u
    assert (q + 2) * (q + 2) - u * c * c == 4
    pi = pell_index(u, q + 2, c) if L % 2 else None
    bu = B_u(H, u)
    assert f > 0 and bu > 0 and f % bu == 0
    digits = tuple(prefix) + (t,)
    distinct = len(set(digits))
    return {
        "L": L,
        "inner": prefix,
        "t": t,
        "digits": digits,
        "q": q,
        "rho_num": rho.numerator,
        "rho_den": den,
        "a_min": a_min,
        "b1_gap": a_min - b1,
        "k": k.numerator,
        "j": j,
        "u": u,
        "c": c,
        "pell_index": pi,
        "H": H,
        "z": z,
        "f": f,
        "B_u": bu,
        "distinct_digits": distinct,
    }


def records_for_box(L, prefix_bound, last_bound):
    for prefix in combinations_with_replacement(range(1, prefix_bound + 1), L - 2):
        for last in range(prefix[-1], last_bound + 1):
            row = word_record(tuple(prefix) + (last,), L)
            if row is not None:
                yield row


def summarize(rows, L):
    count = len(rows)
    min_f = min(row["f"] for row in rows)
    witnesses = sorted(
        (row for row in rows if row["f"] == min_f),
        key=lambda row: (row["q"], row["digits"], row["a_min"]),
    )
    by_parity = Counter(row["f"] % 2 for row in rows)
    bounds = {
        "floor_L2_minus_1": sum(row["f"] >= L // 2 - 1 for row in rows),
        "distinct_digits": sum(row["f"] >= row["distinct_digits"] for row in rows),
        "distinct_inner": sum(row["f"] >= len(set(row["inner"])) for row in rows),
        "B_u": sum(row["f"] >= row["B_u"] for row in rows),
    }
    min_gap = min(row["b1_gap"] for row in rows)
    gap_rows = sorted(
        (row for row in rows if row["b1_gap"] == min_gap),
        key=lambda row: (row["q"], row["digits"], row["f"]),
    )
    counterexamples = {}
    for key in bounds:
        bad = [row for row in rows if not (
            row["f"] >= row["B_u"] if key == "B_u" else
            row["f"] >= row["distinct_digits"] if key == "distinct_digits" else
            row["f"] >= len(set(row["inner"])) if key == "distinct_inner" else
            row["f"] >= L // 2 - 1
        )]
        if bad:
            choice = min(bad, key=lambda r: (r["f"], r["q"], r["digits"]))
            counterexamples[key] = choice
    summary = {
        "L": L,
        "count": count,
        "min_f": min_f,
        "min_f_count": len(witnesses),
        "min_f_witnesses_first": witnesses[:5],
        "f_histogram": dict(sorted(Counter(row["f"] for row in rows).items())),
        "f_parity_counts": dict(sorted(by_parity.items())),
        "bound_counts": bounds,
        "bound_counterexamples": counterexamples,
        "minimum_a_minus_b1": min_gap,
        "minimum_gap_witnesses_first": gap_rows[:5],
        "minimum_f_over_upper": min(
            Fraction(row["f"], L - 3 if L % 2 == 0 else L - 2)
            for row in rows
        ),
        "NB13_bound_counts": {
            "strict_upper_violations": sum(
                not (
                    row["f"] < L - 3
                    if L % 2 == 0
                    else row["f"] * row["f"] * row["u"] < (L - 2) * (L - 2)
                )
                for row in rows
            ),
            "all": count,
        },
    }
    if L % 2:
        pair_counts = Counter((row["u"], row["pell_index"]) for row in rows)
        summary["u_pell_counts"] = [
            {"u": u, "pell_index": pi, "count": n}
            for (u, pi), n in sorted(pair_counts.items())
        ]
    return summary


def clean_records(rows):
    return [
        {
            "digits": list(row["digits"]),
            "q": row["q"],
            "u": row["u"],
            "pell_index": row["pell_index"],
            "b1": row["digits"][0],
            "a_min": row["a_min"],
            "a_minus_b1": row["b1_gap"],
            "j": row["j"],
            "H": row["H"],
            "z": row["z"],
            "f": row["f"],
            "B_u": row["B_u"],
            "distinct_digits": row["distinct_digits"],
        }
        for row in rows
    ]


def main():
    lengths = [int(arg) for arg in sys.argv[1:]] or list(BOXES)
    output = {
        "command": "py -X utf8 -B scan.py " + " ".join(map(str, lengths)),
        "boxes": {str(L): list(BOXES[L]) for L in lengths},
        "definition": (
            "The enumerated records are ordered distinguished words satisfying t/q "
            "divisibility and b_{L-1}<=t<q, with minimal a=m0(den rho); hence "
            "all have a>b1 and fail (ii)."
        ),
        "lengths": {},
    }
    total = 0
    for L in lengths:
        box = BOXES[L]
        print(f"L={L} box={box}", flush=True)
        rows = list(records_for_box(L, *box))
        if not rows:
            raise AssertionError(f"unexpected empty box for L={L}")
        summary = summarize(rows, L)
        output["lengths"][str(L)] = {
            "box": list(box),
            "summary": summary,
            "records": clean_records(rows),
        }
        total += len(rows)
        print(
            f"  records={len(rows)} min_f={summary['min_f']} "
            f"min_gap={summary['minimum_a_minus_b1']}",
            flush=True,
        )
    output["totals"] = {"records": total}
    # Fraction values in the summary are converted without decimal
    # approximation, preserving exactness in the persisted JSON.
    for item in output["lengths"].values():
        ratio = item["summary"].get("minimum_f_over_upper")
        if isinstance(ratio, Fraction):
            item["summary"]["minimum_f_over_upper"] = str(ratio)
    name = "data-" + "-".join(map(str, lengths)) + ".json"
    path = Path(__file__).with_name(name)
    path.write_text(json.dumps(output, indent=2, sort_keys=True), encoding="utf-8")
    print("wrote", path, "records", total)


if __name__ == "__main__":
    main()
