#!/usr/bin/env python3
"""Exact Mapika-word probes for r09 D-rung-data.

Usage:
    py -X utf8 probe.py
    py -X utf8 probe.py 14 12 12

The three positional caps are:
  1. maximum digit for full length-5 non-distinguished enumeration;
  2. maximum digit for length-7 distinguished enumeration;
  3. maximum digit for length-8 distinguished enumeration.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
import json
from math import gcd
from pathlib import Path
import sys

import sympy


HERE = Path(__file__).resolve().parent


def matrix(word):
    A, B, C, D = 1, 0, 0, 1
    for x in word:
        A, B, C, D = A * x + B, A * x, C * x + D, C * x
    return A, B, C, D


_FAC = {}


def factor(n):
    n = abs(n)
    if n not in _FAC:
        _FAC[n] = tuple(sympy.factorint(n).items())
    return dict(_FAC[n])


def merge_factorizations(*values):
    out = {}
    for value, power in values:
        for prime, exponent in factor(value).items():
            out[prime] = out.get(prime, 0) + power * exponent
    return out


def divisors(factors):
    out = [1]
    for prime, exponent in sorted(factors.items()):
        old = out
        out = []
        power = 1
        for _ in range(exponent + 1):
            out.extend(x * power for x in old)
            power *= prime
    return out


def from_divisor(word, W):
    A, B, C, D = matrix(word)
    E = A * D + B * C
    G = 2 * B * D
    H = 2 * A * C
    delta = abs(A * D - B * C)
    if W <= G or (W - G) % E:
        return None
    t = (W - G) // E
    if t < word[-1] or H * t * t % W:
        return None
    q = H * t * t // W
    if t >= q:
        return None
    # These are the two exact Mapika equations.
    assert q * (E * t + G) == H * t * t
    k = Fraction(A * (A * t + 2 * B), C * (C * t + 2 * D))
    return {
        "word": list(word),
        "t": t,
        "q": q,
        "A": A,
        "B": B,
        "C": C,
        "D": D,
        "E": E,
        "G": G,
        "H": H,
        "delta": delta,
        "k": k,
        "distinguished": delta * t == G,
    }


def all_divisor_nodes(word):
    A, B, C, D = matrix(word)
    factors = merge_factorizations(
        (2, 3), (A, 1), (C, 1), (B, 2), (D, 2)
    )
    for W in divisors(factors):  # W divides H G^2 = 8 A C B^2 D^2
        node = from_divisor(word, W)
        if node is not None:
            yield node


def is_squarefree_reduced(q):
    h = gcd(q, 4)
    return all(e == 1 for _, e in factor((q + 4) // h).items())


def classify_node(node):
    n = len(node["word"])
    m = node["word"][0]
    k = node["k"]
    integral = k.denominator == 1
    d = k - m * m
    integer_near_square = integral and 1 <= d <= 2 * m
    R = k
    red_num, red_den = R.numerator, R.denominator
    z = {
        "word": node["word"],
        "t": node["t"],
        "q": node["q"],
        "k": str(k),
        "k_num": red_num,
        "k_den": red_den,
        "integral_k": integral,
        "integer_near_square": integer_near_square,
        "d": str(d),
        "q_sf_reduced": is_squarefree_reduced(node["q"]),
        "distinguished": node["distinguished"],
        "t_minus_last": node["t"] - node["word"][-1],
        "q_minus_t": node["q"] - node["t"],
        "W_signature": node["delta"] * node["t"] - node["G"],
        "gcd_AC": gcd(node["A"], node["C"]),
        "gcd_BD": gcd(node["B"], node["D"]),
        "gcd_E_delta": gcd(node["E"], node["delta"]),
        "gcd_G_delta": gcd(node["G"], node["delta"]),
    }
    # Four-suffix analogue: (c,d,e,s) are the final four matrix digits.
    c0, d0, e0, s0 = node["word"][-4:]
    P0 = node["delta"] // (c0 * d0 * e0 * s0)
    if n % 2:
        signed_Z = k * node["C"] ** 2 - node["A"] ** 2
        X = node["B"] // s0
    else:
        signed_Z = node["A"] ** 2 - k * node["C"] ** 2
        X = node["D"] // s0
    z.update(
        {
            "c": c0,
            "middle_d": d0,
            "e": e0,
            "s": s0,
            "ce": c0 * e0,
            "P0": P0,
            "X": X,
            "Z": str(signed_Z),
            "Z_integer": signed_Z.denominator == 1,
            "Z_positive": signed_Z > 0,
            "d2": d0 * d0,
        }
    )
    if signed_Z.denominator == 1:
        zi = signed_Z.numerator
        z["d2_divides_Z"] = zi % (d0 * d0) == 0
        z["zero_lt_Z_lt_d2"] = 0 < zi < d0 * d0
        z["Z_mod_d2"] = zi % (d0 * d0)
        z["gcd_d_ce"] = gcd(d0, c0 * e0)
        z["gcd_d_X"] = gcd(d0, X)
    z["q_minus_t"] = node["q"] - node["t"]
    z["W_signature_sign"] = (
        (node["delta"] * node["t"] > node["G"])
        - (node["delta"] * node["t"] < node["G"])
    )
    z["norm_identity_ok"] = (
        Fraction(X, 1) ** 2 * signed_Z
        == (k if n % 2 else Fraction(1))
        * (P0 * c0 * d0 * e0) ** 2
    )
    return z


def enumerate_full(n, cap):
    records = []
    for word in combinations_with_replacement(range(1, cap + 1), n):
        for node in all_divisor_nodes(word):
            records.append(classify_node(node))
    return records


def enumerate_distinguished(n, cap):
    records = []
    for word in combinations_with_replacement(range(1, cap + 1), n):
        A, B, C, D = matrix(word)
        delta = abs(A * D - B * C)
        G = 2 * B * D
        H = 2 * A * C
        E = A * D + B * C
        if G % delta or H * (G // delta) % (E + delta):
            continue
        t = G // delta
        q = H * t // (E + delta)
        node = from_divisor(word, E * t + G)
        if node is not None:
            assert t >= word[-1] and q > t
            records.append(classify_node(node))
    return records


def minimal_examples(records, key, number=8, reverse=False):
    vals = [r for r in records if isinstance(r.get(key), (int, Fraction))]
    vals.sort(key=lambda r: r[key], reverse=reverse)
    return [project(r) for r in vals[:number]]


def project(r):
    return {
        "word": r["word"],
        "t": r["t"],
        "q": r["q"],
        "k": r["k"],
        "d": r["d"],
        "Z": r["Z"],
        "c": r["c"],
        "middle_d": r["middle_d"],
        "e": r["e"],
        "P0": r["P0"],
        "d2_divides_Z": r.get("d2_divides_Z"),
        "zero_lt_Z_lt_d2": r.get("zero_lt_Z_lt_d2"),
    }


def analyze_length5(cap):
    all_records = enumerate_full(5, cap)
    nondist = [r for r in all_records if not r["distinguished"]]
    dist = [r for r in all_records if r["distinguished"]]
    integral = [r for r in nondist if r["integral_k"]]
    near = [r for r in nondist if r["integer_near_square"]]
    nonsf = [r for r in near if not r["q_sf_reduced"]]
    denominator_counts = Counter(r["k_den"] for r in nondist)
    gcd_signature = Counter(
        (r["gcd_AC"], r["gcd_BD"], r["gcd_E_delta"], r["W_signature"])
        for r in nondist
    )
    margin = sorted(
        nondist,
        key=lambda r: abs(Fraction(r["d"]) - Fraction(2 * r["word"][0])),
    )
    small_margin = [project(r) for r in margin[:12]]
    return {
        "cap": cap,
        "all_count": len(all_records),
        "distinguished_count": len(dist),
        "nondistinguished_count": len(nondist),
        "integral_k_count": len(integral),
        "integer_near_square_count": len(near),
        "R1_H2_premise_count": len(nonsf),
        "denominator_counts": [[str(k), v] for k, v in denominator_counts.most_common(30)],
        "gcd_signature_counts": [
            [list(k), v] for k, v in gcd_signature.most_common(20)
        ],
        "integral_examples": [project(r) for r in integral[:30]],
        "near_square_examples": [project(r) for r in near[:30]],
        "nonsquarefree_examples": [project(r) for r in nonsf[:30]],
        "small_d_margin_examples": small_margin,
        "first_nondist_examples": [project(r) for r in nondist[:30]],
    }


def analyze_distinguished(n, cap):
    records = enumerate_distinguished(n, cap)
    integral = [r for r in records if r["integral_k"]]
    near = [r for r in records if r["integer_near_square"]]
    zin = [r for r in records if r["Z_integer"]]
    d2div = [r for r in zin if r["d2_divides_Z"]]
    zband = [r for r in zin if r["zero_lt_Z_lt_d2"]]
    positive = [r for r in records if r["Z_positive"]]
    pattern_counts = Counter(
        (
            r["Z_integer"],
            r["Z_positive"],
            r.get("d2_divides_Z", False),
            r.get("zero_lt_Z_lt_d2", False),
        )
        for r in records
    )
    by_ratio = sorted(
        zin,
        key=lambda r: abs(Fraction(r["Z"]) / Fraction(r["d2"], 1)),
    )
    failures = [r for r in zin if not r.get("d2_divides_Z", False)]
    negative = [r for r in records if not r["Z_positive"]]
    return {
        "length": n,
        "cap": cap,
        "count": len(records),
        "integral_k_count": len(integral),
        "integer_near_square_count": len(near),
        "Z_integer_count": len(zin),
        "Z_positive_count": len(positive),
        "d2_divides_Z_count": len(d2div),
        "zero_lt_Z_lt_d2_count": len(zband),
        "pattern_counts": [[list(k), v] for k, v in pattern_counts.items()],
        "integral_examples": [project(r) for r in integral[:30]],
        "near_square_examples": [project(r) for r in near[:30]],
        "d2_divisibility_failures": [project(r) for r in failures[:30]],
        "negative_Z_examples": [project(r) for r in negative[:30]],
        "small_abs_Z_over_d2": [project(r) for r in by_ratio[:30]],
        "band_examples": [project(r) for r in zband[:30]],
    }


def main():
    caps = tuple(map(int, sys.argv[1:4]))
    if not caps:
        caps = (14, 10, 8)
    if len(caps) != 3:
        raise SystemExit("expected zero or three caps")
    cap5, cap7, cap8 = caps
    result = {
        "length5_full": analyze_length5(cap5),
        "length7_distinguished": analyze_distinguished(7, cap7),
        "length8_distinguished": analyze_distinguished(8, cap8),
    }
    target = HERE / f"results_{cap5}_{cap7}_{cap8}.json"
    target.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(target)
    for key, value in result.items():
        print(key, {
            k: v for k, v in value.items()
            if k.endswith("_count") or k in ("cap", "length", "all_count", "count")
        })
    print("factor cache", len(_FAC))


if __name__ == "__main__":
    main()
