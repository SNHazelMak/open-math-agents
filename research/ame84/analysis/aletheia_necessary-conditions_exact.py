"""Aletheia necessary-conditions (draft_2), part 4: exact replacements requested by review_1.

  (1) AME(6,2): exact pure-state attainment of the product-overlap bound 1/12 (review_1 issue 4), sympy exact.
  (2) AME(6,2): exact support-16 witness (integer Hadamards on two nonadjacent outer vertices).
  (3) ((7,4,4))_4 projector: degree-3 certificate g(k) = k(k-2)(k-3)/140 and value 7/640 (issue 6).
  (4) (4,d), d >= 3: exact LP witnesses showing L * d^2 = 1 (issue 9), and (4,2) = 2/3.
  (5) (8,3): exact normalised value 19/35 (issue 8).
  (6) Lemma 3.1 (cut-swapping symmetry): exact +-1 eigenvalue multiplicities of P_sigma on (C^4)^{(x)4}, all
      sigma in S_4, and the d = 3 two-site swap example of review_1 issue 2.
Run: py analysis\\aletheia_necessary-conditions_exact.py  (output saved next to it as .out)
"""
from __future__ import annotations

import importlib.util
import itertools
import pathlib
from fractions import Fraction as Fr
from math import comb

import sympy as sp

HERE = pathlib.Path(__file__).resolve().parent


def load(name):
    spec = importlib.util.spec_from_file_location(name, HERE / f"aletheia_necessary-conditions_{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


PM, OV = load("perm"), load("overlap")

ADJ62 = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4)]  # wheel: centre 0


def amp62(bits):
    return (-1) ** sum(bits[a] * bits[b] for a, b in ADJ62)  # times 1/8


def part1():
    print("(1) AME(6,2) wheel graph state (centre 0, pentagon 1-4-3-2-5): exact product overlap")
    # all ten 3|3 cuts have full-rank cross-adjacency over F_2 (=> AME), checked exactly
    for S in itertools.combinations(range(6), 3):
        if 0 not in S:
            continue
        Sc = [i for i in range(6) if i not in S]
        rows = [[int((a, b) in ADJ62 or (b, a) in ADJ62) for b in Sc] for a in S]
        assert sp.Matrix(rows).det() % 2 == 1, S
    print("    cross-adjacency matrices of all 10 cuts are invertible over F_2 (graph state is AME(6,2))")
    t = sp.Symbol("t")
    A = {}
    for z in (0, 1):
        A[z] = sp.expand(sum(amp62((z,) + o) * t ** sum(o) for o in itertools.product((0, 1), repeat=5)))
    P = 1 + 5 * t - 5 * t ** 4 - t ** 5
    print(f"    centre-0 amplitude polynomial (x8): {A[0]};  centre-1: {A[1]}")
    assert sp.expand(A[0] - P) == 0 and sp.expand(A[1] - P.subs(t, -t)) == 0
    x = 2 - sp.sqrt(3)
    tv = sp.sqrt(x) * sp.exp(sp.I * sp.pi / 4)
    num = sum(sp.Abs(sp.expand(A[z].subs(t, tv))) ** 2 for z in (0, 1))
    val = sp.nsimplify(sp.simplify(num / (64 * (1 + x) ** 5)))
    # exact verification: rewrite |.|^2 as (.)(conj .)
    exact = sp.simplify(sum(sp.expand(A[z].subs(t, tv) * sp.conjugate(A[z].subs(t, tv))) for z in (0, 1))
                        / (64 * (1 + x) ** 5))
    exact = sp.radsimp(sp.simplify(exact))
    print(f"    outer bras (1,t)/sqrt(1+|t|^2), t = sqrt(2-sqrt3) e^(i pi/4); centre bra optimal by Cauchy-Schwarz;")
    print(f"    squared overlap = {exact}  (nsimplify {val})")
    assert sp.simplify(exact - sp.Rational(1, 12)) == 0
    L, *_ = OV.point_lp(6, 3, 2)
    print(f"    LP bound L(6,3,2) = {L}: attained EXACTLY by a pure AME(6,2) state")
    assert L == Fr(1, 12)


def part2():
    print("\n(2) AME(6,2): integer Hadamards on two nonadjacent outer vertices -> support size")
    pairs = [(a, b) for a, b in itertools.combinations(range(1, 6), 2) if (a, b) not in ADJ62]
    H = [[1, 1], [1, -1]]
    for a, b in pairs:
        cnt = 0
        for y in itertools.product((0, 1), repeat=6):
            s = 0
            for xa in (0, 1):
                for xb in (0, 1):
                    xx = list(y)
                    xx[a], xx[b] = xa, xb
                    s += H[y[a]][xa] * H[y[b]][xb] * amp62(tuple(xx))
            cnt += s != 0
        print(f"    Hadamard on vertices {a},{b}: |supp| = {cnt}")
        assert cnt == 16


def part3():
    print("\n(3) ((7,4,4))_4 code: degree-3 certificate g(k) = k(k-2)(k-3)/140")
    g = [Fr(k * (k - 2) * (k - 3), 140) for k in range(8)]
    print(f"    g(0..7) = {[str(v) for v in g]}")
    assert all(v >= 0 for v in g[:7]) and g[7] == 1
    mom = [Fr(comb(7, j), 4 ** j) for j in range(4)]  # E C(N,j) for a 3-uniform 7-ququart state
    # k(k-2)(k-3) = 6 C(k,3) - 4 C(k,2) + 2 C(k,1)
    assert all(k * (k - 2) * (k - 3) == 6 * comb(k, 3) - 4 * comb(k, 2) + 2 * k for k in range(20))
    Eg = (6 * mom[3] - 4 * mom[2] + 2 * mom[1]) / 140
    print(f"    E g(N) = {Eg}")
    assert Eg == Fr(7, 640)
    L, *_ = OV.point_lp(7, 3, 4)
    assert L == Fr(7, 640)
    print(f"    LP value L(7,3,4) = {L} (certificate optimal)")


def part4():
    print("\n(4) (4,d): exact witnesses")
    for d in range(3, 13):
        p = Fr(1, d)
        r = {0: (1 - p) * (1 - 3 * p), 1: 4 * p * (1 - p), 4: p * p}
        assert all(v >= 0 for v in r.values()) and sum(r.values()) == 1
        for j in range(3):
            assert sum(comb(k, j) * v for k, v in r.items()) == comb(4, j) * p ** j
        f = [Fr(comb(k, 2), 6) for k in range(5)]
        assert all(v >= 0 for v in f) and f[4] == 1 and comb(4, 2) * p ** 2 / 6 == p * p  # E f(N) = p^2
        L, *_ = OV.point_lp(4, 2, d)
        assert L == p * p
    L2, *_ = OV.point_lp(4, 2, 2)
    print(f"    d = 3..12: primal (counts 0,1,4) and dual C(k,2)/6 both give L = 1/d^2 (ratio 1); (4,2): L*4 = {L2 * 4}")
    assert L2 * 4 == Fr(2, 3)


def part5():
    L, *_ = OV.point_lp(8, 4, 3)
    print(f"\n(5) (8,3): L = {L}, L * 3^4 = {L * 81}")
    assert L * 81 == Fr(19, 35)


def part6():
    print("\n(6) Lemma 3.1: +-1 eigenvalue multiplicities of P_sigma (exact orbit count)")
    seen = set()
    for sig in itertools.permutations(range(4)):
        ty = PM.ctype(sig)
        if ty in seen:
            continue
        seen.add(ty)
        m = PM.spectrum_mult(sig, 4)
        mp, mm = m.get(Fr(0), 0), m.get(Fr(1, 2), 0)
        print(f"    d=4, sigma type {ty}: dim E_+1 = {mp}, dim E_-1 = {mm}  (both even: {mp % 2 == 0 and mm % 2 == 0})")
        assert mp % 2 == 0 and mm % 2 == 0
    m = PM.spectrum_mult((1, 0), 3)
    print(f"    d=3, two-site swap: dim E_+1 = {m.get(Fr(0), 0)}, dim E_-1 = {m.get(Fr(1, 2), 0)} "
          f"(odd E_-1 => chi = +1 impossible, review_1 example)")
    assert m.get(Fr(1, 2), 0) == 3


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    part5()
    part6()
    print("\nALL CHECKS PASSED")
