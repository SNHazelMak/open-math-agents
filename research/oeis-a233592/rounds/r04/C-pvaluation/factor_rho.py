"""Structural factorization of den(rho) on distinguished words.

Even L: gam = b1 * f, where f is the al-continuant of (1,b2,b3,...,b_{L-2}).
Odd L: probe several natural factors.
"""
import sys
from math import gcd
from fractions import Fraction as F
import sympy

def conts(word):
    al = [1, 1]
    ga = [0, 1]
    bs = [1] + list(word)
    for j in range(1, len(word) + 1):
        al.append(bs[j] * al[j] + bs[j - 1] * al[j - 1])
        ga.append(bs[j] * ga[j] + bs[j - 1] * ga[j - 1])
    return al, ga

def f_continuant(bs):
    """al-continuant of a word, with leading b0=1 already not included.
    f_0=1, f_1=1, f_{k+1} = c_k f_k + c_{k-1} f_{k-1}, c_0=1, c=(b2,b3,...).
    Returns f_len.
    """
    # bs here is (b2, b3, ..., b_{L-2})
    f0, f1 = 1, 1
    c_prev = 1
    for c in bs:
        f0, f1 = f1, c * f1 + c_prev * f0
        c_prev = c
    return f1

def m0(n):
    n = abs(n)
    if n <= 1:
        return 1
    a = 1
    for pr, e in sympy.factorint(n).items():
        a *= pr ** ((e + 1) // 2)
    return a

def distinguished_from_prefix(b_inner):
    """b_inner = (b1,...,b_{L-1}). Return (t,q) if distinguished integral and ordered, else None."""
    L = len(b_inner) + 1  # includes t
    al, ga = conts(b_inner)
    A, g = al[L], ga[L]
    ap, gm = al[L - 1], ga[L - 1]
    p = 1
    for x in b_inner[:-1]:
        p *= x
    if (2 * b_inner[-1] * ap * gm) % p:
        return None
    t = 2 * b_inner[-1] * ap * gm // p
    if t < b_inner[-1]:
        return None
    num = 2 * ap * g if L % 2 == 0 else 2 * A * gm
    if num % p:
        return None
    q = num // p
    if not (b_inner[-1] <= t < q):
        return None
    return t, q, A, g, ap, gm, p

def analyze_word(b_inner):
    out = distinguished_from_prefix(b_inner)
    if out is None:
        return None
    t, q, A, g, ap, gm, p = out
    L = len(b_inner) + 1
    b1 = b_inner[0]
    if L % 2 == 0:
        Psi = ap * g + 2 * p
        num, den = ap * Psi, g * gm * gm
        # f = gam / b1 ?
        f = f_continuant(b_inner[1:-1])  # b2..b_{L-2}; for L=4 this is b2..b2 empty? 
        # L-2 index: b_inner[1:-1] = b2..b_{L-2}
        # f_continuant of (b2..b_{L-2}) should be f_{L-2} = e_{L-1} = gam/b1
    else:
        Phi = A * gm + 2 * p
        num, den = A * ap * ap, gm * Phi
        f = f_continuant(b_inner[1:-1])
    rho = F(num, den)
    den_r = rho.denominator
    # surviving part of f
    gcdf = gcd(f, num)
    f_surv = f // gcdf
    # also surviving part of gam
    gsurv = gm // gcd(gm, num)
    # Phi or Psi surviving
    tail = (ap * g + 2 * p) if L % 2 == 0 else (A * gm + 2 * p)
    return {
        "L": L,
        "b": b_inner,
        "t": t,
        "q": q,
        "p": p,
        "gm": gm,
        "f": f,
        "gm_over_b1f": gm // (b1 * f) if b1 * f and gm % (b1 * f) == 0 else None,
        "f_surv": f_surv,
        "gsurv": gsurv,
        "den": den_r,
        "m0": m0(den_r),
        "b1": b1,
        "f_divides_den": den_r % (f_surv * f_surv if L % 2 == 0 else f_surv) == 0,
        "num_factor": sympy.factorint(num) if num < 10**18 else "big",
        "den_factor": sympy.factorint(den_r),
        "f_factor": sympy.factorint(f) if f > 1 else {},
        "A": A,
        "g": g,
        "ap": ap,
    }

def enum_box(L, B, Blast):
    """All nondecreasing b1..b_{L-1} with b1..b_{L-2}<=B and b_{L-1}<=Blast."""
    def rec(pre):
        if len(pre) == L - 1:
            yield pre
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            yield from rec(pre + [x])
    return rec([])

if __name__ == "__main__":
    L = int(sys.argv[1])
    B = int(sys.argv[2])
    Blast = int(sys.argv[3])
    n = 0
    bad_f = 0
    min_ratio = None
    worst = None
    f_fail = 0
    for pre in enum_box(L, B, Blast):
        info = analyze_word(pre)
        if info is None:
            continue
        n += 1
        # check gam = b1 * f
        if info["gm_over_b1f"] != 1:
            f_fail += 1
        ratio = F(info["m0"], info["b1"])
        if min_ratio is None or ratio < min_ratio:
            min_ratio = ratio
            worst = info
        if info["m0"] <= info["b1"]:
            bad_f += 1
            print("HIT", info["b"], info["q"], info["m0"])
    print(f"L={L} B={B} Blast={Blast} words={n} hits={bad_f} f-identity-fails={f_fail} min m0/b1={min_ratio}")
    if worst:
        w = worst
        print("worst", w["b"], "q", w["q"], "m0", w["m0"], "den", w["den_factor"])
        print("  f", w["f"], w["f_factor"], "f_surv", w["f_surv"], "gsurv", w["gsurv"], "gm", w["gm"])
        print("  f_divides_den", w["f_divides_den"], "p", w["p"])
