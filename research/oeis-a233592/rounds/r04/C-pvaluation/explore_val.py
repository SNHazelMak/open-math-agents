"""Exact valuation probe of den(rho) on the distinguished branch.

Reuses round-3 continuants. Does not modify anything outside this folder.
"""
import sys
from math import gcd
from fractions import Fraction as F
import sympy

sys.path.insert(0, r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-friendly-enigma\research\oeis-a233592\rounds\r03\B-distinguished")
from explore import dist_words, T_of, ceilsqrt_div


def conts(prefix):
    """al[j], ga[j] for j = 0..len(prefix)+1, with the r03 convention b_0 = 1."""
    al = [1, 1]
    ga = [0, 1]
    b = [1] + list(prefix)
    for j in range(1, len(prefix) + 1):
        al.append(b[j] * al[j] + b[j - 1] * al[j - 1])
        ga.append(b[j] * ga[j] + b[j - 1] * ga[j - 1])
    return al, ga


def rho_of(w):
    L = len(w)  # includes t as last digit; word length of inner+t
    # w = (b1,...,b_{L-1}, t) so prefix of continuants is w[:-1]
    pre = w[:-1]
    al, ga = conts(pre)
    A, g = al[L], ga[L]
    ap, gm = al[L - 1], ga[L - 1]
    p = 1
    for x in pre[:-1]:
        p *= x
    if L % 2 == 0:
        Psi = ap * g + 2 * p
        num, den = ap * Psi, g * gm * gm
        extra = {"Psi": Psi, "A": A, "g": g, "ap": ap, "gm": gm, "p": p}
    else:
        Phi = A * gm + 2 * p
        num, den = A * ap * ap, gm * Phi
        extra = {"Phi": Phi, "A": A, "g": g, "ap": ap, "gm": gm, "p": p}
    rho = F(num, den)
    extra["num_u"] = num
    extra["den_u"] = den
    extra["rho"] = rho
    return extra


def m0(n):
    if n == 0:
        return 0
    a = 1
    for pr, e in sympy.factorint(abs(n)).items():
        a *= pr ** ((e + 1) // 2)
    return a


def analyze(L, B, limit=30):
    rows = []
    n = 0
    bad = 0
    min_ratio = None
    for w, q in dist_words(L, B):
        n += 1
        D = rho_of(w)
        rho = D["rho"]
        den = rho.denominator
        mu = m0(den)
        b1 = w[0]
        if mu <= b1:
            bad += 1
        ratio = F(mu, b1)
        if min_ratio is None or ratio < min_ratio:
            min_ratio = ratio
        # valuations at primes dividing 2p
        p = D["p"]
        twop = 2 * p
        fden = sympy.factorint(den)
        fp = sympy.factorint(p) if p > 1 else {}
        # predicted C6 off 2p
        info = {
            "w": w,
            "q": q,
            "den": den,
            "fden": fden,
            "mu": mu,
            "b1": b1,
            "p": p,
            "gm": D["gm"],
            "g": D["g"],
            "ap": D["ap"],
            "A": D["A"],
        }
        # record v(den) at each prime dividing 2p, and how much of gam survives
        surv = []
        primes = set(fden) | set(fp) | {2}
        for ell in sorted(primes):
            vd = fden.get(ell, 0)
            vp = sympy.multiplicity(ell, p)
            vg = sympy.multiplicity(ell, D["gm"])
            va = sympy.multiplicity(ell, D["ap"])
            vA = sympy.multiplicity(ell, D["A"])
            vgg = sympy.multiplicity(ell, D["g"])
            if L % 2 == 0:
                vPsi = sympy.multiplicity(ell, D["Psi"])
                # cancellation of gam against numerator al'*Psi
                cancel_gm = min(2 * vg, sympy.multiplicity(ell, D["ap"] * D["Psi"]))
            else:
                vPhi = sympy.multiplicity(ell, D["Phi"])
                cancel_gm = min(vg, sympy.multiplicity(ell, D["A"] * D["ap"] * D["ap"]))
            if ell == 2 or vp > 0:
                surv.append((ell, vd, vp, vg, va, vA, vgg, cancel_gm))
        info["surv"] = surv
        rows.append(info)
    rows.sort(key=lambda r: (r["mu"] / r["b1"], r["b1"]))
    print(f"L={L} B={B} words={n} (ii)-hits={bad} min m0/b1={min_ratio}")
    for r in rows[:limit]:
        print(
            " ratio",
            float(r["mu"] / r["b1"]),
            "w",
            r["w"],
            "q",
            r["q"],
            "m0",
            r["mu"],
            "den",
            r["fden"],
            "p",
            r["p"],
            "gm",
            r["gm"],
            "2p-vals(ell,vden,vp,vgm,vap,vA,vg,cancel_gm)",
            r["surv"],
        )
    return rows


if __name__ == "__main__":
    L = int(sys.argv[1])
    B = int(sys.argv[2])
    lim = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    analyze(L, B, lim)
