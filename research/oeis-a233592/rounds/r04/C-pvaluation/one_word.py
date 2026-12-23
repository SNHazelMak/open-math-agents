"""Dump continuants and valuations for explicit distinguished words."""
from math import gcd
from fractions import Fraction as F
import sympy
from factor_rho import conts, distinguished_from_prefix, m0

def dump(b_inner):
    out = distinguished_from_prefix(b_inner)
    print("WORD", b_inner, "out_ok", out is not None)
    if out is None:
        # still print continuants
        al, ga = conts(b_inner)
        print(" al", al)
        print(" ga", ga)
        return
    t, q, A, g, ap, gm, p = out
    L = len(b_inner) + 1
    al, ga = conts(b_inner)
    print(f" L={L} t={t} q={q} p={p}")
    print(" al", al)
    print(" ga", ga)
    print(f" A={A} g={g} al'={ap} gam={gm}")
    if L % 2 == 0:
        Psi = ap * g + 2 * p
        num, den = ap * Psi, g * gm * gm
        print(f" Psi={Psi} factor {sympy.factorint(Psi)}")
    else:
        Phi = A * gm + 2 * p
        num, den = A * ap * ap, gm * Phi
        print(f" Phi={Phi} factor {sympy.factorint(Phi)}")
        print(f" al'*g+p={ap*g+p}")
    rho = F(num, den)
    print(" rho", rho, "den", sympy.factorint(rho.denominator), "m0", m0(rho.denominator), "num", sympy.factorint(rho.numerator))
    primes = set(sympy.primefactors(2 * p)) | set(sympy.primefactors(rho.denominator))
    for ell in sorted(primes):
        def v(x):
            return sympy.multiplicity(ell, x) if x else 10**9
        print(
            f"  ell={ell}: v(p)={v(p)} v(A)={v(A)} v(g)={v(g)} v(al')={v(ap)} v(gam)={v(gm)} "
            f"v(num_u)={v(num)} v(den_u)={v(den)} v(den_r)={v(rho.denominator)} v(num_r)={v(rho.numerator)}"
        )
        # digit valuations
        print("   digit vals", [v(b) for b in b_inner])

if __name__ == "__main__":
    words = [
        [2, 2, 3, 8],
        [3, 4, 4, 14],
        [1, 1, 1, 12],
        [1, 1, 1],
        [2, 2, 2, 2, 4],
        [1, 1, 1, 1, 1],
        [2, 2, 2, 6],
        [4, 4, 4, 4],
        [1, 1, 2, 2, 6],
        [2, 3, 3, 6],
        [1, 2, 2, 4, 8],
        [3, 3, 3, 6],
        [2, 2, 4, 8],
        [1, 1, 1, 1, 2, 4],
    ]
    for w in words:
        dump(w)
        print("---")
