"""Independent Pell/divisor re-check of C5. Run: py -X utf8 -B pell_check.py"""
from math import isqrt
from sympy import isprime
from sympy.solvers.diophantine.diophantine import diop_DN
from flint import fmpz

BOUND = 10**48


def squarefree(u):
    return all(u % (i*i) for i in range(2, isqrt(u)+1))


def lam(u):
    cands = []
    for x, y in diop_DN(u, 4):
        x, y = abs(x), abs(y)
        if y > 0:
            cands.append((x, y))
    x1, y1 = diop_DN(u, 1)[0]
    cands.append((2*abs(x1), 2*abs(y1)))
    Q, c = min(cands)
    assert Q*Q-u*c*c == 4
    # sanity: no smaller solution by brute force for small c
    for cc in range(1, min(c, 20000)):
        s = u*cc*cc+4
        assert isqrt(s)**2 != s, (u, cc)
    return Q, c


def divisors(n):
    f = [(int(p), e) for p, e in fmpz(n).factor()]
    prod = 1
    for p, e in f:
        assert isprime(p)
        prod *= p**e
    assert prod == n
    ds = [1]
    for p, e in f:
        ds = [d*p**i for d in ds for i in range(e+1)]
    return ds


def main():
    nfields = npairs = nbig = weak = strong = 0
    for u in range(2, 184):
        if not squarefree(u):
            continue
        nfields += 1
        Q1, c1 = lam(u)
        Qp, Qc, cp, cc = 2, Q1, 0, c1
        while Qc <= BOUND+2:
            q = Qc-2
            npairs += 1
            assert q*(q+4) == u*cc*cc
            if q > 10**12:
                nbig += 1
                for w in divisors(q):
                    z = w+1
                    if z <= 1000 or not (z**4 < q < 2*z**4):
                        continue
                    H = z*z+2*z-1
                    t, rem = divmod(q//w-1, H)
                    if rem:
                        continue
                    h = t
                    D = z*z+z-3
                    if h < z or h*h*z >= 2*D*z+5:
                        continue
                    weak += 1
                    print("weak survivor (F=1 shape):", u, z, h, q, z % 54, h % 18)
                    T = h*h+2*h*z+2*h+z+3
                    R = h*(5*z-4)-z*z+10
                    X = h*z*w+1
                    J = h*H+z+3
                    if (X*T) % R == 0 and (J*R) % (2*T) == 0:
                        strong += 1
                        print("  passes R/T tests")
            # next power: (Q,c) -> lambda * (Q,c)
            Qn = (Q1*Qc+u*c1*cc)//2
            cn = (Q1*cc+c1*Qc)//2
            Qp, Qc, cc = Qc, Qn, cn
    print("fields", nfields, "pairs", npairs, "q>1e12", nbig, "weak", weak, "strong", strong)


if __name__ == "__main__":
    main()
