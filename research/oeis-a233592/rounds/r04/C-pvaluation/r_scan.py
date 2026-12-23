"""For every nondecreasing prefix, compute R and compare to b1.

Odd target: R = al_{n} / gcd(al_n, P_{n-1}) with n = L-1.
Even target: R = ga_{n} / gcd(ga_n, P_{n-1}).
The quantity depends only on b1..b_{n-1} = b1..b_{L-2}.
"""
import sys
from math import gcd

def scan(n, B):
    """n = L-1, prefix length n-1 = L-2 digits b1..b_{n-1}."""
    best = None  # smallest R-b1, then R/b1
    le = []
    count = 0

    def rec(pre, al_prev2, al_prev, ga_prev2, ga_prev, P):
        nonlocal best, count
        # pre has the digits chosen; continuants al_len, ga_len where len = len(pre)+1
        if len(pre) == n - 1:
            count += 1
            # al_n, ga_n need one more step with b_{n-1}=pre[-1], using al_{n-1}, al_{n-2}
            b = pre[-1]
            bprev = pre[-2] if len(pre) >= 2 else 1
            al_n = b * al_prev + bprev * al_prev2
            ga_n = b * ga_prev + bprev * ga_prev2
            # P_{n-1} = P * b ? P currently is P_{len(pre)-1} = P_{n-2}
            Pn = P * b
            b1 = pre[0]
            for parity, raw in (("odd", al_n), ("even", ga_n)):
                G = gcd(raw, Pn)
                R = raw // G
                gap = R - b1
                rec_ = (gap, R, b1, parity, pre[:], raw, Pn, G)
                if best is None or rec_ < best:
                    best = rec_
                if R <= b1 and len(le) < 15:
                    le.append(rec_)
            return
        lo = pre[-1] if pre else 1
        for x in range(lo, B + 1):
            if not pre:
                # after choosing b1=x: al2 = x+1, ga2 = x, from al1=1,al0=1,ga1=1,ga0=0
                rec([x], 1, x + 1, 0, x, 1)  # store al_{1}=1? wait
                # I want at the end to step from al_{n-1}. Let me restart with a cleaner recursion.
            else:
                pass

    # cleaner recursion: carry al_j, ga_j after j = len(pre)+1 digits? 
    # Start with j=1: no digits, al1=1, ga1=1, P0=1, previous al0=1, ga0=0, b0=1
    def rec2(pre, al_jm1, al_jm2, ga_jm1, ga_jm2, P_jm2, b_jm2):
        nonlocal best, count
        j = len(pre) + 1  # next index to fill is b_j, producing al_{j+1}
        if len(pre) == n - 1:
            count += 1
            # currently we have al_n? Let's define carefully outside.
            return
        lo = pre[-1] if pre else 1
        for x in range(lo, B + 1):
            # b_j = x, j = len(pre)+1
            al_j = x * al_jm1 + b_jm2 * al_jm2
            ga_j = x * ga_jm1 + b_jm2 * ga_jm2
            P_jm1 = P_jm2 * x if pre else x  # if no pre, P0 * b1 = b1, but P_{j-1}
            rec2(pre + [x], al_j, al_jm1, ga_j, ga_jm1, (1 if not pre else P_jm2 * (pre[-1] if False else 1)), x)

    # I'll just do it simply.
    def rec3(pre):
        nonlocal best, count
        if len(pre) == n - 1:
            count += 1
            al = [1, 1]
            ga = [0, 1]
            bs = [1] + pre
            for j in range(1, len(pre) + 1):
                al.append(bs[j] * al[j] + bs[j - 1] * al[j - 1])
                ga.append(bs[j] * ga[j] + bs[j - 1] * ga[j - 1])
            # now need al_n, ga_n with one more digit b_{n-1}=pre[-1]
            b = pre[-1]
            bprev = bs[-2] if len(bs) >= 2 else 1
            # al currently has indices 0..len(pre)+? 
            # loop j=1..len(pre) appends, start len 2 (indices 0,1), after len(pre) steps len = len(pre)+2
            # so al[len(pre)+1] = al_{len(pre)+1} = al_n since n-1=len(pre), n=len(pre)+1. YES al[-1]=al_n
            al_n = al[-1]
            ga_n = ga[-1]
            Pn = 1
            for x in pre:
                Pn *= x
            b1 = pre[0]
            for parity, raw in (("oddL", al_n), ("evenL", ga_n)):
                G = gcd(raw, Pn)
                R = raw // G
                gap = R - b1
                rec_ = (gap, Fdiv(R, b1), R, b1, parity, tuple(pre))
                if best is None or (gap, R / b1) < (best[0], best[1]):
                    best = (gap, R / b1, R, b1, parity, tuple(pre), raw, Pn)
                if R <= b1 and len(le) < 20:
                    le.append((parity, tuple(pre), R, b1, raw, Pn))
            return
        lo = pre[-1] if pre else 1
        for x in range(lo, B + 1):
            rec3(pre + [x])

    def Fdiv(a, b):
        return a / b

    rec3([])
    print(f"n={n} (L-1) B={B} prefixes={count}")
    print(" best gap R-b1", best)
    print(" R<=b1 count shown", len(le))
    for e in le:
        print("  LE", e)

if __name__ == "__main__":
    n = int(sys.argv[1])
    B = int(sys.argv[2])
    scan(n, B)
