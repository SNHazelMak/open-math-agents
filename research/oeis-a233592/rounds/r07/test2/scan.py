"""Exact checks of the reciprocal-continuant gaps. Run from this directory."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt


def strip_witnesses():
    for k, i in ((247, 5), (7384, 7)):
        a = isqrt(k)
        A, C, B, D, P = a, 1, a, 0, a
        digits = [a]
        for j in range(1, i+1):
            F = abs(A*A - k*C*C)
            d = (isqrt(k*P*P) + abs(A*B - k*C*D)) // F
            assert d > digits[-1]
            digits.append(d)
            if j < i:
                A, C, B, D, P = d*A+B, d*C+D, d*A, d*C, P*d
        R = Fraction(A*A + k*C*C, 2*A*C)
        p, h = R.numerator, R.denominator
        digit = (B-D*R)/(C*R-A)
        assert d < digit < d+1 and h < d*C+D and (d*C+D) % h
        x, y, b = 0, 1, a
        prev, cur = (1, 0), (a, 1)
        while True:
            x = b*y-x
            y = (k-x*x)//y
            b = (a+x)//y
            nxt = b*cur[0]+prev[0], b*cur[1]+prev[1]
            if nxt[1] > h:
                break
            prev, cur = cur, nxt
        l = p*cur[1]-h*cur[0]
        norm = p*p-k*h*h
        assert 2*abs(l) < a+2 and 0 < norm < a*a
        print(k, digits, R, digit, d*C+D, norm, abs(l))


def scan(values, end):
    counts = [0] * (end + 1)
    unit = counts.copy()
    defect = counts.copy()
    mins = [(10**200, 0)] * (end + 1)
    checked = 0
    for k in values:
        a = isqrt(k)
        g = k - a * a
        if not g or not 2 * a * a % g:
            continue
        checked += 1
        A, C, B, D, P = a, 1, a, 0, a
        for i in range(1, end + 1):
            F = abs(A*A - k*C*C)
            T = abs(A*B - k*C*D)
            d = (isqrt(k*P*P) + T) // F
            if i >= 3:
                lift = C * (d*F - T)
                if (mins[i][0]*F + lift)**2 > k*(C*P)**2:
                    value = (isqrt(k*(C*P)**2) - lift) // F
                    mins[i] = min(mins[i], (value, k))
                if mins[i][0] == 0 and (F + lift)**2 > k*(C*P)**2:
                    counts[i] += 1
                    if counts[i] <= 3:
                        print("gap violation", k, i, flush=True)
                if not 4*A*A % F:
                    unit[i] += 1
                if not (P % C if i % 2 else k*P*P % (A*A)):
                    defect[i] += 1
                    if defect[i] <= 3:
                        print("integral norm", k, i, flush=True)
            A, C, B, D, P = d*A + B, d*C + D, d*A, d*C, P*d
    print("nongood", checked)
    for i in range(3, end + 1):
        print(i, "gap violations", counts[i], "min and witness", mins[i],
              "unit", unit[i], "integral norm", defect[i])


if __name__ == "__main__":
    strip_witnesses()
    ap = ArgumentParser()
    ap.add_argument("cap", type=int)
    ap.add_argument("end", type=int)
    ap.add_argument("fields", type=int, nargs="*")
    args = ap.parse_args()
    if args.fields:
        scan((u*j*j for u in args.fields for j in range(1, args.cap+1)), args.end)
    else:
        scan(range(2, args.cap+1), args.end)
