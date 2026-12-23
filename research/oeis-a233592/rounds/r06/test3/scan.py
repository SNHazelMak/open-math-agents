"""Search adjacent-unit events at indices 2 through depth (inclusive)."""
from collections import Counter
from math import gcd, isqrt
import sys


def scan(k, a, depth, counts, low, events):
    g = k-a*a
    if g == 0 or 2*a*a % g == 0:
        return
    counts['starts'] += 1
    A, B, C = g, 2*a*a, a*a
    path = [a]
    for i in range(2, depth+1):
        b = (B+isqrt(B*B+4*A*C))//(2*A)
        path.append(b)
        T, D = 2*b*A-B, C+b*(B-b*A)
        F, H = T*T, A*D
        counts['steps'] += 1
        above = g*F > 4*a*a*H
        if above:
            counts['above'] += 1
        if F*2 % H == 0:
            den = 1 if F % H == 0 else 2
            event = (k, i, path.copy(), F*den//H, den, above)
            counts[i, den, above] += 1
            if len(events) < 80 or i > 3 or above:
                events.append(event)
        if above and (i not in low or H < low[i][0]*gcd(H, F)):
            low[i] = (H//gcd(H, F), k, path.copy())
        if i < depth:
            A, B, C = D, b*T, b*b*A
            z = gcd(A, B, C)
            A, B, C = A//z, B//z, C//z


def run(mode, bound, depth):
    counts, low, events = Counter(), {}, []
    if mode == 'dense':
        for k in range(2, bound+1):
            scan(k, isqrt(k), depth, counts, low, events)
    elif mode == 'fields':
        for u in (2, 3, 5, 6, 7, 10, 11, 13, 15, 17, 21, 29):
            for j in range(1, bound+1):
                k = u*j*j
                scan(k, isqrt(k), depth, counts, low, events)
    print(counts)
    for event in events:
        print(event)
    for i, entry in low.items():
        print(i, entry[0].bit_length(), entry if i < 7 else entry[1])


if __name__ == '__main__':
    run(sys.argv[1], *map(int, sys.argv[2:]))
