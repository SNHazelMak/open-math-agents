"""Trace which factor forces a0 > b1 on every recorded n>=2 solution."""
import ast, pathlib
from math import gcd

def factor(n):
    n = abs(int(n))
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p = 3 if p == 2 else p + 2
    if n > 1:
        out.append((n, 1))
    return out

def T_of(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al * x + be, al * x, ga * x + de, ga * x
    return al, be, ga, de

def AB(n, q):
    A, B = 1, 0
    for _ in range(n):
        A, B = A + B * q, A + B + B * q
    return A, B

def sqparts(n):
    c = 1
    u = 1
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p = 3 if p == 2 else p + 2
    if x > 1:
        u *= x
    return c, u

root = pathlib.Path(r"research/oeis-a233592/rounds/r01/B-chain")
bad = 0
for f in sorted(root.glob("bs_L*.txt")):
    for line in f.read_text(encoding="utf-8").splitlines():
        if not line.strip().startswith("("):
            continue
        word, q, n, a0 = ast.literal_eval(line.strip())
        if n < 2:
            continue
        prefix, t = word[:-1], word[-1]
        al, be, ga, de = T_of(prefix)
        A, B = AB(n, q)
        eps = 1 if len(word) % 2 == 0 else -1
        Phi_p = A + q * B + eps
        Phi_m = A + (q + 2) * B - eps
        c, u = sqparts(q * (q + 4))
        num = be * c * Phi_p
        den = q * de * Phi_m
        g = gcd(num, den)
        red = den // g
        if red != a0:
            # a0 from file is divisibility minimal a; red should match
            print("MISMATCH", word, q, n, "file", a0, "red", red)
            bad += 1
            continue
        b1 = word[0]
        # largest prime factor of a0, and a0 / gcd(a0, b1!) style: part of a0 coprime to all digits
        digs = 1
        for x in word:
            digs *= x
        cop = a0
        gdigits = gcd(a0, digs)
        # kernel coprime to the product of digits and to b1
        kernel = a0 // gcd(a0, digs)
        # also kernel coprime to be
        kernel_be = a0 // gcd(a0, be)
        print(f"L{len(word)} n{n} b1={b1} q={q} a0={a0} kernel_digits={kernel} kernel_be={kernel_be} factors={factor(a0)}")
print("mismatches", bad)
