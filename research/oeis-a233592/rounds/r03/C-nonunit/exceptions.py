"""Detail the n>=2 solutions with u <= b1(b1+2), and factor a0."""
import ast, pathlib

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

def sqfree_part(n):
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

root = pathlib.Path(r"research/oeis-a233592/rounds/r01/B-chain")
for f in sorted(root.glob("bs_L*.txt")):
    for line in f.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line.startswith("("):
            continue
        word, q, n, a0 = ast.literal_eval(line)
        if n < 2:
            continue
        c, u = sqfree_part(q * (q + 4))
        b1 = word[0]
        if u > b1 * (b1 + 2):
            continue
        prefix, t = word[:-1], word[-1]
        al, be, ga, de = T_of(prefix)
        P = 1
        for x in prefix:
            P *= x
        A, B = AB(n, q)
        eps = 1 if len(word) % 2 == 0 else -1
        print("WORD", word, "q", q, "n", n, "L", len(word), "eps", eps)
        print("  a0", a0, factor(a0), "b1", b1, "u", u, "c", c, "Dfactors", factor(q*(q+4)))
        print("  al,be,ga,de,P,t", al, be, ga, de, P, t)
        print("  B_n", B, "be%B", be % B, "de%B", de % B)
        be1, de1 = be // B, de // B
        Phi_p = A + q * B + eps
        Phi_m = A + (q + 2) * B - eps
        print("  be1,de1", be1, de1, "Phi+", Phi_p, "Phi-", Phi_m)
        print("  q factors", factor(q), "Phi- % q", Phi_m % q, "Phi+ % q", Phi_p % q)
        # reduced denominator of R
        num = be1 * c * Phi_p
        den = q * de1 * Phi_m
        g = 0
        from math import gcd
        g = gcd(num, den)
        print("  R num/den", num, "/", den, "reduced den", den // g, "expect a0", a0)
        print("  reduced den factors", factor(den // g))
