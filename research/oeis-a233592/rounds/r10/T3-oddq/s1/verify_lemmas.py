# Exact checks for the odd-q 2-adic lemmas. No floats.
# py -X utf8 verify_lemmas.py

from math import gcd, isqrt


def v2(n: int) -> int:
    if n == 0:
        raise ValueError("v2(0)")
    n = abs(n)
    e = 0
    while n % 2 == 0:
        n //= 2
        e += 1
    return e


def sqfree_decomp(n: int):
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
            if e % 2 == 1:
                u *= p
        p = 3 if p == 2 else p + 2
    if x > 1:
        r = isqrt(x)
        if r * r == x:
            c *= r
        else:
            u *= x
    return c, u


def check_u_mod8(max_q: int) -> int:
    n = 0
    for q in range(1, max_q + 1, 2):
        c, u = sqfree_decomp(q * (q + 4))
        assert c * c * u == q * (q + 4)
        assert u % 8 == 5, (q, c, u)
        assert c % 2 == 1
        n += 1
    return n


def check_even_valuation(limit: int) -> int:
    n = 0
    for u in range(5, 80, 8):
        for A in range(0, limit):
            for C in range(0, limit):
                if A == 0 and C == 0:
                    continue
                N = A * A - u * C * C
                if N == 0:
                    continue
                assert v2(N) % 2 == 0, (u, A, C, N, v2(N))
                n += 1
    return n


def check_gap_even(max_q: int):
    """v2(k-m^2) even on every odd-q candidate, and count the H2-style box."""
    n = 0
    box = 0
    parity = {0: 0, 1: 0}  # (v2(j)+v2(m)) % 2 inside the far box
    w_over = 0
    for q in range(5, max_q + 1, 2):
        c, u = sqfree_decomp(q * (q + 4))
        if c < 8:
            continue
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            k = j * j * u
            m = isqrt(k)
            assert m * m < k < (m + 1) * (m + 1)
            g = k - m * m
            assert v2(g) % 2 == 0
            n += 1
            # w = j(q+2) - c m; positive iff m < j(q+2)/c
            num = j * (q + 2) - c * m
            if num <= 0:
                continue
            w = num
            # far box analogous to H2: 2j < w <= c+1 and w does not divide c*m
            if 2 * j < w <= c + 1 and (c * m) % w != 0:
                box += 1
                parity[(v2(j) + v2(m)) % 2] += 1
            if w > c + 1:
                w_over += 1
    return n, box, parity, w_over


def check_norm_formula_good_case():
    """k=2, constant digit 4 from index 2. |N(U_2)| = 2*P*j/c = 1."""
    # U0=1, U1=1+sqrt(2), U2 = b1 U1 + b0 U0 = 2(1+sqrt(2))+1 = 3+2 sqrt(2)
    A, B, k = 3, 2, 2
    N = A * A - k * B * B
    assert N == 1
    q, c, j, P = 4, 4, 1, 2
    assert abs(N) == 2 * P * j // c
    # second good case: k=3, m=1, g=2, 2 m^2/g = 1, so b1=1, q=2*1=2?
    # explicit_two: d*j = 2 m^2, d=2, m=1, j_digit=1, q=2.
    # q=2, q+4=6=c^2 u. 6=1*6 not square times squarefree with c>1? 6 squarefree, good case may have c=1.
    # k=13? skip. Check k=a^2+1 family briefly for a=2, k=5, g=1, digit from index 2 is 8.
    # q=8, q+4=12, not a square ratio with this k? explicit_two says b_i=2*m^2/g=8 for i>=2, q=8.
    # k*q = 5*8=40, M^2 (q+4)= M^2 * 12, 40/12 not a square. Wait.
    # d*J = 2 m^2, d=1, m=2, J=8, q=2*J=16? Let me re-read.
    # explicit_two: b k 2 = 2*j where d*j = 2*m^2. So the constant digit is 2*j = 4 m^2 / d.
    # For k=5, m=2, d=1, j=8, constant digit = 2*8 = 16.
    # q=16, q+4=20, k q = 80, M^2 (q+4) = M^2 * 20, 80/20=4=2^2. Yes M=2.
    # c^2 u = 16*20=320=64*5, c=8, u=5, j_rad=1, k=1*5. P=b0*b1.
    # b0=2, b1=J=8? The statement says b1=j where d*j=2 m^2, so b1=8, and tail digit q=16=2*b1.
    # P = b0*b1 = 2*8=16 if N=2.
    # |N(U_2)| should be 2*16*1/8 = 4.
    A2 = 2 * (8 + 1)  # U2 = m(b1+1) + b1 sqrt(k) = 2*9 + 8 sqrt(5)
    B2 = 8
    N2 = A2 * A2 - 5 * B2 * B2
    assert N2 == 4 or N2 == -4, N2
    assert abs(N2) == 2 * 16 * 1 // 8
    return abs(N), abs(N2)


def main():
    n8 = check_u_mod8(4000)
    nv = check_even_valuation(40)
    n, box, parity, w_over = check_gap_even(1500)
    norms = check_norm_formula_good_case()
    print("odd_q_checked", n8)
    print("valuation_pairs", nv)
    print("gap_even_candidates", n)
    print("far_box", box, "v2(j)+v2(m) mod 2", parity, "w_gt_c+1", w_over)
    print("good_norms", norms)
    print("ALL_ASSERTS_PASSED")


if __name__ == "__main__":
    main()
