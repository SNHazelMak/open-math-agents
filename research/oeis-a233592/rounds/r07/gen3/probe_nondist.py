"""Non-distinguished Mapika divisors: is k ever an integer?"""
from math import gcd, isqrt

def divisors(n):
    n = abs(n)
    ds = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            ds.append(i)
            if i * i != n:
                ds.append(n // i)
        i += 1
    return ds

def search(Lmax_digits, bmax):
    # word length = number of pre-tail digits in Mapika, at least 2, then t,q extra?
    # Mapika: word of digits, then append t, then tail q.
    # Matrix product of the word (not including t).
    integer_k = []
    rational = 0
    checked_W = 0
    def rec(word):
        nonlocal rational, checked_W
        if len(word) >= 2:
            # matrix [[w,w],[1,0]] product
            A, B, C, D = 1, 0, 0, 1
            delta = 1
            for w in word:
                # (A B; C D) * (w w; 1 0) = (A*w+B, A*w; C*w+D, C*w)
                A, B, C, D = A*w + B, A*w, C*w + D, C*w
                delta *= w
            # det should be (-1)^{len} * prod? Mapika uses [[w,w],[1,0]], det = -w, so |det|=prod.
            E = A*D + B*C
            G = 2*B*D
            H = 2*A*C
            if G == 0 or H == 0:
                return
            HG2 = H * G * G
            # distinguished t = G/delta if delta divides G
            for W in divisors(HG2):
                if (W - G) % E != 0:
                    continue
                t = (W - G) // E
                if t <= 0 or (len(word) and t < word[-1]):
                    continue
                if W == 0 or (H * t * t) % W != 0:
                    continue
                q = H * t * t // W
                if q <= t:
                    continue
                checked_W += 1
                # k = A(At+2B)/(C(Ct+2D))
                num = A * (A * t + 2 * B)
                den = C * (C * t + 2 * D)
                if den == 0:
                    continue
                g = gcd(abs(num), abs(den))
                num //= g
                den //= g
                if den == 1 and num > 0:
                    # integer radicand; check gap
                    a = isqrt(num)
                    gap = num - a * a
                    integer_k.append((word, t, q, num, a, gap, gap <= 2 * a and gap > 0))
                else:
                    rational += 1
        if len(word) < Lmax_digits:
            lo = word[-1] if word else 1
            for b in range(lo, bmax + 1):
                rec(word + [b])
    rec([])
    print("checked_W", checked_W, "nonint", rational, "integer_k", len(integer_k))
    print(integer_k[:8])

if __name__ == "__main__":
    search(3, 6)
