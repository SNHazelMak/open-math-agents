"""Track tau = 2A/C on x=(A+B sqrt(k))/C. Integer tau for i>=1?"""
import math

def isqrt(n):
    return int(math.isqrt(n))

def gcd3(a, b, c):
    return math.gcd(math.gcd(abs(a), abs(b)), abs(c))

def scan(k, steps, bcap):
    a0 = isqrt(k)
    if a0 * a0 == k:
        return "square"
    g = k - a0 * a0
    good = (2 * a0 * a0) % g == 0
    A, B, C = 0, 1, 1
    bprev = 0
    first = None
    for i in range(steps):
        if C < 0:
            A, B, C = -A, -B, -C
        # floor( (A + B sqrt(k))/C )
        # = floor( (A + isqrt(B^2 k)) / C ) if the remainder is handled:
        # isqrt(B*B*k) <= B sqrt(k) < isqrt+1, so if C>0,
        # floor( (A + B sqrt(k))/C ) = (A + isqrt(B*B*k)) // C
        # ONLY if {B sqrt(k)} doesn't matter when adding A... actually
        # (A + s)//C where s = isqrt(B^2 k), true floor is (A+s)//C if
        # B sqrt(k) < s+1, which is true, and floor((A+real)/C) equals (A+s)//C
        # iff there is no integer strictly between (A+s)/C and (A+B sqrt(k))/C.
        # If C=1, yes floor(A+real)=A+floor(real).
        # In general, floor((A+real)/C) = (A + floor(real)) // C only sometimes.
        # Safer: real = B sqrt(k), floor((A+real)/C) = max m with m C <= A + real
        # i.e. (m C - A) <= B sqrt(k), if m C >= A then (m C - A)^2 <= B^2 k.
        s = isqrt(B * B * k)
        # binary-search-free: candidate from (A+s)//C, then adjust by 1
        b = (A + s) // C
        # verify and adjust
        def ok(m):
            # m <= x < m+1
            # m C - A <= B sqrt(k) and (m+1)C - A > B sqrt(k)
            left = m * C - A
            right = (m + 1) * C - A
            if left < 0:
                left_ok = True
            else:
                left_ok = left * left <= B * B * k
            if right <= 0:
                right_ok = False
            else:
                right_ok = right * right > B * B * k
            return left_ok and right_ok
        if not ok(b):
            if ok(b + 1):
                b = b + 1
            elif ok(b - 1):
                b = b - 1
            else:
                return ("floorfail", i, b, good)
        if b < bprev:
            return ("dec", i, b, good)
        if b > bcap:
            return ("cap", i, b, first, good)
        # tau = 2A/C
        if i >= 1 and (2 * A) % C == 0:
            if first is None:
                first = (i, (2 * A) // C, b, C)
        # tail: x^2 = b(x+1) => 2A = b C and B^2 k = A^2 + b C^2
        if 2 * A == b * C and B * B * k == A * A + b * C * C:
            return ("TAIL", i, b, good, first)
        # step
        F = b * C - A
        den = B * B * k - F * F
        if den == 0:
            return ("zero", i, good)
        nA, nB, nC = b * C * F, b * C * B, den
        g3 = gcd3(nA, nB, nC)
        A, B, C = nA // g3, nB // g3, nC // g3
        bprev = b
    return ("end", first, bprev, good)

print("k=2", scan(2, 8, 10**9))
print("k=3", scan(3, 8, 10**9))
print("k=27", scan(27, 8, 10**9))
print("k=13", scan(13, 40, 10**18))
print("k=19", scan(19, 40, 10**18))

found_tail = []
found_int = []
other = []
n = 0
for k in range(2, 4000):
    a = isqrt(k)
    if a * a == k:
        continue
    g = k - a * a
    if (2 * a * a) % g == 0:
        continue
    n += 1
    r = scan(k, 25, 10**24)
    tag = r[0]
    if tag == "TAIL":
        found_tail.append((k, r))
    elif tag == "end" and r[1] is not None:
        found_int.append((k, r[1]))
    elif tag == "cap" and r[3] is not None:
        found_int.append((k, "cap", r[3]))
    elif tag not in ("end", "cap"):
        other.append((k, r))
print("n", n, "tails", len(found_tail), "int_tau", len(found_int), "other", len(other))
print("int examples", found_int[:8])
print("other examples", other[:5])
print("tail examples", found_tail[:3])
