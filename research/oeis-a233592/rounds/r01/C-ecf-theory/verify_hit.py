"""Verify whether a form reaches (1,q,q) and whether depth-2 rho=2 is possible."""
from math import gcd, isqrt

def step(A,B,C):
    D = B*B + 4*A*C
    w = (B + isqrt(D)) // (2*A)
    # confirm floor
    assert (B + isqrt(D)) // (2*A) == w
    A1 = C + B*w - A*w*w
    B1 = w*(2*A*w - B)
    C1 = A*w*w
    g = gcd(gcd(abs(A1),abs(B1)),abs(C1))
    return w, (A1//g, B1//g, C1//g), g

def orbit(A,B,C, steps=8):
    out = []
    for i in range(steps):
        w, nxt, g = step(A,B,C)
        out.append((w, (A,B,C), nxt, g))
        A,B,C = nxt
        if (A,B,C) == (1, out[0][0] if False else A, C) and A==1 and B==C:
            break
    return out

# claimed depth-4 hit q=6 form (7,10,5)
print("orbit (7,10,5)")
for row in orbit(7,10,5, 8):
    print(row)

print("--- q=6 depth2 candidates with rho formula ---")
# U = z(q+z)/(q(q+4)-z*z) integer?
for q in range(2, 30):
    z = 1 if q%2 else 2
    while z <= q-2:
        den = q*(q+4) - z*z
        num = z*(q+z)
        if num % den == 0:
            print("INTEGER", q, z, num//den)
        z += 2
print("done scan")

# Also check form (2,2,1) forward
print("orbit (2,2,1)")
for row in orbit(2,2,1, 6):
    print(row)
