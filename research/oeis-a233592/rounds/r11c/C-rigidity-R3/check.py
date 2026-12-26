"""Exact checks for C1–C6. Run with py -X utf8 check.py [q_max]."""

from collections import Counter
from math import gcd, isqrt
from sys import argv

import sympy as sp


def identities():
    A, B, C, E, b, X, Y, z = sp.symbols("A B C E b X Y z")
    m, g, q, t, h, H, R, v = sp.symbols("m g q t h H R v")
    j, c, x, y, u, ell, alpha = sp.symbols("j c x y u ell alpha")
    k = m**2 + g
    D = q*(q+4)/c**2
    checks = []

    def eq(left, right):
        assert sp.cancel(left - right) == 0, (left, right)
        checks.append(1)

    # C1 and C2: scan polynomial, fixed point, square and endpoint identities.
    poly = lambda w: A*w**2+B*w+C
    eq(poly(X).subs(B, -A*x-C/x), (X-x)*(A*X-C/x))
    eq(-X**2*poly(b+b/X), -poly(b)*X**2-(2*b*b*A+b*B)*X-b*b*A)
    eq(poly(q+1).subs({B: -q*A, C: -q*A}), A)
    eq(c**2*j**2*D*q, (j*q)**2*(q+4))
    eq((m+m/(m+1))**2, (m+1)**2-2+1/(m+1)**2)
    eq((x-m)*(x+m)/2-m, (x**2-m**2-2*m)/2)
    eq((x+m)**2-2*m*(x+m+1), x**2-m**2-2*m)
    eq((b+z)*(t-alpha*b/(b+z)), t*z-b*(alpha-t))
    eq(alpha*(alpha-q)-q, alpha**2-q*(alpha+1))

    # C3: forms, determinants, and the final digit.
    F = lambda a, d: g*a**2-2*m*m*a*d-m*m*d**2
    eq(F(X, 1), X**2*(k-(m+m/X)**2))
    assert (sp.Matrix([[b, b], [1, 0]])**2-b*sp.Matrix([[b+1, b], [1, 1]])).expand() == sp.zeros(2)
    eq((b+1)*1-b, 1)
    eq((A/C-(A*z+B)/(C*z+E))*C*(C*z+E), A*E-B*C)
    f = sp.Poly(F(A*X+B*Y, C*X+E*Y), X, Y)
    leading = f.coeff_monomial(X**2)
    middle = f.coeff_monomial(X*Y)
    constant = f.coeff_monomial(Y**2)
    eq(leading, F(A, C))
    eq(middle**2-4*leading*constant, 4*m**2*k*(A*E-B*C)**2)
    eq(q*alpha*(t+t/alpha-t*alpha/q), -t*(alpha**2-q*(alpha+1)))
    eq((t*alpha/q)**2-t*t*alpha/q-t**2/q, t**2/q**2*(alpha**2-q*(alpha+1)))
    eq((H*t)**2+4*H*(H*t**2/q), H**2*t**2*(q+4)/q)
    eq((q-h)**2-h**2, q*(q-2*h))
    eq(H*h**2-h, h*(H*h-1))
    eq(H*h*R-R*(R+1), R*(H*h-1-R))
    eq(H*(h*R)**2, (H*h**2)*R**2)

    # C4: both successive square comparisons.
    K = R*(R+1)
    P = K+2*H
    W = 2*m**2+g
    eq(P**2-(K**2+4*H*R**2), 4*H*(R+H))
    eq(W**2-4*m**2*k, g**2)
    eq((W-1)**2-4*m**2*k, (g-1)**2-4*m**2)
    eq((2*P-1-4*H*(R+H)).subs(R, 3*H-1+v),
       2*H**2+2*H-1+(8*H-2)*v+2*v**2)
    eq((4*P-4-4*H*(R+H)).subs(R, 2*H-1), 4*H**2+4*H-4)
    eq((4*H*(R+H)-2*P+1).subs(H, (R+1)/2), R**2)
    eq((P-1-R).subs(H, (R+1)/2), R*(R+1))
    eq(W*(2*m**2-g)+g**2, 4*m**4)
    eq((P-g-g*R).subs(H, 1), (R+1)*(R-g)+2)

    # C5: signed offsets (x here nonnegative).
    eq((c**2*(D*y**2-x**2)).subs(x, ((q+2)*y-ell)/c),
       2*(q+2)*y*ell-ell**2-4*y**2)
    eq(c**2*(D*y**2-x**2), ((q+2)*y-c*x)*((q+2)*y+c*x)-4*y**2)
    eq((c**2*(D*y**2-x**2)).subs(q, (c*x-u)/y),
       2*c*x*(2*y-u)-u*(4*y-u))
    eq(u*(4*y-u), 4*y**2-(2*y-u)**2)
    eq(c*(D*y**2-(q*y/c-1)**2), 4*q*y**2/c+2*q*y-c)
    eq(k-(m-1)**2, g+2*m-1)

    # C7: polynomial substitutions and the integral defect.
    G, r, s, a = sp.symbols("G r s a")
    eq((G*A)*(G*E)-(G*B)*(G*C), G**2*(A*E-B*C))
    eq(F(x*(C*z+E), C*z+E), F(x, 1)*(C*z+E)**2)
    eq(X*(r*(C*(b+b/X)+E)-A*(b+b/X)-B),
       r*((C*b+E)*X+C*b)-((A*b+B)*X+A*b))
    eq(q*(H*q-2*H*t+H*t**2/q), H*(q-t)**2)
    eq(q*a**2*(H*q-2*H*t+H*t**2/q), H*(a*(q-t))**2)
    eq(q*(H*q-2*H*t+s)-H*(q-t)**2, q*s-H*t**2)
    print("SymPy rational identities:", len(checks), "plus one matrix identity")


def scan(q, k, m, counts):
    """Exact projective version of the scan, including freezes and parity."""
    N = (q-m)*(q+m+11)
    A, B, C = 1, 0, -k
    odd = set()
    last = m
    for i in range(N+1):
        assert A > 0 > C
        b = (isqrt(B*B-4*A*C)-B)//(2*A)
        assert A*b*b+B*b+C < 0 < A*(b+1)**2+B*(b+1)+C
        assert b >= last and (i != 0 or b == m)
        if B == C == -b*A and b <= q:
            if b < q and (N-i) % 2:
                odd ^= {b}
            counts["fixed q" if b == q else "fixed below q"] += 1
            return b == q, odd
        if b > q:
            assert A*(q+1)**2+B*(q+1)+C <= 0
            counts["overshot"] += 1
            return False, odd
        if i == N:
            counts["cutoff"] += 1
            return False, odd
        if b < q:
            odd ^= {b}
        last = b
        A, B, C = -(b*b*A+b*B+C), -(2*b*b*A+b*B), -b*b*A
        content = gcd(A, B, C)
        A, B, C = A//content, B//content, C//content


def square_divisors(n):
    root = 1
    for p, order in sp.factorint(n).items():
        root *= p**(order//2)
    return sp.divisors(root)


def exhaust(limit):
    counts = Counter()
    examples = set()
    for q in range(17, limit+1):
        Q = q*(q+4)
        hs = square_divisors(q)
        for c in square_divisors(Q):
            if q % c == 0 or (q+4) % c == 0:
                continue
            D = Q//(c*c)
            assert c*c*D == Q and isqrt(D)**2 != D and c <= q
            counts["split (q,c)"] += 1
            for j in range(1, (c-1)//3+1):
                counts["j in range"] += 1
                if gcd(c, j) != 1:
                    continue
                m, s = divmod(j*(q+2), c)
                if 3*j >= s or c*m % s == 0:
                    continue
                W0 = s*(q+2)-2*j
                if min(q, c*m*(q+2)//W0)*W0 > c*m*(q+1):
                    continue
                k = j*j*D
                if not (0 < m and m*m < k < (m+1)**2):
                    continue
                g = k-m*m
                counts["scalar tuples"] += 1
                hit, odd = scan(q, k, m, counts)
                assert all(m <= d < q for d in odd)
                assert not (hit and len(odd) in (1, 2))
                if q <= 500:
                    residues = {r*r % D for r in range(D)}
                    for d1 in range(m, q):
                        for d2 in range(d1+1, q):
                            counts["free pairs through q=500"] += 1
                            val, rem = divmod(2*d1*d2, c*j)
                            if not rem and val % D in residues:
                                counts["free pairs passing through q=500"] += 1
                for y in range(1, isqrt((c-1)//(2*j))+1):
                    for e in (-1, 0, 1):
                        counts["(tuple,y,e)"] += 1
                        x = q*y//c+e
                        d, rem = divmod(c*j*(D*y*y-x*x), 2)
                        if rem or not (0 < d < q):
                            continue
                        counts[f"scalar d, e={e}"] += 1
                        assert d != m and e != 1
                        assert e != -1 or (j == y == 1 and g <= 2)
                        if (q, c, j, D, m, s, y, e, x, d) == (338, 78, 1, 19, 4, 28, 6, 0, 26, 312):
                            examples.add("singleton")

                # C2/C3 give d1=m and t=d2>a*h, hence t>(m+1)(q-t).
                # cj | 2mt is necessary. Test all remaining t and r modulo D.
                step = c*j//gcd(c*j, 2*m)
                lo = (m+1)*q//(m+2)+1
                for t in range(((lo+step-1)//step)*step, q, step):
                    counts["endpoint t after divisibility"] += 1
                    assert 2*m*t % (c*j) == 0
                    v = (2*m*t//(c*j)) % D
                    r = sp.sqrt_mod(v, D)
                    if r is not None:
                        counts["endpoint t with square residue"] += 1
                        assert 0 <= r < D and (2*m*t-c*j*r*r) % (c*j*D) == 0
                        if (q, c, j, D, m, s, t) == (252, 96, 1, 7, 2, 62, 192):
                            assert (2*m*t-c*j) == c*j*D
                            examples.add("pair")

                # C3/C4, independently of the scan and proposed residue.
                for h in hs:
                    H = q//(h*h)
                    R = H*h-1
                    K = R*(R+1)
                    assert H*h*h == q and h*R == q-h and K == H*(q-h)
                    if R <= m+1 or gcd(g, m) != 1 or g*R <= 2*m*m:
                        continue
                    counts["C4 input before discriminant"] += 1
                    assert 4*m*m*k != K*K+4*H*R*R
    assert limit < 338 or examples == {"singleton", "pair"}
    print("q_max:", limit)
    for key in sorted(counts):
        print(f"{key}: {counts[key]}")


if __name__ == "__main__":
    identities()
    exhaust(int(argv[1]) if len(argv) > 1 else 30000)
