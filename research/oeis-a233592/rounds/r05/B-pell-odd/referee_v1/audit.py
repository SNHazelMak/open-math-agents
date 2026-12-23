"""Independent orbit and window checks, using inverse prefix matrices."""
from collections import Counter
from math import isqrt
from sys import argv


def orbit(j, u, length):
    k = j*j*u
    A, B, C, D, P = 1, 0, 0, 1, 1
    for i in range(length):
        # x_i=(D sqrt(k)-B)/(A-C sqrt(k)); sign(det)=sign(A^2-kC^2).
        sign = 1 - 2*(i % 2)
        m = sign*(A*A-k*C*C)
        assert m > 0
        b = (sign*(k*C*D-A*B) + isqrt(k*P*P))//m
        A, B, C, D = A*b+B, A*b, C*b+D, C*b
        P *= b
        yield b, A, P


def squares(n):
    return [v for v in range(2, n+1)
            if not any(v % (p*p) == 0 for p in range(2, isqrt(v)+1))]


def ranges():
    counts = Counter()
    for u in squares(200000):
        for j in range(1, isqrt(200000//u)+1):
            for L, (_, A, P) in enumerate(orbit(j, u, 8), 2):
                if L > 2 and (j*P) % A == 0:
                    counts[(L, u*j*j)] += 1
    print("All nonsquares <= 200000:", counts)
    for L in (5, 7, 9):
        for u in squares((L-2)**2-1):
            nge = 0
            for j in range(1, 10001):
                _, A, P = list(orbit(j, u, L-1))[-1]
                assert (j*P) % A != 0
                nge += j*(A-P) >= A
            print(L, u, "j <= 10000, defect >= 1:", nge)


def windows():
    for u in squares(8):
        cnt = Counter()
        first = None
        for j in range(1, 300001):
            a, x, y, v = [b for b, _, _ in orbit(j, u, 4)]
            p = x*y*v
            w = x*y + x*v + y*v + y
            assert (j*p) % (p+w)
            if 2*p % w:
                continue
            f = 1 if p % w == 0 else 2
            zp = f*p//w
            if not first:
                first = (j, a, x, y, v, f, zp)
            cnt["hits"] += 1
            cnt["f=1"] += f == 1
            cnt["x=y"] += x == y
            cnt["v=4(x+1)"] += v == 4*(x+1)
            cnt["actual lower bound"] += x*x > u*j*j
            cnt["inferred lower bound"] += x*x > u*(zp+f)**2
            cnt["actual upper bound"] += f*x*x <= (j-f)*(3*x+1)
            cnt["inferred upper bound"] += f*x*x <= zp*(3*x+1)
            cnt["z' matches"] += zp == j-f
        print(u, cnt, first)


def egypt():
    for u in (2, 7):
        solutions, pell = 0, []
        for z in range(1, 301):
            j = z+1
            a = isqrt(u*j*j)
            for x in range(a+1, 3*z+1):
                # ((x-z)y-zx)((x-z)v-z(x+1))=z^2 x(x+1).
                K = z*z*x*(x+1)
                h = x-z
                for den in range((-z*x-1) % h+1, z*(x+1)+1, h):
                    if K % den:
                        continue
                    y = (den+z*x)//h
                    v, rem = divmod(K//den+z*(x+1), h)
                    if rem or not x <= y <= v:
                        continue
                    assert x*y*v == z*(x*y+x*v+y*v+y)
                    solutions += 1
                    A, C = a*((x+1)*y*(v+1)+x*v), x*(y*v+y+v)
                    k = u*j*j
                    delta = A*A-k*C*C
                    if delta > 0 and 4*k*C*C % delta == 0:
                        q = 4*k*C*C//delta
                        assert z*(q+2) < 2*j*x*v*(y+1)
                        assert (a, x, y, v) != tuple(b for b, _, _ in orbit(j, u, 4))
                        pell.append((z, q))
        print(u, solutions, pell)


def gap():
    # A family satisfying the Egyptian and digit-size windows. Count admissible
    # primitive Pell denominators for its first element.
    for z in (8, 100, 10000):
        j = z+1
        x, y, v = 2*z, 4*z+1, 4*z+1
        C = x*(y*v+y+v)
        assert x*y*v == z*(x*y+x*v+y*v+y) and x*x > 2*j*j
        b4 = 3*C
        t, rem = divmod(2*j*b4*C, z)
        assert rem == 0
        q = t+2*j*x*v*(y+1)//z-2
        assert 2*C*b4 < t < q < 8*C*C
        print(z, C, b4, t, q)
        if z == 8:
            print("Q in window at D=1:", [Q for Q in range(1, C+1)
                  if 4*Q*Q >= 3*C*C and isqrt(2*Q*Q+1)**2 == 2*Q*Q+1])


def families():
    cnt = Counter()
    for m in range(1, 300001, 2):
        r = isqrt(5*m*m-4)
        if r*r != 5*m*m-4 or (r*r-1) % 18:
            continue
        b = (r*r-1)//2
        for h in range(1, min((r-1)//2, 300000//m)+1):
            assert [x for x, _, _ in orbit(h*m, 5, 4)] == [h*r, b, b, 4*(b+1)]
            cnt[r, m] += 1
    print(cnt, sum(cnt.values()))


if __name__ == "__main__":
    for name in argv[1:]:
        {"ranges": ranges, "windows": windows, "egypt": egypt, "gap": gap,
         "families": families}[name]()
