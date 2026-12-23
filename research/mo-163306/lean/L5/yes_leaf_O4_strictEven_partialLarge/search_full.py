"""Complete search of sigma-equivariant split extensions of (Z/8)^3 by C4 x C2^2.
Commutant of T = Z/8[sigma] has 512 elements; enumerate order-2 X cycled by sigma."""
import itertools
import time
from collections import Counter

N = 8

def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % N for j in range(3)] for i in range(3)]

def mp(A, v):
    return [sum(A[i][k] * v[k] for k in range(3)) % N for i in range(3)]

def add(u, v):
    return [(u[i] + v[i]) % N for i in range(3)]

def inv_count(images):
    seen = {(0, 0, 0)}
    frontier = [(0, 0, 0)]
    while frontier:
        v = frontier.pop()
        for im in images:
            for g in im:
                w = tuple(add(list(v), g))
                if w not in seen:
                    seen.add(w)
                    frontier.append(w)
    return len(seen)

S = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
S2 = mm(S, S)
I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]

def poly(a, b, c):
    M = [[0] * 3 for _ in range(3)]
    for coef, P in ((a, I), (b, S), (c, S2)):
        for i in range(3):
            for j in range(3):
                M[i][j] = (M[i][j] + coef * P[i][j]) % N
    return M

def mat_pow(A, n):
    R = [row[:] for row in I]
    for _ in range(n):
        R = mm(R, A)
    return R

def order_of(A):
    R = [row[:] for row in I]
    for k in range(1, 9):
        R = mm(R, A)
        if R == I:
            return k
    return None

t0 = time.time()
# all 512 commutant elements
elts = {}
for a, b, c in itertools.product(range(N), repeat=3):
    M = poly(a, b, c)
    elts[(a, b, c)] = M

# sigma conjugation on polynomials: sigma * (aI+b sig+c sig^2) * sigma^-1
# = aI + b sig + c sig^2, since sig commutes with polynomials in sig!
# WAIT: the commutant is polynomials in sigma, and sigma commutes with all of
# them, so sigma X sigma^-1 = X for every X in the commutant.
# That means the cycle condition Y = sigma X sigma^-1 forces Y = X.
# So no element of the commutant is moved by sigma!
print("sanity: sigma conjugates a sample", flush=True)
sample = poly(1, 2, 3)
conj = mm(S, mm(sample, S2))  # S * M * S^-1, S^3=I so S^-1=S^2
print("equal to sample:", conj == sample)

# So the commutant is fixed pointwise by sigma-conjugation. A cycled pair
# (X, sigma X sigma^-1) with X != sigma X sigma^-1 CANNOT both lie in the
# commutant unless they are equal. But Y must commute with T, and the
# commutant of T (for T with distinct eigenvalues, i.e. not scalar) is
# exactly the polynomials. Check whether any order-4 T has a LARGER commutant.
print("commutant sizes of order-4 elements:", flush=True)
sizes = Counter()
ord4 = []
for abc, M in elts.items():
    if order_of(M) == 4:
        ord4.append((abc, M))
# commutant = {X in M_3(Z/8) : XT=TX}. Full matrix ring is 8^9 = 134217728,
# too big. But we only need X of order 2. Use that X must commute with T and
# T = aI+b sig+c sig^2. Solve TX=XT linearly over Z/8.
# 9 unknowns, 9 equations. Do it per T-kind only (3 kinds).

def comm_order2(T):
    """Enumerate X in M_3(Z/8) with XT=TX, X^2=I, by solving the linear system
    then brute-forcing the free variables. Returns list of X."""
    # equations: (TX - XT)_ij = 0. Each is linear in the 9 entries of X.
    # Build 9 x 9 matrix over Z/8 and RREF, tracking free vars.
    rows = []
    for i in range(3):
        for j in range(3):
            coef = [0] * 9
            # (TX)_ij = sum_k T_ik X_kj ; (XT)_ij = sum_k X_ik T_kj
            for k in range(3):
                coef[k * 3 + j] = (coef[k * 3 + j] + T[i][k]) % N  # X_kj
                coef[i * 3 + k] = (coef[i * 3 + k] - T[k][j]) % N  # X_ik
            rows.append(coef)
    # gaussian elimination over Z/8 (not a field). Use smith-like approach:
    # iterate, for each column find a pivot with minimal 2-valuation.
    A = [row[:] for row in rows]
    pivots = {}  # col -> row
    used_rows = set()
    for col in range(9):
        best = None
        for r in range(9):
            if r in used_rows:
                continue
            v = A[r][col]
            if v % N == 0:
                continue
            val = 0
            vv = v % N
            while vv % 2 == 0:
                vv //= 2
                val += 1
            if best is None or val < best[0]:
                best = (val, r, v % N)
        if best is None:
            continue
        _, r, piv = best
        used_rows.add(r)
        pivots[col] = r
        # clear other rows in this column as far as divisibility allows
        for r2 in range(9):
            if r2 == r:
                continue
            c = A[r2][col] % N
            if c % N == 0:
                continue
            # need multiplier m with m*piv ≡ c (mod 8), only if piv divides c
            g = gcd(piv, N)
            if c % g != 0:
                continue
            m = (c // g) * pow(piv // g, -1, N // g) % (N // g)
            for k in range(9):
                A[r2][k] = (A[r2][k] - m * A[r][k]) % N
    free = [c for c in range(9) if c not in pivots]
    # verify consistency: eliminated rows must be zero
    # (system is homogeneous, always consistent if elimination is correct)
    out = []
    for vals in itertools.product(range(N), repeat=len(free)):
        x = [0] * 9
        for c, v in zip(free, vals):
            x[c] = v
        for col, r in pivots.items():
            piv = A[r][col] % N
            rhs = 0
            for c in free:
                rhs = (rhs + A[r][c] * x[c]) % N
            # piv * x_col ≡ -rhs (mod 8)
            target = (-rhs) % N
            g = gcd(piv, N)
            if target % g != 0:
                x = None
                break
            x[col] = ((target // g) * pow(piv // g, -1, N // g)) % (N // g)
        if x is None:
            continue
        X = [[x[i * 3 + j] for j in range(3)] for i in range(3)]
        if mat_pow(X, 2) == I:
            out.append(X)
    return out, len(free)

def gcd(a, b):
    while b:
        a, b = b, a % b
    return a

# test on one T
abc, T = ord4[0]
print("testing commutant enum for T", abc, flush=True)
t1 = time.time()
Xs, nfree = comm_order2(T)
print(f"free vars {nfree}, order-2 in commutant: {len(Xs)} in {time.time()-t1:.1f}s", flush=True)
