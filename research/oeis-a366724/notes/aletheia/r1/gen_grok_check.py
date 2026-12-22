"""Numerical checks of every lemma used in the H3 write-up, for all k <= K."""
import sys

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40

def T(r):
    return r * (r - 1) // 2

def G(k, r):
    return k + 1 - r

def S(k, r):
    return sum(v * G(k, v) for v in range(1, r))

def points(k):
    """Return positions, labels (r,s) with s>=1, and index->row of each gap."""
    P = [0]
    lab = [(0, 0)]
    for r in range(1, k):
        g = G(k, r)
        for s in range(1, r + 1):
            P.append(P[-1] + g)
            lab.append((r, s))
    P.append(P[-1] + 1)
    lab.append((k, 1))
    return P, lab

fails = []

def check(name, cond, detail):
    if not cond:
        fails.append((name, detail))
        if len(fails) <= 12:
            print("FAIL", name, detail)

# ---------- Lemma 1: coordinates ----------
for k in range(2, KMAX + 1):
    P, lab = points(k)
    # extended p through T(k+1) = k(k+1)/2, but Q only through N = T(k)+1
    N = T(k) + 1
    check("L1.len", len(P) == N + 1, (k, len(P), N))
    # row formula
    for r in range(1, k):
        for u in range(0, r + 1):
            idx = T(r) + u
            expect = S(k, r) + u * G(k, r)
            check("L1.row", P[idx] == expect, (k, r, u, P[idx], expect))
    check("L1.final", P[N] == S(k, k) + 1, (k, P[N], S(k, k) + 1))
    # gaps nonincreasing and positive
    gaps = [P[i + 1] - P[i] for i in range(N)]
    check("L1.mono", all(gaps[i] >= gaps[i + 1] > 0 for i in range(N - 1)), k)
    # p = (k+1)*m - Phi
    # rho of gap b (1-based) 
    def rho(b):
        # b = 1..N, find r with T(r) < b <= T(r)+length
        if b == N:
            return k
        # full rows 1..k-1 cover T(k) gaps
        lo, hi = 1, k
        # binary via formula: r(r+1)/2 >= b, smallest r with T(r+1) >= b and T(r) < b
        r = 1
        while T(r + 1) < b:
            r += 1
        return r
    for m in range(0, N + 1):
        Phi = sum(rho(b) for b in range(1, m + 1))
        check("L1.pform", P[m] == (k + 1) * m - Phi, (k, m, P[m], (k + 1) * m - Phi))

print("lemma 1 scanned", KMAX)

# ---------- Lemma 3: trapped row ----------
trap_n = 0
for k in range(2, KMAX + 1):
    P, lab = points(k)
    Q = set(P)
    for r in range(1, k):
        g = G(k, r)
        # n with 2n <= r, g >= n+2, n >= 1
        nmax = r // 2
        for n in range(1, nmax + 1):
            if g < n + 2:
                continue
            d = n * g
            Sr = S(k, r)
            Sr1 = S(k, r + 1)
            trap_n += 1
            # every point of the closed row
            for u in range(0, r + 1):
                x = Sr + u * g
                check("L3.inQ", x in Q, (k, r, u))
                for ysign, y in ((1, x + d), (-1, x - d)):
                    if y < 0:
                        continue
                    if y in Q:
                        check("L3.trap", Sr <= y <= Sr1, (k, r, n, g, x, y))
            # length comparisons used in the proof
            if r >= 2:
                prev_len = (r - 1) * (g + 1)
                check("L3.prevlen", prev_len > d, (k, r, n, prev_len, d))
            next_len = (r + 1) * (g - 1)
            # following row is full: r+1 < k
            check("L3.nextrow", r + 1 < k, (k, r, g))
            check("L3.nextlen", next_len > d, (k, r, n, next_len, d))
print("lemma 3 parameter rows", trap_n)

# ---------- Lemma 4: suffix budget ----------
bud_n = 0
for k in range(2, KMAX + 1):
    for r in range(1, k):
        g = G(k, r)
        for n in range(1, r // 2 + 1):
            if g > n + 1:
                continue
            d = n * g
            for j in range(r, k + 1):
                bud_n += 1
                Bj = S(k, j) + (j - 1) * G(k, j)
                Uj = min(Bj, S(k, k) + 1)
                rhs = S(k, r) + (j + 1 - n) * d
                check("L4.budget", Uj < rhs, (k, r, n, j, g, Uj, rhs, Bj))
                # also the algebraic pieces
                h = j - r
                if h == 0:
                    A = (j + 1 - n) * d
                    check("L4.h0", (r - 1) * g < A // 1 and S(k, r) + (r - 1) * g < S(k, r) + (r + (n - 1) * (r - n)) * g, (k, r, n))
                if h >= 2:
                    # identity
                    A = (j + 1 - n) * n * g
                    left = 2 * (A + h * g)
                    right = (j * (n + 2) + (r - 2 * n) * (n - 2) + n * (h - 2)) * g
                    check("L4.id", left == right, (k, r, n, j, left, right))
                    check("L4.nonneg", (r - 2 * n) * (n - 2) >= 0 and n * (h - 2) >= 0, (k, r, n, h))
print("lemma 4 tuples", bud_n)

# ---------- Lemma 5: two steps, all adjacent triples in Q ----------
two_n = 0
eq_n = 0
for k in range(2, KMAX + 1):
    P, lab = points(k)
    Q = set(P)
    idx = {p: i for i, p in enumerate(P)}
    N = len(P) - 1
    # gaps entering point z (1-based index z): P[z]-P[z-1]
    for c in range(1, N):
        for b in range(c):
            d = P[c] - P[b]
            epos = P[c] + d
            if epos not in Q:
                continue
            e = idx[epos]
            if e > N:
                continue
            n = c - b
            m = e - c
            two_n += 1
            check("L5.nle", n <= m, (k, b, c, e, n, m))
            if n == m:
                eq_n += 1
                # all 2n gaps equal and in one row r < k, 2n <= r, d = n*G
                gaps = [P[i] - P[i - 1] for i in range(b + 1, e + 1)]
                check("L5.eqgaps", len(set(gaps)) == 1, (k, b, e, gaps[:6]))
                # row of gap b+1
                # find r with T(r) < b+1 <= T(r)+r or final
                def row_of_gap(gap_index):
                    # gap_index 1-based
                    if gap_index == N and N == T(k) + 1:
                        return k
                    r = 1
                    while T(r + 1) < gap_index:
                        r += 1
                    return r
                r = row_of_gap(b + 1)
                check("L5.row", r < k and 2 * n <= r and d == n * G(k, r), (k, r, n, d, G(k, r)))
                check("L5.span", T(r) <= b and e <= T(r + 1), (k, r, b, e, T(r), T(r + 1)))
print("lemma 5 triples", two_n, "equal", eq_n)

# ---------- Lemma 6 + assembly on every AP in every prefix ----------
# For every AP of at least 2 steps inside a prefix, the first equal adjacent count
# satisfies the Lemma 6 conclusions. If an AP had j steps inside prefix j, assembly contradicts.
ap_n = 0
asm_n = 0
for k in range(2, KMAX + 1):
    P, lab = points(k)
    Qset = set(P)
    idx = {p: i for i, p in enumerate(P)}
    N = len(P) - 1
    for j in range(2, k + 1):
        Mj = T(j) + j - 1
        cap = min(N, Mj)
        Bj = S(k, j) + (j - 1) * G(k, j)
        Uj = min(Bj, S(k, k) + 1)
        # endpoints in the prefix
        for bend in range(1, cap + 1):
            seen = set()
            for a0 in range(bend):
                d = P[bend] - P[a0]
                if d in seen:
                    continue
                seen.add(d)
                # full backward AP; record if it stays in prefix (always, positions increase)
                xs = []
                x = P[bend]
                while x in Qset and idx[x] <= cap:
                    xs.append(idx[x])
                    if x - d not in Qset:
                        break
                    x -= d
                xs.reverse()
                L = len(xs) - 1
                if L < 2:
                    continue
                ap_n += 1
                counts = [xs[i + 1] - xs[i] for i in range(L)]
                # nondecreasing
                check("L6.nondec", all(counts[i] <= counts[i + 1] for i in range(L - 1)), (k, j, counts))
                # first equal
                a = None
                for i in range(L - 1):
                    if counts[i] == counts[i + 1]:
                        a = i
                        break
                if a is None:
                    # strict: sum counts >= T(L+1), endpoint index >= T(L+1)
                    check("L6.strict", xs[-1] >= T(L + 1), (k, j, L, xs[-1], counts))
                    continue
                n = counts[a]
                check("L6.nbound", n >= a + 1, (k, j, a, n, counts))
                # row
                b, e = xs[a], xs[a + 2]
                gaps = [P[i] - P[i - 1] for i in range(b + 1, e + 1)]
                check("L6.const", len(set(gaps)) == 1, (k, gaps[:4]))
                r = 1
                while T(r + 1) < b + 1:
                    r += 1
                check("L6.row", r < k and T(r) <= b and e <= T(r + 1) and 2 * n <= r and d == n * G(k, r) and r <= j,
                      (k, j, r, n, d, b, e))
                # assembly-style bound: this AP has L steps, not necessarily j.
                # If L >= j and endpoint index <= cap, that would be an H3 counterexample.
                if L >= j and xs[-1] <= cap and xs[0] >= 0:
                    asm_n += 1
                    # must be impossible; record
                    check("ASM.no_h3", False, (k, j, L, d, xs))
print("APs with >=2 steps in prefixes", ap_n, "illegal full-j", asm_n)

# ---------- direct H3 / refined invariant ----------
viol_h3 = 0
viol_inv = 0
for k in range(2, KMAX + 1):
    P, lab = points(k)
    Qset = set(P)
    idx = {p: i for i, p in enumerate(P)}
    N = len(P) - 1
    for b in range(len(P)):
        r, s = lab[b]
        bound = 0 if r == 0 else max(r - 1, s)
        seen = set()
        for a in range(b):
            d = P[b] - P[a]
            if d in seen:
                continue
            seen.add(d)
            L = 0
            x = P[b]
            while x - d in Qset:
                x -= d
                L += 1
            if L > bound:
                viol_inv += 1
                check("INV", False, (k, r, s, L, bound, d))
    for j in range(2, k + 1):
        Mj = T(j) + (j - 1)
        cap = min(N, Mj)
        # any AP with j steps ending at index <= cap
        for b in range(cap + 1):
            seen = set()
            for a in range(b):
                d = P[b] - P[a]
                if d in seen:
                    continue
                seen.add(d)
                L = 0
                x = P[b]
                ok = True
                while L < j:
                    if x - d not in Qset:
                        ok = False
                        break
                    x -= d
                    L += 1
                    if idx[x] > cap:
                        ok = False
                        break
                if ok and L == j:
                    viol_h3 += 1
                    check("H3", False, (k, j, b, d))
print("viol inv", viol_inv, "viol h3", viol_h3)
print("TOTAL FAILS", len(fails))
if fails:
    sys.exit(1)
print("ALL CHECKS PASSED for k <=", KMAX)
