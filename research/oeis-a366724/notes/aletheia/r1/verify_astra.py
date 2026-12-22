import sys

def setup(k):
    K = k + 1
    G = lambda r: K - r
    T = lambda r: r * (r - 1) // 2
    S = [0] * (k + 2)
    for r in range(1, k + 1):
        S[r + 1] = S[r] + r * G(r)
    # extended p over indices 0..T(k+1)
    p = [0]
    for r in range(1, k + 1):
        for _ in range(r):
            p.append(p[-1] + G(r))
    N = T(k) + 1
    return K, G, T, S, p, N

def lean_Q(k, y):
    K = k + 1
    Ssum = lambda j: sum(s * (K - s) for s in range(j))
    if y == 0:
        return True
    for jp in range(1, k):
        for r in range(jp):
            if y == Ssum(jp) + (r + 1) * (K - jp):
                return True
    return y == Ssum(k) + 1

fails = []
KMAX = int(sys.argv[1])
for k in range(2, KMAX + 1):
    K, G, T, S, p, N = setup(k)
    Qset = set(p[:N + 1])
    # Lemma 1 row formula
    for r in range(1, k + 1):
        for u in range(r + 1):
            if p[T(r) + u] != S[r] + u * G(r):
                fails.append(('L1', k, r, u))
    # Lemma 2: Lean Q equals p-image
    if k <= 20:
        top = S[k] + k + 3
        for y in range(top):
            if lean_Q(k, y) != (y in Qset):
                fails.append(('L2Q', k, y))
    # Lemma 3
    for r in range(1, k):
        g = G(r)
        for n in range(1, r // 2 + 1):
            if g < n + 2:
                continue
            d = n * g
            for x in Qset:
                if S[r] <= x <= S[r + 1]:
                    for y in (x + d, x - d):
                        if y in Qset and not (S[r] <= y <= S[r + 1]):
                            fails.append(('L3', k, r, n, x, y))
    # Lemma 4
    for r in range(1, k):
        g = G(r)
        for n in range(1, r // 2 + 1):
            if g > n + 1:
                continue
            for j in range(r, k + 1):
                Bj = S[j] + (j - 1) * G(j)
                Uj = min(Bj, S[k] + 1)
                if not (Uj < S[r] + (j + 1 - n) * n * g):
                    fails.append(('L4', k, r, n, j))
    # Lemma 5 (all b<c<e<=N equal differences)
    pos = {v: i for i, v in enumerate(p[:N + 1])}
    for b in range(N + 1):
        for c in range(b + 1, N + 1):
            d = p[c] - p[b]
            e = pos.get(p[c] + d)
            if e is None:
                continue
            n, m = c - b, e - c
            if n > m:
                fails.append(('L5a', k, b, c, e))
            if n == m:
                ok = any(T(r) <= b and e <= T(r + 1) and 2 * n <= r and d == n * G(r) for r in range(1, k))
                if not ok:
                    fails.append(('L5b', k, b, c, e))
    # H3 literal (Lean semantics with nat subtraction), all t<=bound, m
    for j in range(2, k + 1):
        bound = S[j] + (j - 1) * (K - j)
        for t in range(bound + 1):
            if t not in Qset:
                continue
            for m in range(1, t // j + 1):
                if all(i * m <= t and (t - i * m) in Qset for i in range(j + 1)):
                    fails.append(('H3', k, j, t, m))
    # Refined invariant: longest AP ending at each point
    pts = sorted(Qset)
    for idx, x in enumerate(pts):
        if idx == 0:
            continue
        # find row R, s
        if idx == N:
            R, s = k, 1
        else:
            R = max(r for r in range(1, k) if T(r) < idx)
            s = idx - T(R)
        best = 0
        for y in pts[:idx]:
            d = x - y
            L = 0
            z = x
            while z - d in Qset and z - d >= 0:
                z -= d
                L += 1
            best = max(best, L)
        if best > max(R - 1, s):
            fails.append(('inv', k, R, s, best))
    if k % 10 == 0:
        print('k', k, 'fails so far', len(fails), flush=True)
print('fails', fails[:20], len(fails))
