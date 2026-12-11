"""Verify exact F_p-rank identity for prime-subgroup quadratic phase states and test AME(8,5) calibration PT."""
from __future__ import annotations
import math, sys, time
import numpy as np

sys.path.insert(0, ".")
from engine.core import Problem


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in range(2, int(n ** 0.5) + 1):
        if n % p == 0:
            return False
    return True


def fp_rank(M: np.ndarray, p: int) -> int:
    """Exact rank of small matrix M over GF(p), p prime."""
    A = (M % p).astype(np.int32, copy=True)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i, c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1:
            A[r, c:] = (A[r, c:] * inv) % p
        for i in range(r + 1, rows):
            f = int(A[i, c])
            if f != 0:
                A[i, c:] = (A[i, c:] - f * A[r, c:]) % p
        r += 1
        if r == rows:
            break
    return r


def test_identity_and_85():
    # 1. Verify identity on (4,3), (4,4), (6,4)
    rng = np.random.default_rng(0)
    for n, d in [(4, 3), (4, 4), (6, 4)]:
        P = Problem(n, d)
        is_pow2 = (d & (d - 1)) == 0
        p = 2 if is_pow2 else d
        r = int(round(math.log2(d))) if is_pow2 else 1
        m = n * r
        A = np.zeros((m, m), dtype=np.int32)
        for i in range(n):
            for j in range(i + 1, n):
                for u in range(r):
                    for v in range(r):
                        val = int(rng.integers(0, p))
                        A[i * r + u, j * r + v] = val
                        A[j * r + v, i * r + u] = val
        # Build explicit tensor psi = N^{-1/2} exp(2pi i / p * sum_{a<b} A[a,b] v_a v_b)
        N = d ** n
        idx = np.arange(N, dtype=np.int64)
        feats = np.empty((m, N), dtype=np.int32)
        rem = idx
        for i in range(n - 1, -1, -1):
            val = rem % d
            rem = rem // d
            if is_pow2:
                for u in range(r):
                    feats[i * r + u] = (val >> u) & 1
            else:
                feats[i] = val
        f = np.zeros(N, dtype=np.int32)
        for a in range(m):
            for b in range(a + 1, m):
                if A[a, b]:
                    f = (f + A[a, b] * feats[a] * feats[b]) % p
        psi = (np.exp(2j * np.pi * f / p) / math.sqrt(N)).reshape(P.shape)
        e_exact = P.cut_errors(psi)
        e_rank = np.empty(len(P.cuts))
        for ci, (S, Sc) in enumerate(P.cuts):
            ri = [s * r + u for s in S for u in range(r)]
            ci_ = [s * r + u for s in Sc for u in range(r)]
            rk = fp_rank(A[np.ix_(ri, ci_)], p)
            e_rank[ci] = math.sqrt(p ** (len(ri) - rk) - 1)
        diff = float(np.max(np.abs(e_exact - e_rank)))
        print(f"Identity check ({n},{d}) p={p}: max |e_exact - e_rank| = {diff:.2e}")

    # 2. Test fast PT on AME(8,5) (full 28 quadratic pairs over F_5)!
    P = Problem(8, 5)
    p = 5
    pairs = [(i, j) for i in range(8) for j in range(i + 1, 8)]
    A = np.zeros((8, 8), dtype=np.int32)
    for i, j in pairs:
        A[i, j] = A[j, i] = int(rng.integers(0, p))

    def score(mat):
        tot = 0.0
        mx = 0.0
        for S, Sc in P.cuts:
            rk = fp_rank(mat[np.ix_(S, Sc)], p)
            df = 4 - rk
            e2 = float(p ** df - 1)
            tot += math.log1p(e2)
            if e2 > mx:
                mx = e2
        return tot / len(P.cuts), math.sqrt(mx)

    cur_e, cur_mx = score(A)
    print(f"\nAME(8,5) random start: logE={cur_e:.4f} max_err={cur_mx:.4f}")
    t0 = time.perf_counter()
    steps = 0
    while time.perf_counter() - t0 < 5.0 and cur_mx > 0:
        i, j = pairs[int(rng.integers(len(pairs)))]
        old = int(A[i, j])
        new = int(rng.integers(0, p - 1))
        if new >= old:
            new += 1
        A[i, j] = A[j, i] = new
        ne, nmx = score(A)
        if ne <= cur_e or rng.random() < math.exp(-(ne - cur_e) / 0.05):
            cur_e, cur_mx = ne, nmx
        else:
            A[i, j] = A[j, i] = old
        steps += 1
    dt = time.perf_counter() - t0
    print(f"AME(8,5) PT result: steps={steps} dt={dt:.3f}s logE={cur_e:.6f} max_err={cur_mx:.4e}")
    if cur_mx == 0.0:
        # Verify on full 5^8 = 390,625 tensor!
        t1 = time.perf_counter()
        N = 5 ** 8
        idx = np.arange(N, dtype=np.int64)
        coords = np.empty((8, N), dtype=np.int32)
        rem = idx
        for i in range(7, -1, -1):
            coords[i] = rem % 5
            rem = rem // 5
        f = np.zeros(N, dtype=np.int32)
        for i in range(8):
            for j in range(i + 1, 8):
                if A[i, j]:
                    f = (f + A[i, j] * coords[i] * coords[j]) % 5
        psi = (np.exp(2j * np.pi * f / 5) / math.sqrt(N)).reshape(P.shape)
        m = P.metrics(psi)
        print(f"AME(8,5) FULL 5^8 TENSOR VERIFY ({time.perf_counter()-t1:.2f}s): max_err={m['max_err']:.3e} mean_err={m['mean_err']:.3e}")


if __name__ == "__main__":
    test_identity_and_85()
