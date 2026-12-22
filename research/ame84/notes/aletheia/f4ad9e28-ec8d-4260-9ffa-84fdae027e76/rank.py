"""Modular lower rank via exact bounded integers and FLINT panels."""
from orbits import np
from threadpoolctl import threadpool_limits
import flint
from time import perf_counter

WIDTH = 640
P = 65537
assert (WIDTH+1)*P**2+P < 2**53


def reduce(a):
    # Arguments integral with absolute value < 2^53-P. Even if the quotient is
    # rounded near a tie, this only changes the representative by a multiple of P.
    a -= np.rint(a/P)*P
    assert a.min() >= -P and a.max() <= P


def exact(a):
    return flint.nmod_mat((a.astype(np.int64) % P).tolist(), P)


def rank(a, seed=3):
    rng = np.random.default_rng(seed)
    m, n = a.shape
    t = perf_counter()
    assert abs(a).max() < 2**23
    a = a.astype(np.float64)
    reduce(a)
    for i in range(0, min(m, n), WIDTH):
        b = a[i:, i:]
        if min(b.shape) <= 2*WIDTH:
            return i + exact(b).rank()
        for trial in range(18):
            if trial:
                # A row addition preserves every conclusion from the Schur rank.
                u = rng.permutation(b.shape[0])[:WIDTH]
                v = rng.permutation(b.shape[1])[:WIDTH]
                b[:WIDTH] += b[u]
                b[:, :WIDTH] -= b[:, v]
                reduce(b[:WIDTH])
                reduce(b[:, :WIDTH])
            try:
                f = exact(b[:WIDTH, :WIDTH]).inv()
            except ZeroDivisionError:
                continue
            break
        else:
            raise ArithmeticError(f"no pivot panel at {i}")
        inv = np.fromiter(map(int, f.entries()), dtype=np.float64).reshape(WIDTH, WIDTH)
        reduce(inv)
        rhs = inv @ b[:WIDTH, WIDTH:]
        reduce(rhs)
        for j in range(WIDTH, b.shape[0], 1536):
            sub = b[j:j+1536, WIDTH:]
            sub -= b[j:j+1536, :WIDTH] @ rhs
            reduce(sub)
        print("pivots", i+WIDTH, "extra mixes", trial, "seconds", round(perf_counter()-t, 1),
              flush=True)
    return min(m, n)


def run(A, D):
    from scipy.sparse import csr_matrix
    D = D.astype(np.int32)
    peak = int(abs(A).max())*int(abs(D).sum(axis=1).max())
    assert peak < 2**31 and not np.any(csr_matrix(D) @ A[:-1])
    print("integer residual zero; absolute product-sum bound", peak, flush=True)
    D = D.astype(np.float64)
    # The exact rank of these dependencies over Q is at least the modular Gram rank.
    assert D.shape[1]*abs(D).max()**2 < 2**53
    r = exact(D @ D.T).rank()
    print("syzygies", D.shape, "rank at least", r, flush=True)
    del D
    target = len(A)-r
    print("target", target, "packed peak", abs(A).max(), flush=True)
    rng = np.random.default_rng(1826)
    # Fold excess rows into the retained rows; include the total mass row.
    for k in range(target+120, len(A)):
        u = rng.choice(target+120, 7, replace=False)
        A[u] += A[k]*rng.choice([-1, 1], len(u))[:, None]
    A = A[:target+120]
    for _ in range(3):
        A -= A[rng.permutation(len(A))]
    ans = rank(A)
    print("augmented rank at least", ans, "needed", target)
    assert ans == target


if __name__ == "__main__":
    with threadpool_limits(8):
        a = np.random.default_rng(3).integers(0, P, size=(1680, 1670), dtype=np.int32)
        a[1580:] = a[:100]+a[300:400]
        q = rank(a)
        print("self-test", q)
        assert q == 1580 == exact(a).rank()
