"""Independent integer surds and second-order continuants, no original imports."""
import json
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path
from time import monotonic

root = Path(__file__).resolve().parent.parent
primes = [p for p in range(2, 98) if all(p % z for z in range(2, p))]
modulus = prod(primes)
divisors = {1: ()}


def count_nonzero(n, m, table):
    g = gcd(n, m)
    n, m = n // g, m // g
    for z, sign in ((n, 1), (m, -1)):
        common = gcd(z, modulus)
        if common not in divisors:
            divisors[common] = tuple(p for p in primes if common % p == 0)
        for p in divisors[common]:
            z //= p
            e = sign
            while z % p == 0:
                z //= p
                e += sign
            table[p][e] += 1


def scan(start, end):
    expected = json.loads((root / f'shard-{start:05}-{end}.json').read_text())['actual']
    f_changes, n_changes = ({p: Counter() for p in primes} for _ in range(2))
    directions, same, fixed, content = (Counter() for _ in range(4))
    max_u = 0
    n_k = 0
    witness = None
    for k in range(max(2, start), end + 1):
        a = isqrt(k)
        if a*a == k:
            continue
        n_k += 1
        # x=(r+s sqrt(k))/t; conductor is proportional to s*A/t,
        # A the leading coefficient after removing common polynomial content.
        r, s, t = 0, 1, 1
        fn, fd = 1, 1
        u, v, prev_u, prev_v, prev_b = 1, 0, 0, 1, 1
        norm = 1
        hit = False
        last = 1
        for i in range(40):
            sk = s*s*k
            b = (r + isqrt(sk)) // t
            assert (r*t == sk-r*r) == (i == 1)
            assert not i or (r*r < sk < (r+t)**2)
            diff = b*t - r
            z = sk - diff*diff
            R, S, T = b*t*diff, b*t*s, z
            g = gcd(R, S, T)
            R, S, T = R//g, S//g, T//g
            unchanged = (r, s, t) == (R, S, T)
            if not hit and unchanged:
                fixed[str(i)] += 1
                hit = True
            u, v, prev_u, prev_v, prev_b = b*u+prev_b*prev_u, b*v+prev_b*prev_v, u, v, b
            new_norm = abs(u*u-k*v*v)
            assert new_norm*t*t == norm*z
            count_nonzero(new_norm, norm, n_changes)
            norm = new_norm
            c = gcd(u, v)
            if c < last and witness is None:
                witness = (k, i, last, c)
            last = c
            content[c] += 1
            max_u = max(max_u, u.bit_length(), v.bit_length())
            new_fn = S*T
            new_fd = gcd(T*T, 2*R*T, S*S*k-R*R)
            h = gcd(new_fn, new_fd)
            new_fn, new_fd = new_fn//h, new_fd//h
            num, den = new_fn*fd, new_fd*fn
            directions['up' if num > den else 'down' if num < den else 'same'] += 1
            if num == den:
                same['same' if unchanged else 'different'] += 1
            count_nonzero(num, den, f_changes)
            fn, fd = new_fn, new_fd
            r, s, t = R, S, T
    assert n_k == expected['radicands']
    assert n_k == expected['rho2']
    assert max_u == expected['max_bit_length']
    assert directions == expected['f_direction']
    assert same == expected['same_D_direct_form']
    assert fixed == expected['first_fixed']
    assert content == {int(j): v for j, v in expected['u_content_nonzero_counts'].items()}
    for name, table in [('padic_conductor_changes', f_changes), ('padic_norm_steps', n_changes)]:
        assert table == {int(p): {int(i): n for i, n in h.items()} for p, h in expected[name].items()}
    print('matched', start, end, 'content drop', witness, flush=True)


if __name__ == '__main__':
    import sys
    lo, hi = map(int, sys.argv[1:])
    begin = monotonic()
    for j in range(lo, hi):
        scan(j * 10000 + 1, (j+1) * 10000)
        print('seconds', round(monotonic()-begin, 2), flush=True)
