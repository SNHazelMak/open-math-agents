"""2-adic constraints on a twist-invariant integral orthogonal-array index.

All columns are the admissible physical word orbits. Four-marginal equations
are generated using the integral indicator basis (no Walsh division).
"""
from itertools import combinations, product
from math import gcd


def shift(x):
    a,b,c,d,e,f,g,h = x
    return (d,a,b,c,h,e,f,g)


def make_orbits():
    orbits, seen = [], set()
    for w in product(range(4), repeat=8):
        if w in seen:
            continue
        x, o, phase = w, [], 0
        while x not in seen:
            o.append(x)
            seen.add(x)
            x = shift(x)
            phase += 2*((x[0]//2) + (x[4]//2))
        assert x == w
        if (phase + len(o)) % 4 == 0:
            orbits.append(o)
    return orbits


def row_masks(orbits):
    # A 4 in this key is a wildcard, not a physical digit.
    endian = "little"
    width = (len(orbits)+1+7)//8
    keys, keep = [], set()
    for k in range(5):
        for slots in combinations(range(8), k):
            for vals in product(range(3), repeat=k):
                key = [4]*8
                for i,v in zip(slots, vals):
                    key[i] = v
                q = tuple(key)
                rots = [q]
                for _ in range(3):
                    rots.append(shift(rots[-1]))
                if q == min(rots):
                    keep.add(q)
                    keys.append((slots, vals, q))
    enc = {k:[bytearray(width) for _ in range(3)] for k in keep}
    for j,o in enumerate(orbits):
        for k in range(5):
            for slots in combinations(range(8), k):
                vals = {}
                for w in o:
                    q = [4]*8
                    for i in slots:
                        q[i] = w[i]
                    q = tuple(q)
                    if q in keep:
                        vals[q] = vals.get(q, 0) + 1
                for q,v in vals.items():
                    for bit in range(3):
                        if v & (1<<bit):
                            enc[q][bit][j//8] |= 1<<(j%8)
    return [(tuple(int.from_bytes(m,endian) for m in enc[q]), 4**(4-len(slots))) for slots,vals,q in keys]


def negate(x):
    # Two's complement, independently in each bit column.
    carry = 0
    out = []
    for a in x:
        out.append(a ^ carry)
        carry |= a
    return tuple(out)


def add(x,y):
    carry = 0
    z = []
    for a,b in zip(x,y):
        t = a^b
        z.append(t^carry)
        carry = (a&b)|(t&carry)
    return tuple(z)


def check(rows, k):
    mod = 2**k
    ranks, forced = [], 1
    # RHS remains in Z/(2^k) times lambda; dividing a row is accounted
    # for by multiplying all its future left pivots by 2 instead.
    stack = [(x[:k]+(0,)*max(0,k-len(x)), t % mod) for x,t in rows]
    for s in range(k):
        rank = 0
        base = 1<<(k-s)
        i = 0
        while i < len(stack):
            x,t = stack[i]
            if not x[s]:
                i += 1
                continue
            stack[i] = stack[-1]
            stack.pop()
            rank += 1
            b = x[s] & -x[s]
            v = sum((1<<j) for j in range(k-s) if x[j+s]&b)
            iv = pow(v,-1,base)
            multiples = [((0,)*k,0)]
            for h in range(1,base):
                prev,z = multiples[-1]
                multiples.append((add(prev,x),(z+t)%mod))
            for j,(y,u) in enumerate(stack):
                h = sum((1<<l) for l in range(k-s) if y[s+l]&b)
                if h:
                    z,m = multiples[-h*iv % base]
                    stack[j] = add(y,z), (u+m)%mod
            # Earlier rows had zero s-th plane and still do: their h was even.
        ranks.append(rank)
        for x,t in stack:
            forced = max(forced,(1<<(s+1))//gcd(1<<(s+1),t))
    # Each pivot column is now cleared to all k bits from the remaining rows.
    print("mod",mod,"unit-pivot ranks by valuation",ranks,
          "zero rows",len(stack),"necessary index multiple",forced)
    return forced


if __name__ == "__main__":
    o = make_orbits()
    assert len(o)==8192 and sum(map(len,o))==32640
    rows = row_masks(o)
    print("columns",len(o),"distinct marginal rows",len(rows))
    for k in (1,2,3,4):
        check(rows,k)
