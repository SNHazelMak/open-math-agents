"""Per-class exact necessary phase tests, with append-only restart checkpoints."""
import itertools as it
import json
import sys
import time
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
import numpy as np
from strategies import r6s2 as r


N = 1024
ALL = (1 << N) - 1
ONES = [int.from_bytes(np.packbits(np.fromiter(((x & d).bit_count() & 1 for x in range(N)),
                 dtype='u1'),bitorder='little').tobytes(),'little') for d in range(N)]
OBS = [sorted(T) for T in it.combinations(range(8),4)]


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b


def span_basis(seq):
    basis = {}
    for t in seq:
        while t:
            i = t.bit_length()-1
            if i not in basis:
                basis[i] = t
                break
            t ^= basis[i]
    return list(basis.values())


def affine_constraints(allowed):
    # Each such beta gives a fixed +/- sign for translation of the derivative.
    lead = (allowed & -allowed).bit_length()-1
    dirs = ALL
    for k in bits(allowed):
        dirs &= ALL ^ ONES[k ^ lead]
        if dirs == 1:
            return
    for v in bits(dirs ^ 1):
        yield v, (v & lead).bit_count() & 1


def layout(geo, conf):
    _,_,X = r.support_from_conf(geo,conf,8,4)
    sym = r._sym(X,8,2,2)
    masks = (sym != 0) @ (1 << np.arange(8))
    planes = {k:tuple(np.flatnonzero((masks & (255 ^ k)) == 0)[1:].tolist())
              for k in (sum(1 << i for i in t) for t in OBS)}
    assert all(len(s) == 3 and s[0]^s[1] == s[2] for s in planes.values())
    return planes


def initial(planes):
    allow = [ALL]*N
    for t, group in planes.items():
        a,b,_ = planes[t^255]
        ok = ONES[a] | ONES[b]
        for d in group:
            allow[d] &= ok
    return allow


def propagate(allow):
    from collections import deque
    queue = deque(i for i,s in enumerate(allow) if s != ALL and i)
    in_queue = set(queue)
    count = 0
    while queue:
        d = queue.popleft()
        in_queue.remove(d)
        if not allow[d]:
            return {'method':'fourier_empty','d':d,'deductions':count}
        for b,parity in affine_constraints(allow[d]):
            mask = ONES[d] if parity else (ALL ^ ONES[d])
            nxt = allow[b] & mask
            if nxt != allow[b]:
                count += 1
                allow[b] = nxt
                if b not in in_queue:
                    in_queue.add(b)
                    queue.append(b)
    return None


def main():
    geo = r.Geo(2,6,2)
    cls = HERE/'classes.jsonl'
    dest = HERE/'fourier.jsonl'
    done = {json.loads(l)['key'] for l in dest.read_text().splitlines()} if dest.exists() else set()
    tally = {}
    for line in cls.read_text().splitlines():
        row = json.loads(line); key = row['key']
        if key in done:
            continue
        planes = layout(geo,row['conf'])
        allow = initial(planes)
        cert = propagate(allow)
        if cert is None:
            n = min(s.bit_count() for s in allow[1:])
            cert = dict(method='undecided',min_frequency_count=n)
        cert['key'] = key
        with dest.open('a') as f:
            f.write(json.dumps(cert)+'\n')
        tally[cert['method']] = tally.get(cert['method'],0)+1
        if sum(tally.values())%100 == 0:
            print(tally, flush=True)
    print(tally, flush=True)


if __name__ == '__main__':
    main()
