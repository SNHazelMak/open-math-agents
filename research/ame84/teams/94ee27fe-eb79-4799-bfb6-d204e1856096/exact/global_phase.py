"""Compatibility of all forced global signed rectangles over the circle group."""
from collections import Counter
import ctypes
import itertools as it
import json
import sys
from phase import HERE, N, ALL, ONES, bits, layout, initial, propagate, affine_constraints, r, np
import backbone


native = ctypes.CDLL(str(HERE/'torus.dll')).torus_solve
ip = np.ctypeslib.ndpointer(np.int32, flags='C_CONTIGUOUS')
native.argtypes=[ctypes.c_int,ctypes.c_int,ip,ip]
native.restype=ctypes.c_int


def fixed(allow):
    pairs = set()
    for d in range(1,len(allow)):
        if allow[d] != ALL:
            for b,s in affine_constraints(allow[d]):
                pairs.add((min(b,d),max(b,d),s))
    return sorted(pairs)


def check(rels,dim=10):
    rel = np.array(rels,dtype=np.int32,order='C')
    out = np.zeros(3,np.int32)
    sat = native(dim,len(rel),rel,out)
    return bool(sat),out.tolist()


def rowcheck(geo,row):
    allow = backbone.solve_row(geo,row,True)
    assert isinstance(allow,list)
    rel = fixed(allow)
    sat,info = check(rel)
    return dict(key=row['key'], status='undecided' if sat else 'unsat', fixed=len(rel), info=info)


if __name__ == '__main__':
    assert check([(1,2,0),(1,2,1)],2)[0] is False
    assert check([(1,1,1)],1)[0] is True
    geo = r.Geo(2,6,2)
    cls = {row['key']:row for row in map(json.loads,(HERE/'classes.jsonl').read_text().splitlines())}
    dest = HERE/'global_phase.jsonl'
    done = {json.loads(l)['key'] for l in dest.read_text().splitlines()} if dest.exists() else set()
    tally = Counter()
    for line in (HERE/'backbone.jsonl').read_text().splitlines():
        row = json.loads(line); key = row['key']
        if row['reason'] != 'undecided' or key in done:
            continue
        cert = rowcheck(geo,cls[key])
        with dest.open('a') as f:
            f.write(json.dumps(cert)+'\n')
        tally[cert['status']] += 1
        print(cert,tally,flush=True)
