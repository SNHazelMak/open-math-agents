"""Rooted rectangle-sign CSP. UNSAT is exact for unrestricted U(1) phases."""
from collections import Counter
import hashlib
import itertools as it
import json
import sys
from phase import HERE, N, ALL, ONES, bits, layout, initial, propagate, affine_constraints, r
from pysat.solvers import Solver


def build(planes, allow, full=False, expose=False):
    pair_vars = {}
    cnf = []

    def var(d,b):
        if not b:
            return 1
        key = (min(d,b), max(d,b))
        if key not in pair_vars:
            pair_vars[key] = len(pair_vars) + 2
        return pair_vars[key]

    cnf.append([-1])
    groups = {}
    for t, ap in planes.items():
        for d in ap:
            groups.setdefault(d, set()).add(planes[t^255])
    for d, plist in sorted(groups.items()):
        entries = {0}
        for B in plist:
            for b in B[:2]:
                if b not in entries:
                    entries.update([x^b for x in entries])
        if full:
            entries = range(N)
        for B in sorted(plist):
            for v in sorted(entries):
                vs = [v] + [v^b for b in B]
                if v != min(vs):
                    continue
                lits = [var(d,b) for b in vs]
                for a,b,c in it.combinations(lits,3):
                    cnf.extend([[a,b,c],[-a,-b,-c]])
        for u,par in affine_constraints(allow[d]):
            if u not in entries:
                continue
            for v in sorted(entries):
                if v >= v^u:
                    continue
                a = var(d,v); b = var(d,v^u)
                if par:
                    b = -b
                cnf.extend([[-a,b],[a,-b]])
    return cnf, pair_vars if expose else len(pair_vars)+1


def solve_row(geo, row, full=False, limit=5000, dump=False):
    planes = layout(geo,row['conf'])
    allow = initial(planes)
    assert propagate(allow) is None
    cnf, nv = build(planes, allow, full)
    with Solver(name='cadical195',bootstrap_with=cnf, with_proof=dump) as solver:
        solver.conf_budget(limit)
        status = solver.solve_limited()
        stats = solver.accum_stats()
        if dump and status is False:
            path = HERE / f"proof_{row['key']}.drat"
            path.write_text('\n'.join(solver.get_proof())+'\n')
            path.with_suffix('.cnf').write_text(f'p cnf {nv} {len(cnf)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cnf))
    return dict(key=row['key'], status={True:'relaxation_sat',False:'unsat',None:'limit'}[status],
                vars=nv,clauses=len(cnf),conflicts=stats['conflicts'])


def main():
    geo = r.Geo(2,6,2)
    classes = {row['key']:row for row in map(json.loads,(HERE/'classes.jsonl').read_text().splitlines())}
    if len(sys.argv)>1 and sys.argv[1].isdigit():
        print(solve_row(geo,classes[int(sys.argv[1])], '--full' in sys.argv, dump='--dump' in sys.argv))
        return
    dest = HERE/'pair.jsonl'
    done = {json.loads(l)['key'] for l in dest.read_text().splitlines()} if dest.exists() else set()
    tally = Counter()
    for line in (HERE/'fourier.jsonl').read_text().splitlines():
        row = json.loads(line); key = row['key']
        if row['method'] != 'undecided' or key in done:
            continue
        cert = solve_row(geo,classes[key])
        with dest.open('a') as f:
            f.write(json.dumps(cert)+'\n')
        tally[cert['status']] += 1
        if sum(tally.values())%10 == 0:
            print(tally, flush=True)
    print(tally, flush=True)


if __name__ == '__main__':
    main()
