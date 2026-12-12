"""Use every forced bit of a rooted CSP as a global rectangle identity."""
from collections import Counter
import itertools as it
import json
import sys
from phase import HERE, N, ALL, ONES, bits, layout, initial, propagate, r
from pair import build
from pysat.solvers import Solver


def frame_tables(aa,bb):
    pairs = list(it.product(aa,bb))
    for a,b in pairs:
        yield {(d,e): int((a==d) != (b==e)) if a==d or b==e else 2 for d,e in pairs}
    for p in it.permutations(bb):
        yield {(d,e):int(e != p[aa.index(d)]) for d,e in pairs}


def solve_row(geo, row, get_allow=False):
    planes = layout(geo,row['conf'])
    allow = initial(planes)
    stats = Counter()
    while True:
        cert = propagate(allow)
        if cert:
            return dict(reason='spectrum', **stats)
        changed = False

        def restrict(d,e,p):
            nonlocal changed
            for a,b in [(d,e),(e,d)]:
                mask = ONES[b] if p else (ALL ^ ONES[b])
                nxt = allow[a] & mask
                if nxt != allow[a]:
                    changed = True
                    allow[a] = nxt

        for t,aa in planes.items():
            if t > 127:
                continue
            bb = planes[t^255]
            tests = {}
            for d,e in it.product(aa,bb):
                yes = bool(allow[d] & ONES[e])
                no = bool(allow[d] & (ALL ^ ONES[e]))
                if not (yes and no):
                    tests[d,e] = int(yes)
            opts = [tbl for tbl in frame_tables(aa,bb) if all(tbl[p]==s for p,s in tests.items())]
            if not opts:
                return dict(reason='block', **stats)
            for p in opts[0]:
                s = opts[0][p]
                if s < 2 and all(u[p]==s for u in opts):
                    restrict(*p,s)
        if changed:
            stats['table_pass'] += 1
            continue
        cnf,lookup = build(planes,allow,expose=True)
        with Solver(name='cadical195',bootstrap_with=cnf) as sat:
            if not sat.solve():
                return dict(reason='root_sat', **stats)
            possible = set(sat.get_model())
            for (d,e),v in lookup.items():
                if not (allow[d] & ONES[e] and allow[d] & (ALL ^ ONES[e])):
                    continue
                if v in possible and -v in possible:
                    continue
                s = int(v in possible)
                if sat.solve(assumptions=[-v if s else v]):
                    possible.update(sat.get_model())
                else:
                    restrict(d,e,s)
                    stats['forced_bits'] += 1
        if not changed:
            return allow if get_allow else dict(reason='undecided', **stats)
        stats['backbone_pass'] += 1


def main():
    geo = r.Geo(2,6,2)
    cls = {row['key']:row for row in map(json.loads,(HERE/'classes.jsonl').read_text().splitlines())}
    dest = HERE/'backbone.jsonl'
    done = {json.loads(l)['key'] for l in dest.read_text().splitlines()} if dest.exists() else set()
    tally = Counter()
    for line in (HERE/'fourier.jsonl').read_text().splitlines():
        row = json.loads(line); key = row['key']
        if row['method'] != 'undecided' or key in done:
            continue
        cert = solve_row(geo,cls[key])
        cert['key'] = key
        with dest.open('a') as f:
            f.write(json.dumps(cert)+'\n')
        tally[cert['reason']] += 1
        if sum(tally.values())%5 == 0:
            print(tally, flush=True)
    print(tally, flush=True)


if __name__ == '__main__':
    main()
