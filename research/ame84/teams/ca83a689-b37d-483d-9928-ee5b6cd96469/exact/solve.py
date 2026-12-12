"""Replay certificates, then solve translated F4(a) pairing CSPs with phase lifts."""
import argparse
from collections import Counter
import itertools
import json
import os
from pathlib import Path
import sqlite3
import time
import traceback

from phase import ALL, HERE, N, ONES, affine_constraints, initial, layout, np, r
from engine.core import Problem
from pysat.solvers import Solver
import backbone
import global_phase
import local_phase
import characters

ROOT = HERE.parents[2]
OLD = HERE.parent.parent / '94ee27fe-eb79-4799-bfb6-d204e1856096' / 'exact'
SHAPE = (4,) * 8
P = Problem(8, 4)


def records(name):
    with (OLD / name).open() as f:
        return {v['key']: v for v in map(json.loads, f)}


def log(*msg):
    with (HERE / 'progress.log').open('a', encoding='utf8') as f:
        print(time.strftime('%Y-%m-%d %H:%M:%S'), *msg, file=f)


def save_best(x):
    x = x.reshape(SHAPE)
    if abs(np.linalg.norm(x) - 1) > 5e-16:
        x = x / np.linalg.norm(x)
    score = P.metrics(x)['max_err']
    meta = HERE / 'best_score.json'
    if not meta.exists() or score < json.loads(meta.read_text())['max_err']:
        tmp = HERE / 'best.partial.npy'
        np.save(tmp, x)
        os.replace(tmp, HERE / 'best_state.npy')
        tmp = HERE / 'score.partial'
        tmp.write_text(json.dumps({'max_err': score}))
        os.replace(tmp, meta)
        log('best', score)
    return score


def geometry(geo, row):
    pl = layout(geo, row['conf'])
    diag = ALL
    for a, b, _ in pl.values():
        diag &= ONES[a] | ONES[b]
    assert not diag, "diagonal constraints do not force constant modulus"
    return pl


def replay(pl, w):
    a = initial(pl)
    for d, e, s in w['steps']:
        assert not a[d] & ((ALL ^ ONES[e]) if s else ONES[e])
        a[e] &= ONES[d] if s else (ALL ^ ONES[d])
    assert not a[w['empty']]


class Cnf:
    def __init__(self):
        self.n = 1
        self.cnf = [[-1]]
        self.cache = {}

    def var(self):
        self.n += 1
        return self.n

    def gate(self, a, b, op):
        # Literal 1 is false. Use signed literals to share complementary XORs.
        if op == 'xor':
            sign = (-1 if a*b < 0 else 1)
            a, b = abs(a), abs(b)
            if a == b or a == 1 or b == 1:
                return sign * (1 if a == b else max(a, b))
        else:
            sign = 1
            if a == -b or 1 in (a, b):
                return 1
            if a == b or b == -1:
                return a
            if a == -1:
                return b
        key = (op, min(a,b), max(a,b))
        if key not in self.cache:
            self.cache[key] = z = self.var()
            if op == 'xor':
                self.cnf.extend([[-a,-b,-z], [a,b,-z], [-a,b,z], [a,-b,z]])
            else:
                self.cnf.extend([[-z,a],[-z,b],[z,-a,-b]])
        return sign*self.cache[key]

    def add(self, a, b, carry):
        out = []
        for i, (u,v) in enumerate(zip(a,b)):
            h = self.gate(u,v,'xor')
            out.append(self.gate(h,carry,'xor'))
            if i+1 < len(a):
                carry = -self.gate(-self.gate(u,v,'and'),-self.gate(h,carry,'and'),'and')
        return out


def quotient(allow, d):
    basis = {}
    for v, s in affine_constraints(allow[d]):
        while v and (k := v.bit_length()) in basis:
            v0, s0 = basis[k]
            v ^= v0
            s ^= s0
        if v:
            basis[v.bit_length()] = v, s
        else:
            assert s == 0
    return [basis[k] for k in sorted(basis, reverse=True)]


def rooted_blocks(pl, count):
    for t, A in sorted(pl.items()):
        if t >= 128:
            continue
        B = pl[t ^ 255]
        ab = [a^b for a in (0,*A) for b in (0,*B)]
        roots = [x for x in range(N) if all(x <= x^v for v in ab)]
        # Include the common root; shuffle the rest deterministically to mix subspaces.
        np.random.default_rng(t).shuffle(suffix := roots[1:])
        for x in ([0] + suffix)[:count]:
            yield x, A, B, ab


def problem(pl, allow, count, bits, outer):
    c = Cnf()
    theta = [[1]*bits if x == 0 else [c.var() for _ in range(bits)] for x in range(N)]
    deriv = {}
    labels = {}
    bases = {}

    def edge(d,x):
        if (d,x) in deriv:
            return deriv[d,x]
        if d not in bases:
            bases[d] = quotient(allow,d)
        y = x
        sign = 0
        for v,s in bases[d]:
            if y^v < y:
                y ^= v
                sign ^= s
        if (d,y) not in labels:
            labels[d,y] = [c.var() for _ in range(bits or 1)]
        z = labels[d,y].copy()
        if sign:
            z[-1] *= -1
        deriv[d,x] = z
        if bits:
            # floor(K*(theta[x+d]-theta[x])) is the pixel difference or
            # one less. Signed rectangles shift that floor by exactly K/2.
            value = c.add(theta[x^d], [-a for a in theta[x]], c.var() if outer else -1)
            for a,b in zip(z,value):
                c.cnf.extend([[-a,b],[a,-b]])
        return z

    for x,A,B,ab in rooted_blocks(pl,count):
        axes = {(u,v):c.var() for u in A for v in B}
        c.cnf.append(list(axes.values()))
        for d,e in itertools.product(A,B):
            equal, opposite = set(), set()
            # Four elementary (d,e) faces per 4-by-4 block. The two
            # orientations of each edge matter when floor/antipode is used.
            for v in ab:
                y = x^v
                for h,j in ((d,e),(e,d)):
                    if y > y^j:
                        continue
                    z = edge(h,y)
                    w = edge(h,y^j)
                    diff = [c.gate(a,b,'xor') for a,b in zip(z,w)]
                    equal.update(-l for l in diff)
                    opposite.update(-l for l in diff[:-1])
                    opposite.add(diff[-1])
            active = c.var()
            for (u,b),sel in axes.items():
                if (d == u) != (e == b):
                    c.cnf.append([-sel,active])
            for sel,ls in ((axes[d,e],equal),(active,opposite)):
                for signed in ls - {-1}:
                    c.cnf.append([-sel,signed])
    return c,theta


def trial(pl, allow, spec, geo, row, replay_cert=False):
    if spec[0] == 'circle':
        def verify(phases):
            sym = r._sym(r.support_from_conf(geo,row['conf'],8,4)[2],8,2,2)
            arr = np.zeros(SHAPE,complex)
            arr[tuple(sym.T)] = np.exp(2j*np.pi*np.array(phases,float))/32
            return save_best(arr)
        cert=HERE / f"certificate_{row['key']}.json"
        status,info = characters.solve(pl,allow,rooted_blocks,*spec[1:],verify,cert,replay_cert)
        if status == 'candidate with phases':
            from fractions import Fraction
            ph = list(map(Fraction,info['phases_in_turns']))
            for x,A,B,_ in rooted_blocks(pl,64):
                for a,c in itertools.combinations((0,*A),2):
                    diffs=Counter((ph[x^a^b]-ph[x^c^b])%1 for b in (0,*B))
                    assert all(diffs[v]==diffs[(v+Fraction(1,2))%1] for v in diffs)
        return status,info
    count,bits,outer,budget = spec
    c,theta = problem(pl,allow,count,bits,outer)
    with Solver(name='cadical195',bootstrap_with=c.cnf) as sat:
        sat.conf_budget(budget)
        result = sat.solve_limited()
        witness = set(sat.get_model() or []) if result else None
        info = dict(spec=spec, sat=result, vars=c.n, clauses=len(c.cnf),
                    conflicts=sat.accum_stats()['conflicts'])
    if result is False and (outer or not bits):
        return 'certified none', info
    if result and bits and not outer:
        phase = np.array([sum((v in witness)<<i for i,v in enumerate(vs)) for vs in theta])
        # Exact candidate verification using only cyclotomic integer identities.
        K = 1 << bits
        exact = True
        for x,A,B,ab in rooted_blocks(pl,64):
            for a in (0,*A):
                for b in A:
                    z = [int((phase[x^a^j] - phase[x^a^b^j])%K) for j in (0,*B)]
                    hist = Counter(z)
                    if any(hist[k] != hist[k^(K//2)] for k in set(z)):
                        exact = False
                        break
                if not exact:
                    break
            if not exact:
                break
        sym = r._sym(r.support_from_conf(geo,row['conf'],8,4)[2],8,2,2)
        arr = np.zeros(SHAPE,complex)
        arr[tuple(sym.T)] = np.exp(2j*np.pi*phase/K)/32
        info['max_err'] = save_best(arr)
        if exact:
            return 'candidate with phases', dict(info,K=K,phase=phase.tolist())
    return 'undecided', info


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument('--smoke',action='store_true')
    parser.add_argument('--probe',type=int)
    parser.add_argument('--replay',type=int)
    parser.add_argument('--seconds',type=int,default=7)
    args = parser.parse_args()
    classes = records('classes.jsonl')
    witnesses = records('spectral_witnesses.jsonl')
    geo = r.Geo(2,6,2)
    if args.smoke:
        assert len(classes) == len(witnesses) == 1579
        n = 0
        for k,row in classes.items():
            pl = geometry(geo,row)
            if w := witnesses[k]['cert']:
                replay(pl,w)
                n += 1
        log('verified Fourier certificates',n,'of',len(classes))
        k = 81134483020293
        pl = geometry(geo,classes[k])
        a = initial(pl)
        for spec in [(1,0,True,100),(1,2,False,100),(1,2,True,100)]:
            log('smoke', k,spec,trial(pl,a,spec,geo,classes[k]))
        a = backbone.solve_row(geo,classes[k],True)
        log('smoke exact circle', trial(pl,a,('circle',1,2,11),geo,classes[k]))
        return
    for path in [ROOT/'evo'/'best_state.npy', HERE.parent/'shared_best.npy']:
        if path.exists():
            save_best(np.load(path,allow_pickle=False))
    db = sqlite3.connect(HERE/'classes.sqlite')
    db.execute('CREATE TABLE IF NOT EXISTS result (key INTEGER PRIMARY KEY, status TEXT, stage INTEGER, evidence TEXT)')
    db.execute('CREATE TABLE IF NOT EXISTS attempts (key INTEGER,stage INTEGER,evidence TEXT,PRIMARY KEY(key,stage))')
    with db:
        db.executemany("INSERT OR IGNORE INTO result VALUES (?,'undecided',0,'not attempted')",[(k,) for k in classes])
    if args.probe or args.replay:
        k=args.probe or args.replay
        row=classes[k]
        pl=geometry(geo,row)
        allow=backbone.solve_row(geo,row,True)
        count=json.loads((HERE/f'certificate_{k}.json').read_text())['blocks'] if args.replay else 64
        status,info=trial(pl,allow,('circle',count,args.seconds,2),geo,row,bool(args.replay))
        log('probe',k,status,info)
        with db:
            db.execute("INSERT OR REPLACE INTO attempts VALUES (?,?,?)",(k,-1,json.dumps(info)))
            if status!='undecided':
                db.execute("UPDATE result SET status=?,evidence=? WHERE key=?",(status,json.dumps(info),k))
        return
    allow_cache = {}
    # First cover all classes, then progressively increase the CSP on survivors.
    specs = [('circle',1,18,1),('circle',64,130,2),
             ('circle',4,35,3),('circle',64,240,4),
             (1,0,True,8000),(4,0,True,12000),(1,2,False,10000),
             (16,0,True,15000),(64,0,True,22000),(4,3,True,10000),
             (64,2,False,30000),(16,3,True,20000),(64,3,True,40000),
             (64,3,False,60000),(64,4,True,80000)]
    for stage in range(len(specs)+3):
        for k, in db.execute("SELECT key FROM result WHERE status='undecided' AND stage=? ORDER BY key",(stage,)).fetchall():
            row = classes[k]
            status = 'undecided'
            try:
                pl = geometry(geo,row)
                if stage == 0:
                    w = witnesses[k]['cert']
                    info = {'spectral_witness':w}
                    if w:
                        replay(pl,w)
                        status = 'certified none'
                elif stage == 1:
                    a = backbone.solve_row(geo,row,True)
                    if isinstance(a,dict):
                        status,info = 'certified none',a
                    else:
                        allow_cache[k] = a
                        rel = global_phase.fixed(a)
                        ok,detail = global_phase.check(rel)
                        info = dict(fixed=len(rel),lattice=detail)
                        if not ok:
                            status = 'certified none'
                elif stage == 2:
                    info = local_phase.rowcheck(geo,row)
                    if info['reason'] != 'undecided':
                        status = 'certified none'
                else:
                    if k not in allow_cache:
                        allow_cache[k] = backbone.solve_row(geo,row,True)
                    status,info = trial(pl,allow_cache[k],specs[stage-3],geo,row)
            except Exception:
                info = {'error':traceback.format_exc()}
                log('ERROR',k,stage,info)
            detail = json.dumps(info)
            with db:
                db.execute("UPDATE result SET stage=?,status=?,evidence=? WHERE key=?",(stage+1,status,detail,k))
                db.execute("INSERT OR REPLACE INTO attempts VALUES (?,?,?)",(k,stage,detail))
            if stage or k%37 == 0:
                log(k,stage,status,detail[:300])
        log('end stage',stage,db.execute('SELECT status,count(*) FROM result GROUP BY status').fetchall())


if __name__ == '__main__':
    try:
        run()
    except Exception:
        log(traceback.format_exc())
        raise SystemExit(1)
