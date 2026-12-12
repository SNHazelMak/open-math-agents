"""Rebuild all class decisions; extract small Boolean obstructions for circle leaves."""
import argparse
import gzip
import hashlib
import json
import os
import sys
import time
import traceback

import components
import solve
from solve import HERE, ROOT, backbone, characters, geometry, global_phase, local_phase, np, r
from pysat.solvers import Solver

CIRCLE = (81188303121625, 81189031227575, 81134483020293)
COMMAND = r'& $p -B "$d\audit_s3.py"'


def log(*args):
    with (HERE/'session3.log').open('a', encoding='utf8') as f:
        print(time.strftime('%Y-%m-%d %H:%M:%S'), *args, file=f)


def note(kind, text):
    line = f'* **{kind}:** {text} Reproduce: `{COMMAND}`.'
    path = HERE/'notebook.md'
    if line not in path.read_text(encoding='utf8'):
        with path.open('a', encoding='utf8') as f:
            print('\n'+line, file=f)


def save_cnf(key, count, clauses):
    payload = (f'p cnf {count} {len(clauses)}\n' +
               ''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode('ascii')
    dst = HERE/f's3_{key}.cnf.gz'
    tmp = dst.with_suffix('.partial')
    tmp.write_bytes(gzip.compress(payload, mtime=0))
    os.replace(tmp,dst)
    return hashlib.sha256(payload).hexdigest()


def extract(key, cnf, axes, cores, locations):
    groups = [tuple(v for v,_ in group) for group in axes]
    wanted = set(groups)
    base = [c for c in cnf if tuple(c) not in wanted]
    assert len(base) + len(groups) == len(cnf)
    base.extend([[-w for w in core] for core in cores])
    n = max(abs(v) for c in cnf for v in c)
    selectors = list(range(n+1,n+1+len(groups)))
    guards = [[-s,*g] for s,g in zip(selectors,groups)]
    with Solver(name='glucose4',bootstrap_with=base+guards) as solver:
        assert not solver.solve(assumptions=selectors)
        active = sorted(solver.get_core() or [])
        for s in active.copy():
            trial = [v for v in active if v!=s]
            if not solver.solve(assumptions=trial):
                active = trial
        indices = [s-n-1 for s in active]
    # Regenerate the actual unguarded subformula in a second backend.
    # SAT on deletion is only a fact about the relaxation, not phase feasibility.
    formula = base + [groups[i] for i in indices]
    with Solver(name='cadical195',bootstrap_with=formula) as check:
        assert check.solve() is False
    with Solver(name='minisat22',bootstrap_with=base+guards) as check:
        for s in active:
            assert check.solve(assumptions=[v for v in active if v!=s])
    return dict(block_indices=indices,representative_faces=[locations[i] for i in indices],
                available=len(groups), clauses=len(formula),dimacs_sha256=save_cnf(key,n,formula))


def circle(geo,row,pl,allow):
    key = row['key']
    cert = HERE/f'certificate_{key}.json'
    count = json.loads(cert.read_text())['blocks']
    return characters.solve(pl,allow,solve.rooted_blocks,count,20,2,None,cert,True,
                            lambda *args:extract(key,*args))


def decide(geo,row,witness):
    pl = geometry(geo,row)
    if witness:
        solve.replay(pl,witness)
        return 'certified none',dict(method='Fourier',witness=witness)
    a = backbone.solve_row(geo,row,True)
    if isinstance(a,dict):
        assert a['reason'] in ('spectrum','block','root_sat')
        return 'certified none',dict(method='root pairing',**a)
    rel = global_phase.fixed(a)
    ok,e = global_phase.check(rel)
    if not ok:
        return 'certified none',dict(method='signed lattice',fixed=len(rel),pivot=e)
    if row['key'] in CIRCLE:
        return circle(geo,row,pl,a)
    if row['key'] == components.KEY:
        return 'undecided',dict(method='needs determinant shadows')
    e = local_phase.rowcheck(geo,row)
    assert e['reason'] in ('spectrum','no_block_template','global_lattice','undecided')
    return ('undecided' if e['reason']=='undecided' else 'certified none'),e


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required for exact replay')
    ap = argparse.ArgumentParser()
    ap.add_argument('--smoke',action='store_true')
    args = ap.parse_args()
    rows = solve.records('classes.jsonl')
    ws = solve.records('spectral_witnesses.jsonl')
    assert rows.keys()==ws.keys() and len(rows)==1579
    geo = r.Geo(2,6,2)
    if args.smoke:
        for k in (next(k for k in rows if ws[k]['cert']),CIRCLE[0],CIRCLE[1]):
            status,detail = decide(geo,rows[k],ws[k]['cert'])
            assert status=='certified none'
            log('smoke',k,status,detail.get('block_indices'))
        return
    db = components.open_db(HERE/'s3.sqlite')
    with db:
        db.execute('create table if not exists result(key integer primary key,status text,stage integer,evidence text)')
        db.executemany("insert or ignore into result values (?,'undecided',0,'not attempted')",[(k,) for k in rows])
    assert {k for k, in db.execute('select key from result')} == set(rows)
    for path in (ROOT/'evo'/'best_state.npy', HERE.parent/'shared_best.npy'):
        if path.exists():
            score=solve.save_best(np.load(path,allow_pickle=False))
            log('warm transfer only',path,score)
    for k, in db.execute("select key from result where stage=0 order by key").fetchall():
        try:
            status,e = decide(geo,rows[k],ws[k]['cert'])
        except Exception:
            status,e='undecided',dict(error=traceback.format_exc())
            log('error',k,e)
        with db:
            db.execute('update result set stage=?,status=?,evidence=? where key=?',
                       (int('error' not in e),status,json.dumps(e),k))
        if 'block_indices' in e:
            note('Verified (exact)',f"Class {k}: {len(e['block_indices'])} of {e['available']} distinct block disjunctions suffice after imposing the global lattice and verified theory lemmas. Each deletion is SAT in the Boolean relaxation; the full subformula is UNSAT. DIMACS file: `s3_{k}.cnf.gz`.")
        if not ws[k]['cert'] or k%41==0:
            log(k,status,e.get('reason') or e.get('method') or e.get('block_indices'))
    components.log=log
    components.finding=lambda text: log('determinant replay',text)
    components.main(connection=db)
    tally = dict(db.execute('select status,count(*) from result group by status'))
    log('complete',tally)
    note('Verified (exact replay)',f'S3 per-class checkpoint counts on the supplied census: {tally}. This does not classify states outside these supports.')
    db.close()


if __name__=='__main__':
    try:
        main()
    except Exception:
        log(traceback.format_exc())
        sys.exit(1)
