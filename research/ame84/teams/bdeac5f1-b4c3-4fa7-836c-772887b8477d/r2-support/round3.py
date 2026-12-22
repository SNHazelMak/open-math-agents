import gzip
import time
import numpy as np
import search as s
import check
import frames


def prune(rows):
    """Root arc consistency: no translated period coset may overfill a side."""
    period = s.span(rows)
    occupied = (period[1:,None] & ~np.asarray(s.masks))==0
    assert (occupied.sum(axis=0)<=1).all()
    bad = (s.weight>0)&(s.weight<3)
    for idx in np.flatnonzero(occupied.any(axis=0)):
        bad[s.sides[idx]] = True
    bad[period] = False
    for x in rows:
        bad |= bad[s.words^x]
    domains = [side[~bad[side] & (side!=0)] for side in s.sides]
    for i in range(35):
        x,y = domains[i],domains[69-i]
        if not x.size or not y.size:
            return "empty_side"
        if not np.all(bad[x[0]^y]):
            continue
        if np.all(bad[x[:,None]^y]):
            return "no_rectangle"
    for w in period[s.weight[period]==3]:
        m = ((w | (w>>1)) & 0x5555)*3
        if not np.any((s.words&m==0)&(s.weight==3)&~bad):
            return "no_disjoint"
    return None


def dual(rows):
    perp = s.words[s.syndrome(rows)==0]
    piv = {}
    for x in perp.tolist()[1:]:
        piv.setdefault(x.bit_length(),x)
    assert len(piv)==16-len(rows)
    return list(piv.values())


def extra(syn,n):
    # Every pair of selected cosets must be separated, not just at zero.
    for z in np.unique(syn[(s.weight>0)&(s.weight<=2)]).tolist():
        yield from ([-x-1,-(x^z)-1] for x in range(n) if x < (x^z))
    # Every root partner has a whole complementary rectangle.
    groups = {}
    for m,side in zip(s.masks,s.sides):
        groups[m] = set(syn[side[s.weight[side]>=3]].tolist())-{0}
    for m in s.masks[:35]:
        for x in sorted(groups[m]):
            for y in sorted(groups[m^65535]):
                yield [-x-1,-y-1,(x^y)+1]
    # A triple match needs another, disjoint triple match at this root.
    masks = (s.words | (s.words >> 1)) & 0x5555
    triples = {m:set(syn[masks==m].tolist()) for m in np.unique(masks[s.weight==3]).tolist()}
    for m,values in triples.items():
        other = sorted(set.union(*(v for t,v in triples.items() if not t&m)))
        for x in sorted(values):
            yield [-x-1]+[y+1 for y in other]


class Sink:
    def __init__(self, solver=None, stream=None):
        self.solver, self.stream = solver,stream
        self.top = self.size = 0

    def extend(self, clauses):
        if self.solver is not None:
            self.solver.append_formula(clauses)
        else:
            for c in clauses:
                self.top = max(self.top,max(map(abs,c),default=0))
                self.size += 1
                self.stream.write(" ".join(map(str,c))+" 0\n")


def encode(checks,syn,sink):
    s.sat(checks,2,replay=sink)
    if time.monotonic()>=s.end:
        raise TimeoutError
    sink.extend(extra(syn,1 << len(checks)))


def attempt(rows):
    checks = dual(rows)
    syn = s.syndrome(checks)
    s.log(period=rows,checks=checks,conflict_budget=1000000)
    with s.Cadical195(with_proof=True) as solver:
        encode(checks,syn,Sink(solver))
        solver.conf_budget(1000000)
        if s.end-s.start <= 61:
            solver.dec_budget(300)
        result = solver.solve_limited()
        s.log(result=result,stats=solver.accum_stats(),period=rows)
        if result is None:
            return "timeout"
        if result:
            C = s.words[np.array(solver.get_model())[syn]>0]
            assert len(C)==512
            s.log(period=rows,support=C.tolist())
            s.test(C,2,"sat")
            return "SAT"
        proof = s.OUT/f"proof-{time.time_ns()}.drat.gz"
        with gzip.open(proof,"wt",encoding="ascii",compresslevel=1) as f:
            for line in solver.get_proof():
                print(line,file=f)
    s.log(proof=proof.name,period=rows)
    if (s.OUT/"checker.dll").exists():
        with (s.OUT/"input.cnf").open("w",encoding="ascii") as f:
            f.write(" "*64+"\n")
            sink = Sink(stream=f)
            encode(checks,syn,sink)
            f.seek(0)
            f.write(f"p cnf {sink.top} {sink.size}")
        status = check.native(s,proof)
    else:
        from pysat.formula import CNF
        formula = CNF()
        encode(checks,syn,formula)
        status,_ = check.verify(formula.clauses,proof,s.end)
    s.log(checked=status,period=rows,proof=proof.name)
    return "checked_UNSAT" if status=="verified" else "unchecked"


def run(seed,threshold,stop):
    s.start = time.monotonic()
    s.end = stop
    s.logfile = s.OUT/"progress.jsonl"
    s.best = threshold
    s.counts.clear()
    s.score(np.load("evo/best_state.npy",allow_pickle=False))
    shared = s.OUT.parent/"shared_best.npy"
    if shared.exists():
        s.score(np.load(shared,allow_pickle=False))
    s.log(historical=check.historical(s))
    db = frames.build(s,time.monotonic()+min(1800,(stop-time.monotonic())*.38))
    frames.report(s,db)
    try:
        db.execute("CREATE INDEX IF NOT EXISTS queue ON frame(status,d DESC,priority DESC,basis)")
        while time.monotonic()<stop:
            row = db.execute("SELECT d,basis FROM frame WHERE status='unknown' ORDER BY d DESC,priority DESC,basis LIMIT 1").fetchone()
            if row is None:
                break
            d,basis = row
            rows = list(map(int,basis.split(","))) if basis else []
            status = prune(rows) or attempt(rows)
            db.execute("UPDATE frame SET status=? WHERE d=? AND basis=?",(status,d,basis))
            db.commit()
            s.log(d=d,basis=basis,status=status)
    except TimeoutError:
        s.log(deadline=True)
    finally:
        frames.report(s,db)
        db.close()
