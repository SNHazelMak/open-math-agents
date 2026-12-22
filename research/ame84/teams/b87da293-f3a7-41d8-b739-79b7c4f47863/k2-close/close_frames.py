"""Residual H1 period subgroups. A solver timeout or a SAT model is not a closure."""
import ctypes
import gzip
import hashlib
import json
import os
import shutil
import time
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from itertools import combinations
import support as s
import numpy as np
import pysolvers
from review_rectangles import witness

OUT = s.OUT
PREV = OUT.parents[1]/"60b1db30-7300-47e5-9b2c-e8fcac54d355"/"k2-close"
NOTES = OUT.parents[2] / "notes" / "aletheia" / "67288686-1692-47aa-b62b-bfec5ca3de72"
LEDGER = OUT / "ledger.jsonl"
CNF, TRACE, LOG = (OUT / x for x in ("input.cnf", "input.drat", "checker.log"))
TOTAL = [1, 5, 60, 1156, 23478, 0]
BUDGET = 1_200_000
DLL = ctypes.CDLL(str(OUT / "k2proof.dll"))
DLL.joint.argtypes = [ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p,ctypes.c_void_p,
                      ctypes.c_int,ctypes.c_int,ctypes.c_void_p]
DLL.prune.argtypes = [ctypes.c_void_p, ctypes.c_int] + [ctypes.c_void_p]*3
DLL.refine.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p,
                       ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
WT = s.weight.astype(np.int32)
LOW = s.words[(WT>0)&(WT<4)]
FOUR = np.array([a[WT[a] == 4] for a in s.sides], dtype=np.int32)
assert FOUR.shape == (70,81) and all(s.masks[i] ^ s.masks[69-i] == 65535 for i in range(35))
SITES = [3 << (2*i) for i in range(8)]
FIVE = np.array([s.words[(WT==5)&((s.words & ~sum(t))==0)]
                 for t in combinations(SITES,5)],dtype=np.int32)
assert FIVE.shape == (56,243)


def catalogue():
    excluded = {(d,tuple(b)) for d,b,_ in map(json.loads,(NOTES/"review_exclusions.jsonl").read_text().splitlines())}
    frames = {}
    for d in range(5):
        for i,line in enumerate((NOTES/f"unresolved{d}.jsonl").read_text().splitlines(), 1):
            b = json.loads(line)
            assert len(b) == d
            p = s.span(b).tolist()
            assert len(set(p)) == 1 << d
            if witness(p):
                excluded.remove((d,tuple(b)))
                continue
            frames[f"{d}-{i:05d}"] = b
    assert not excluded and [sum(len(b)==d for b in frames.values()) for d in range(6)] == TOTAL
    return frames


def prune(rows):
    p = s.span(rows)
    bad = np.zeros(65536,np.uint8)
    assert np.all(WT[p[1:]] >= 4)
    failure = DLL.prune(p.ctypes.data,len(p),WT.ctypes.data,FOUR.ctypes.data,bad.ctypes.data)
    if failure:
        return f"empty_rectangle_{failure}",bad,0,"initial"
    pivots = sum({1<<(x.bit_length()-1) for x in p[1:].tolist()})
    assert pivots.bit_count()==len(rows)
    passes = np.zeros(2,np.int32)
    failure = DLL.refine(p.ctypes.data,len(p),FOUR.ctypes.data,LOW.ctypes.data,len(LOW),
                         bad.ctypes.data,FIVE.ctypes.data,pivots,passes.ctypes.data)
    method = None
    if failure:
        rule,mask = divmod(failure-1,126)
        method = ("empty_domain","fifth_period","no_pair")[rule]+f"_{mask+1}"
    return method,bad,int(passes[0]),"paired" if passes[1] else "quota"


def projection(mask, p):
    """Return representatives and, for every word, its projected P-orbit ID."""
    rep = s.words & mask
    for x in p[1:]:
        np.minimum(rep, (s.words ^ x) & mask, out=rep)
    fixed = s.words[rep==s.words]
    idx = np.zeros(65536,np.int32)
    idx[fixed] = np.arange(len(fixed))
    return fixed, idx[rep]


def batches(rows, bad, legacy=False):
    p = s.span(rows)
    reps, idx = projection(65535,p)
    v = idx+1
    top = len(reps)
    yield [[1]]
    yield [[-a] for a in np.unique(v[((WT>0)&(WT<4)) | (bad!=0)]).tolist()]

    # Root partners: one per side; each complementary pair forces its diagonal.
    domains = [a[bad[a]==0] for a in FOUR]
    for a in domains:
        lits = v[a].tolist()
        enc = s.CardEnc.atmost(lits,1,top_id=top,encoding=s.EncType.seqcounter)
        top = max(top,enc.nv)
        yield [lits] + enc.clauses
    for i in range(35):
        a,b = domains[i],domains[69-i]
        yield np.column_stack((-np.repeat(v[a],len(b)), -np.tile(v[b],len(a)),
                               v[a[:,None]^b].ravel())).tolist()
    if not legacy:
        # A side has exactly one partner. Reuse its three possible letter
        # indicators across all pairs of other sites, counting sides, not cosets.
        for site in SITES:
            indicators = {}
            for m,a in zip(s.masks,domains):
                if not m&site:
                    continue
                for label in (1,2,3):
                    top += 1
                    indicators[m,label] = top
                    uses = v[a[(a&site)==label*(site//3)]].tolist()
                    yield [[-top]+uses]+[[-x,top] for x in uses]
            for j,k in combinations([u for u in SITES if u!=site],2):
                for label in (1,2,3):
                    lits = [indicators[m,label] for m in s.masks if m&site and m&j and m&k]
                    assert len(lits)==5
                    yield [lits]+[[-x,-y,-z] for x,y,z in combinations(lits,3)]
    # Rename symbols unused by P in order of first use in the root partners.
    for m in SITES:
        symbols = sorted({0,m//3,2*(m//3),m} - set((p&m).tolist()))
        if len(symbols)<2:
            continue
        seen = [[] for _ in symbols]
        for a in domains:
            if not a[0]&m:
                continue
            uses = [v[a[(a&m)==symbol]].tolist() for symbol in symbols]
            for j in range(1,len(symbols)):
                yield [[-x]+seen[j-1] for x in uses[j]]
            for j in range(len(symbols)-1):
                top += 1
                previous = seen[j]+uses[j]
                yield [[-top]+previous]+[[-x,top] for x in previous]
                seen[j] = [top]

    # Indicator for each occupied projection down to size five.  Children
    # partition a fibre; injectivity on five sites makes their sum Boolean.
    layers = {65535:v}
    for k in (7,6,5):
        current = {}
        for sites in combinations(SITES,k):
            m = sum(sites)
            t = next(t for t in SITES if not t&m)
            base,idx = projection(m,p)
            parent = idx+top+1
            top += len(base)
            current[m] = parent
            a = layers[m|t][base[:,None] | (np.arange(4)*(t//3))]
            z = parent[base]
            yield np.column_stack((-z,a)).tolist()
            for col in a.T:
                yield np.column_stack((z,-col)).tolist()
            for i,j in combinations(range(4),2):
                yield np.column_stack((-a[:,i],-a[:,j])).tolist()
        layers = current
    # Exactly two extensions of each four-tuple, counted with multiplicity.
    for m in s.masks:
        base,_ = projection(m,p)
        for t in SITES:
            if t&m:
                continue
            a = layers[m|t][base[:,None] | (np.arange(4)*(t//3))]
            for cols in combinations(range(4),3):
                yield a[:,cols].tolist()
                yield (-a[:,cols]).tolist()


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def verify(rows, bad, path):
    with CNF.open("wb") as out:
        out.write(b" "*64+b"\n")
        n = top = 0
        for batch in batches(rows,bad,legacy=path.parent==PREV):
            n += len(batch)
            for c in batch:
                top = max(top,max(map(abs,c),default=0))
                out.write((" ".join(map(str,c))+" 0\n").encode("ascii"))
        out.seek(0)
        out.write(f"p cnf {top} {n}".encode("ascii"))
    with gzip.open(path,"rb") as src, TRACE.open("wb") as dst:
        shutil.copyfileobj(src,dst)
    rc = DLL.check(*map(os.fsencode,(CNF,TRACE,LOG)))
    verified = rc == 0 and b"s VERIFIED" in LOG.read_bytes().splitlines()
    fields = dict(result="checked_UNSAT" if verified else "unchecked",
                  proof=path.name, proof_hash=digest(path), cnf_hash=digest(CNF))
    CNF.unlink()
    TRACE.unlink()
    return fields


def attempt(key,rows,bad):
    s.log(frame=key,budget=BUDGET)
    with s.Cadical195(with_proof=True) as solver:
        for batch in batches(rows,bad):
            solver.append_formula(batch)
            if time.monotonic()>=s.end:
                return dict(result="encoding_deadline")
        s.log(encoded=key,variables=solver.nof_vars(),clauses=solver.nof_clauses())
        # A single proof stream, no assumptions or model-blocking clauses.
        result = None
        while time.monotonic()<s.end:
            stats = solver.accum_stats()
            left = BUDGET-stats["conflicts"]
            if left<=0:
                break
            solver.conf_budget(min(left,2000 if s.end-time.monotonic() <= 120 else 50000))
            result = solver.solve_limited()
            s.log(frame=key,result=result,stats=solver.accum_stats())
            if result is not None:
                break
        if result is None:
            return dict(result="budget" if time.monotonic()<s.end else "deadline",
                        stats=solver.accum_stats())
        if result:
            _,idx = projection(65535,s.span(rows))
            C = s.words[np.asarray(solver.get_model())[idx]>0]
            assert len(C)==512 and np.all(WT[(C[:,None]^C)[np.triu_indices(512,1)]]>=4)
            s.log(frame=key,support=C.tolist())
            equations = s.pairs(C,2)
            if equations is None:
                return dict(result="SAT",phase="odd_intersection")
            phase = s.phases(C,2,*equations)
            return dict(result="SAT",phase=phase)
        path = OUT / f"proof-{key}-{time.time_ns()}.drat.gz"
        pysolvers.flushpr(solver.prfp)
        solver.prfile.seek(0)
        with gzip.open(path,"wb",compresslevel=1) as out:
            shutil.copyfileobj(solver.prfile,out)
    s.log(frame=key,proof=path.name)
    return verify(rows,bad,path)


def history(frames):
    latest = {}
    if LEDGER.exists():
        with LEDGER.open("rb+") as f:
            while line := f.readline():
                if not line.endswith(b"\n"):
                    f.truncate(f.tell()-len(line))
                    break
                row = json.loads(line)
                assert frames[row["frame"]]==row["basis"]
                latest[row["frame"]] = row
    return latest


def joint(rows,bad,limit):
    p = s.span(rows)
    pivots = sum({1<<(x.bit_length()-1) for x in p[1:].tolist()})
    assert pivots.bit_count()==len(rows) and not bad[0]
    nodes = np.zeros(1,np.int32)
    result = DLL.joint(p.ctypes.data,len(p),FOUR.ctypes.data,bad.ctypes.data,
                       pivots,limit,nodes.ctypes.data)
    assert result in (-1,0,1)
    return dict(joint={-1:"partial",0:"limit",1:"exhausted"}[result],
                nodes=int(nodes[0]),limit=limit)


def screen(old,limit):
    rows = old["basis"]
    reason,bad,iteration,stage = prune(rows)
    if old["result"]=="filter":
        assert (reason,iteration,stage)==(old["method"],old["iteration"],old["stage"])
        # Exercise joint propagation independently of the prior rejection.
        bad.fill(0)
        for p in s.span(rows):
            bad[LOW^p]=1
    else:
        assert not reason
    fields = joint(rows,bad,limit)
    if old["result"] in ("filter","checked_UNSAT"):
        return {**old,**fields,"inherited":True}
    if fields["joint"]=="exhausted":
        assert old["result"]!="SAT"
        return dict(method="square_six_1",stage="joint",result="filter",**fields)
    return dict(method="joint",stage="joint",result="open",**fields)


def report(latest):
    hist = Counter((len(r["basis"]),r["result"]) for r in latest.values())
    rules = [Counter() for _ in TOTAL]
    for r in latest.values():
        if r["result"] == "filter":
            rules[len(r["basis"])][r["stage"]+":"+r["method"].rsplit("_",1)[0]] += 1
    counts = {}
    for d,total in enumerate(TOTAL):
        filt,cert = hist[d,"filter"],hist[d,"checked_UNSAT"]
        counts[d] = dict(filter=filt,by_rule=rules[d],checked_UNSAT=cert,open=total-filt-cert)
    tmp = OUT/"counts.tmp"
    tmp.write_text(json.dumps(counts,indent=2))
    os.replace(tmp,OUT/"counts.json")
    s.log(summary=counts)


def run(best, stop, recheck):
    s.start,s.end,s.best = time.monotonic(),stop,best
    s.logfile = OUT/"progress.jsonl"
    for path in (s.Path("evo")/"best_state.npy",OUT.parent/"shared_best.npy"):
        if path.exists():
            s.log(source=path.name,max_err=s.score(np.load(path,allow_pickle=False)))
    frames = catalogue()
    old = {r["frame"]:r for r in map(json.loads,(PREV/"ledger.jsonl").read_text().splitlines())}
    assert frames=={k:r["basis"] for k,r in old.items()}
    s.log(previous=digest(PREV/"ledger.jsonl"),prior_results=Counter(r["result"] for r in old.values()))
    latest = history(frames)
    if recheck:
        row = latest[recheck]
        rows = frames[recheck]
        if row["method"] in ("square_six_1","joint"):
            fields=screen(old[recheck],row["limit"])
            assert all(row[k]==v for k,v in fields.items())
        elif row["result"]=="filter":
            method,_,iteration,stage = prune(rows)
            assert (method,iteration,stage)==(row["method"],row["iteration"],row["stage"])
        else:
            fields = verify(rows,prune(rows)[1],(PREV if row.get("inherited") else OUT)/row["proof"])
            assert fields["result"]=="checked_UNSAT" and all(row[k]==v for k,v in fields.items())
        s.log(rechecked=recheck)
        return

    def record(key,method,**fields):
        row = dict(frame=key,basis=frames[key],method=method,proof_hash=None,time=time.time())
        row.update(fields)
        with LEDGER.open("a",encoding="ascii") as f:
            print(json.dumps(row),file=f)
        latest[key] = row

    report(latest)
    closed = [k for k in frames if old[k]["result"] in ("filter","checked_UNSAT")]
    closed.sort(key=lambda k:old[k]["result"]!="checked_UNSAT")
    remaining = [k for k in frames if old[k]["result"] not in ("filter","checked_UNSAT")]
    assert not any(old[k]["result"]=="SAT" for k in frames)
    pending = [(k,512) for k in closed[:20]]
    pending += [(k,5000) for k in remaining if len(frames[k])<=2]
    pending += [(k,50000) for k in remaining if len(frames[k])==4]
    pending += [(k,512) for k in closed[20:]]
    pending += [(k,50000) for k in remaining if len(frames[k])==3]
    pending = [(k,b) for k,b in pending if k not in latest]

    def evaluate(pair):
        key,limit = pair
        return screen(old[key],limit)

    with ThreadPoolExecutor(max_workers=5) as pool:
        for sweep in (pending, None, None, None):
            if sweep is None:
                sweep = [(k,r["limit"]*5) for k,r in latest.items()
                         if r["result"]=="open" and r.get("joint")=="limit" and len(frames[k])>=3
                         and r["limit"]<5_000_000]
                sweep.sort(key=lambda pair:(pair[1],len(frames[pair[0]])))
            stride = 20 if sweep is pending else 5
            for offset in range(0,len(sweep),stride):
                if time.monotonic() >= stop:
                    report(latest)
                    return
                if sweep is not pending and time.monotonic() >= stop-6000:
                    break
                chunk = sweep[offset:offset+stride]
                for (key,_),fields in zip(chunk,pool.map(evaluate,chunk)):
                    record(key,**fields)
                if offset%100==0 or offset+stride>=len(sweep):
                    report(latest)
    report(latest)
    todo = [k for k,r in latest.items() if r["result"] not in ("filter","checked_UNSAT")]
    todo.sort(key=lambda k:(len(frames[k]),latest[k]["result"] in ("budget","SAT","unchecked","error"),
                            -int((WT[s.span(frames[k])]==4).sum())))
    for key in todo:
        if time.monotonic()>=stop:
            break
        rows = frames[key]
        try:
            reason,bad,_,_ = prune(rows)
            assert not reason
            outcome = attempt(key,rows,bad)
        except TimeoutError:
            outcome = dict(result="deadline")
        except Exception:
            record(key,"CaDiCaL195",result="error")
            raise
        record(key,"CaDiCaL195",**outcome)
        report(latest)
