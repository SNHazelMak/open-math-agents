"""Residual H1 period subgroups. A solver timeout or a SAT model is not a closure."""
import ctypes
import gzip
import hashlib
import json
import os
import shutil
import time
from itertools import combinations, permutations
import support as s
import numpy as np
import pysolvers

OUT = s.OUT
BUDGET = 10_000_000
FRAMES = {"0-00001": [], "1-00001": [21845], "1-00002": [5461],
          "2-00001": [21845,43690], "2-00002": [21845,10922],
          "2-00003": [5461,10922], "2-00005": [5461,19114],
          "2-00011": [17749,21162]}
LEDGER = OUT / "ledger.jsonl"
CNF, TRACE, LOG = (OUT / x for x in ("input.cnf", "input.drat", "checker.log"))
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


def batches(rows, bad, strengthen=False):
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
    letters = {}
    for site in SITES:
        for m,a in zip(s.masks,domains):
            if not m&site:
                continue
            for label in (1,2,3):
                top += 1
                letters[m,site,label] = top
                uses = v[a[(a&site)==label*(site//3)]].tolist()
                yield [[-top]+uses]+[[-x,top] for x in uses]
        for j,k in combinations([u for u in SITES if u!=site],2):
            for label in (1,2,3):
                lits = [letters[m,site,label] for m in s.masks if m&site and m&j and m&k]
                assert len(lits)==5
                yield [lits]+[[-x,-y,-z] for x,y,z in combinations(lits,3)]
    def symbols(m,site):
        return [letters[m,site,a] for a in (1,2,3)]

    # No two root diagonals coincide. Witness a site with distinct letters.
    for m,n in combinations(s.masks[:35],2):
        different = []
        clauses = []
        for site in SITES:
            top += 1
            different.append(top)
            x = symbols(m if m&site else m^65535,site)
            y = symbols(n if n&site else n^65535,site)
            clauses += [[-top,-a,-b] for a,b in zip(x,y)]
        yield clauses+[different]

    # In every root five-fibre exactly one site omits one nonzero letter
    # among its four nonzero partner entries. At that site both full-weight
    # words take the missing value. At other sites they differ.
    specials = {site:[] for site in SITES}
    for sites,full in zip(combinations(SITES,5),FIVE):
        missing = []
        clauses = []
        for site in sites:
            here = []
            for label in (1,2,3):
                top += 1
                here.append(top)
                missing.append(top)
                uses = [letters[sum(sites)-t,site,label] for t in sites if t!=site]
                clauses += [[top]+uses]+[[-top,-x] for x in uses]
                clauses += [[-a,-b,-c] for a,b,c in combinations(uses,3)]
                for x in v[full[(full&site)!=label*(site//3)]].tolist():
                    clauses.append([-top,-x])
            top += 1
            specials[site].append(top)
            clauses += [[-top]+here]+[[-x,top] for x in here]
        yield clauses+[missing]+[[-a,-b] for a,b in combinations(missing,2)]
        enc = s.CardEnc.equals(v[full].tolist(),2,top_id=top,encoding=s.EncType.seqcounter)
        top = max(top,enc.nv)
        yield enc.clauses
        if strengthen:
            # The induced graph of distance-five edges on the five partners
            # is P5 or C4 plus an isolated vertex. Encode its edge table.
            clauses = []
            edges = {}
            for i,j in combinations(sites,2):
                top += 1
                edges[i,j] = edges[j,i] = top
                matches = []
                for t in sites:
                    if t in (i,j):
                        continue
                    top += 1
                    matches.append(top)
                    for x,y in zip(symbols(sum(sites)-i,t),symbols(sum(sites)-j,t)):
                        clauses += [[-x,-y,top],[-top,-x,y],[-top,-y,x]]
                one = [edges[i,j]]+matches
                clauses += [one]+[[-x,-y] for x,y in combinations(one,2)]
            patterns = []
            pairs = list(combinations(sites,2))
            for four in combinations(pairs,4):
                degree = [sum(t in pair for pair in four) for t in sites]
                if max(degree)>2 or any({(a,b),(a,c),(b,c)}.issubset(four)
                                        for a,b,c in combinations(sites,3)):
                    continue
                top += 1
                patterns.append(top)
                clauses.extend([-top, edges[e] if e in four else -edges[e]] for e in pairs)
            assert len(patterns)==75
            yield clauses+[patterns]
    for lits in specials.values():
        assert len(lits)==35
        enc = s.CardEnc.equals(lits,7,top_id=top,encoding=s.EncType.seqcounter)
        top = max(top,enc.nv)
        yield enc.clauses

    # Compare prefixes with site swaps and global alphabet automorphisms.
    order = [(m,t) for m in s.masks for t in SITES if m&t]
    transformations = []
    for i,j in combinations(range(8),2):
        if all((x>>(2*i))%4==(x>>(2*j))%4 for x in rows):
            transformations.append((SITES[i],SITES[j],(1,2,3)))
    for perm in permutations((1,2,3)):
        lut = (0,)+perm
        if perm!=(1,2,3) and all(sum(lut[(x>>(2*i))%4]<<(2*i) for i in range(8)) in p for x in rows):
            transformations.append((0,0,perm))
    for i,j,perm in transformations:
        equal = 1
        clauses = []
        for m,t in order[:80]:
            n = m^(i|j) if bool(m&i)!=bool(m&j) else m
            u = j if t==i else i if t==j else t
            x = symbols(m,t)
            y = [letters[n,u,l] for l in perm]
            if x==y:
                continue
            top += 1
            clauses += [[-equal,-x[b],-y[a]] for a,b in combinations(range(3),2)]
            clauses += [[-equal,-a,-b,top] for a,b in zip(x,y)]
            equal = top
        if clauses:
            yield clauses
    # Rename symbols unused by P in order of first use in the root partners.
    for m in SITES:
        unused = sorted({0,m//3,2*(m//3),m} - set((p&m).tolist()))
        if len(unused)<2:
            continue
        seen = [[] for _ in unused]
        for a in domains:
            if not a[0]&m:
                continue
            uses = [v[a[(a&m)==symbol]].tolist() for symbol in unused]
            for j in range(1,len(unused)):
                yield [[-x]+seen[j-1] for x in uses[j]]
            for j in range(len(unused)-1):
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
        if k==6:
            six = current
    # For an absent six-tuple exactly 2 or 3 of its five-faces are occupied.
    for m,parent in six.items():
        base,_ = projection(m,p)
        faces = [layers[m^t][base] for t in SITES if m&t]
        for cols in combinations(faces,5):
            yield np.column_stack(cols).tolist()
        for cols in combinations(faces,4):
            yield np.column_stack([parent[base]]+[-a for a in cols]).tolist()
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

    # If edge (a,b) occurs, the other row at b must be a + delta[a].
    # Period translations leave delta invariant. One orientation suffices.
    live = reps[bad[reps]==0]
    for m in s.masks[:35]:
        base,idx = projection(m,p)
        n = m^65535
        for t in SITES:
            if not m&t:
                continue
            choices = top+1+3*np.arange(len(base))[:,None]+np.arange(3)
            top += 3*len(base)
            yield choices.tolist()
            for a,b in combinations(choices.T,2):
                yield np.column_stack((-a,-b)).tolist()
            for label,delta in enumerate(choices.T,1):
                other = layers[n|t][(live^(label*(t//3)))&(n|t)]
                yield np.column_stack((-v[live],-delta[idx[live]],other)).tolist()


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def verify(rows, bad, path, key, dry=False):
    strengthen = key in ORDER
    with CNF.open("wb") as out:
        out.write(b" "*64+b"\n")
        n = top = 0
        for batch in batches(rows,bad,strengthen):
            n += len(batch)
            for c in batch:
                top = max(top,max(map(abs,c),default=0))
                out.write((" ".join(map(str,c))+" 0\n").encode("ascii"))
            if dry and time.monotonic() >= s.end:
                s.log(frame=key,dry_partial_clauses=n)
                return
        out.seek(0)
        out.write(f"p cnf {top} {n}".encode("ascii"))
    hashes = dict(proof=path.name, proof_hash=digest(path), cnf_hash=digest(CNF))
    s.log(frame=key,clauses=n,variables=top,**hashes)
    if key=="0-00001":
        assert hashes["cnf_hash"]=="cdd718f9d4451a579ec5a88a39ca44d286201a109c50b43d8e5a728844256077"
        assert hashes["proof_hash"]=="90b8829e08f515cb67d75dee2669374e0f74a4177378060642e43ee19b24baf2"
    if dry:
        CNF.unlink()
        return
    with gzip.open(path,"rb") as src, TRACE.open("wb") as dst:
        shutil.copyfileobj(src,dst)
    s.log(frame=key,stage="drat-trim -i")
    rc = DLL.check(*map(os.fsencode,(CNF,TRACE,LOG)))
    verified = rc == 0 and b"s VERIFIED" in LOG.read_bytes().splitlines()
    os.replace(LOG,OUT/f"checker-{key}.log")
    fields = dict(result="checked_UNSAT" if verified else "open",
                  reason="drat_verified" if verified else "unchecked",
                  rc=rc,**hashes)
    CNF.unlink()
    TRACE.unlink()
    return fields


def attempt(key,rows,bad,deadline,budget,record,options):
    s.log(frame=key,budget=budget,options=options)
    with s.Cadical195(with_proof=True) as solver:
        solver.configure(options)
        for batch in batches(rows,bad,True):
            solver.append_formula(batch)
            if time.monotonic()>=deadline:
                return dict(result="open",reason="encoding_deadline",conflicts=0)
        s.log(encoded=key,variables=solver.nof_vars(),clauses=solver.nof_clauses())
        # A single proof stream, no assumptions or model-blocking clauses.
        result = None
        while time.monotonic()<deadline:
            stats = solver.accum_stats()
            left = budget-stats["conflicts"]
            if left<=0:
                break
            solver.conf_budget(min(left,500 if deadline-time.monotonic() <= 60 else 10000))
            result = solver.solve_limited()
            s.log(frame=key,result=result,stats=solver.accum_stats())
            if record and result is None:
                record(key,result="open",reason="running",budget=budget,options=options,
                       conflicts=solver.accum_stats()["conflicts"])
            if result is not None:
                break
        conflicts = solver.accum_stats()["conflicts"]
        if result is None:
            return dict(result="open",reason="budget" if conflicts>=budget else "deadline",
                        conflicts=conflicts)
        if result:
            _,idx = projection(65535,s.span(rows))
            C = s.words[np.asarray(solver.get_model())[idx]>0]
            assert len(C)==512 and np.all(WT[(C[:,None]^C)[np.triu_indices(512,1)]]>=4)
            s.log(frame=key,support=C.tolist())
            if record:
                record(key,result="open",reason="SAT",phase="pending",conflicts=conflicts)
            equations = s.pairs(C,2)
            if equations is None:
                return dict(result="open",reason="SAT",phase="odd_intersection",conflicts=conflicts)
            try:
                phase = s.phases(C,2,*equations)
            except SystemExit as hit:
                if hit.code==0 and record:
                    record(key,result="SAT",reason="HIT",phase="verified",conflicts=conflicts,
                           max_err=s.best)
                raise
            return dict(result="open",reason="SAT",phase=phase,conflicts=conflicts)
        path = OUT / f"proof-{key}-{time.time_ns()}.drat.gz"
        pysolvers.flushpr(solver.prfp)
        solver.prfile.seek(0)
        with gzip.open(path,"wb",compresslevel=1) as out:
            shutil.copyfileobj(solver.prfile,out)
    s.log(frame=key,proof=path.name,conflicts=conflicts)
    if record:
        record(key,result="open",reason="proof_pending",proof=path.name,conflicts=conflicts)
    return dict(verify(rows,bad,path,key),conflicts=conflicts)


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


ORDER = ["2-00001","2-00002","2-00011","2-00005","1-00002"]
ORIGINAL = OUT.parents[1]/"eac9d50a-ca2e-46cc-8cc7-a0aea05ea898"/"k2-eight"

def run(best,stop,recheck,dry):
    s.start,s.end,s.best = time.monotonic(),stop,best
    s.logfile = OUT/"progress.jsonl"
    latest = history(FRAMES)
    for path in (s.Path("evo")/"best_state.npy",OUT.parent/"shared_best.npy"):
        if path.exists():
            s.log(source=path.name,max_err=s.score(np.load(path,allow_pickle=False)))

    def record(key,**fields):
        row = dict(frame=key,basis=FRAMES[key],time=time.time(),**fields)
        with LEDGER.open("a",encoding="ascii") as f:
            print(json.dumps(row),file=f)
        latest[key] = row
        tmp = OUT/"status.tmp"
        tmp.write_text(json.dumps(latest,indent=2))
        os.replace(tmp,OUT/"status.json")
        s.log(**row)

    previous = json.loads((ORIGINAL/"status.json").read_text())
    for key,row in previous.items():
        assert row["basis"]==FRAMES[key]
        if key not in latest:
            if key=="0-00001":
                record(key,result="open",reason="proof_pending",conflicts=308772,
                       proof="proof-0-00001-1797988269306675600.drat.gz")
            elif key in ORDER:
                record(key,result="open",reason="queued",prior_conflicts=row["conflicts"])
            else:
                assert row["result"]=="checked_UNSAT"
                record(key,source=str(ORIGINAL.name),**{k:v for k,v in row.items()
                                                       if k not in ("frame","basis","time")})

    def domain(key):
        reason,bad,_,_ = prune(FRAMES[key])
        assert not reason
        return bad

    if dry:
        # Never start an uninterruptible multi-minute checker on a short smoke run.
        key = "0-00001"
        verify([],domain(key),OUT/latest[key]["proof"],key,dry=True)
        CNF.unlink(missing_ok=True)
        if time.monotonic()<stop:
            k = ORDER[0]
            s.log(dry=attempt(k,FRAMES[k],domain(k),stop,BUDGET,None,{}))
        return

    for key in ([recheck] if recheck else ["0-00001"]+ORDER):
        old = latest[key]
        if recheck or old["reason"]=="proof_pending":
            path = (ORIGINAL if "source" in old else OUT)/old["proof"]
            check = verify(FRAMES[key],domain(key),path,key)
            if recheck:
                assert check["result"]=="checked_UNSAT"
                for k in ("cnf_hash","proof_hash"):
                    assert old.get(k,check[k])==check[k]
                s.log(rechecked=key)
            record(key,conflicts=old["conflicts"],**check,
                   **({"source":str(ORIGINAL.name)} if "source" in old else {}))

    if recheck:
        return
    todo = [k for k in ORDER if latest[k]["reason"] in ("queued","running")]
    for options in ({},{"stable":0,"seed":73}):
        for i,key in enumerate(todo):
            now = time.monotonic()
            # Keep a checker reserve for the last proof; earlier replays
            # are charged to the pool before dividing the remaining time.
            share = (stop-now-600)/(len(todo)-i)
            if share<=0:
                return
            outcome = attempt(key,FRAMES[key],domain(key),now+min(2440,share),
                              BUDGET,record,options)
            record(key,method="CaDiCaL195",budget=BUDGET,options=options,**outcome)
        todo = [k for k in ORDER if latest[k]["reason"] in ("deadline","budget")]


