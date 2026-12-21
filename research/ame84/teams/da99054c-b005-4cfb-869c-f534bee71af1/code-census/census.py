"""Structured code census. All durable state lives beside this script."""
from encoded import (np, sqlite3, json, os, time, sys, itertools, logging, argparse,
                     Encoded, control, equivalent, fingerprint, combo, kernel, span,
                     dual, supports, score, atomic, PAR, WT, HERE, ROOT, C, D, BINS)
from threadpoolctl import threadpool_limits
from strategies.r5s1 import _NEAR_GRAPHS
from strategies.r1s3 import _GF


def words(s):
    a = np.zeros(1 << len(s), np.uint32)
    for i, g in enumerate(s):
        n = 1 << i
        a[n:2*n] = a[:n] ^ np.uint32(g)
    return a


def binary_graph(edges):
    s = [1 << i for i in range(16)]
    for i, j in edges:
        s[i] ^= 1 << (16+j)
        s[j] ^= 1 << (16+i)
    return s


def known_graphs():
    f = _GF(4).mul_t
    bases = []
    for edges in _NEAR_GRAPHS[4]:
        bits = []
        for (i,j),w in zip(itertools.combinations(range(8),2),edges):
            for u,v in itertools.product(range(2),repeat=2):
                a = f[w][f[1<<u][1<<v]]
                if a ^ f[a][a]:
                    bits.append((2*i+u,2*j+v))
        bases.append(binary_graph(bits))
    return bases


def cover(rows, k, rng):
    bad = np.flatnonzero(WT[supports(words(rows))] <= 4)[1:]
    checks = []
    for left in range(k,0,-1):
        if not len(bad):
            break
        # If all remaining bad words can have syndrome 1, solve it exactly.
        extra = 1 << 16
        sols = kernel([int(v)|extra for v in bad], 2*extra-1)
        affine = next((v for v in sols if v & extra), None)
        if affine is not None:
            row = affine
            for v in sols:
                if v != affine and rng.integers(2):
                    row ^= v ^ (affine if v & extra else 0)
            checks.append(row & (extra-1))
            bad = bad[:0]
            break
        if left == 1:
            return None
        candidates = rng.integers(1,65536,48)
        hit = PAR[bad[None,:] & candidates[:,None]]
        i = hit.sum(axis=1).argmax()
        checks.append(int(candidates[i]))
        bad = bad[hit[i]==0]
    ns = kernel(checks,65535)
    basis = [combo(m,rows) for m in ns]
    while len(basis) > 16-k:
        basis = drop(basis,rng)
    return basis


def drop(s,rng):
    m = int(rng.integers(1,1<<len(s)))
    p = (m & -m).bit_length()-1
    return [v ^ (s[p] if (m>>j)&1 else 0) for j,v in enumerate(s) if j!=p]


def extend(s,rng,excluded=None):
    ns = kernel([dual(v) for v in s], 0xffffffff)
    a = words(s)
    previous = set(span(excluded)) if excluded else ()
    for _ in range(40):
        v = combo(int(rng.integers(1,1<<len(ns))),ns)
        w = a ^ np.uint32(v)
        if v not in previous and np.all(WT[supports(w)] >= 5):
            return s+[v]
    return None


def run(seconds):
    logging.basicConfig(filename=HERE/"progress.log",level=logging.INFO,
                        format="%(asctime)s %(message)s")
    ref = control()
    graphs = known_graphs()
    assert all(np.sum(WT[supports(words(g))]<=4)==31 for g in graphs)
    db = sqlite3.connect(HERE/"checkpoint.sqlite")
    db.executescript("""
    create table if not exists codes(id integer primary key, h text unique,k int, method text,
       s text, quick real,v real,y blob, refined int default 0,eq int);
    create index if not exists quick_order on codes(quick,id);
    create table if not exists meta(key text primary key,val text);
    create table if not exists tie_checks(id integer primary key, v real,engine real,ref_intersection_dim int);
    """)
    def get(key,default):
        row=db.execute("select val from meta where key=?",(key,)).fetchone()
        return json.loads(row[0]) if row else default
    def put(key,val):
        db.execute("insert or replace into meta values(?,?)",(key,json.dumps(val)))
    rng = np.random.default_rng(7638206)
    if get("rng",None):
        rng.bit_generator.state=get("rng",None)
    best = get("best",1e6)
    for path in (ROOT/"evo"/"best_state.npy",HERE.parent/"shared_best.npy"):
        if path.is_file():
            state = np.load(path,allow_pickle=False).reshape(D)
            state = state/np.linalg.norm(state)
            v=score(state)
            if v<best or not (HERE/"best_state.npy").is_file():
                best=v
                atomic(HERE/"best_state.npy",state)
                put("best",best)
    db.commit()
    pool=[ref]+[json.loads(s) for s, in db.execute("select s from codes order by id")]
    tries=get("tries",0)
    walked=get("walked",0)
    graph_pairs=list(itertools.combinations(range(16),2))
    ref_words=set(span(ref))

    def report():
        nonlocal best
        for idx,raw,y,v in db.execute("""select c.id,c.s,c.y,c.v from codes c
                left join tie_checks t on c.id=t.id where abs(c.v-?)<=1e-8
                and (t.v is null or t.v!=c.v)""",(C,)).fetchall():
            s=json.loads(raw)
            state=Encoded(s).build(np.frombuffer(y,dtype=float))
            actual=score(state)
            assert abs(v-actual)<1e-9
            if actual<best:
                atomic(HERE/"best_state.npy",state)
                best=actual
                put("best",best)
            dim=len(ref_words.intersection(span(s))).bit_length()-1
            db.execute("insert or replace into tie_checks values(?,?,?,?)",(idx,v,actual,dim))
        db.commit()
        rows=list(db.execute("select k,method,v from codes"))
        detail={}
        for k in range(2,6):
            vals=[v for j,_,v in rows if j==k]
            detail[k]={"count":len(vals),"best":min(vals,default=None),
                       "histogram":np.histogram(vals,BINS)[0].tolist()}
        met=list(db.execute("select method,k,count(*) from codes group by method,k"))
        ties=list(db.execute("select id,h,k,v,eq from codes where abs(v-?)<=1e-8",(C,)))
        atomic(HERE/"summary.json",dict(attempts=tries,walk_parents_attempted=walked,
               distinct=len(rows),by_k=detail,by_method_k=met,bins=BINS,
               best_engine=best,record_ties_id_hash_k_value_equiv=ties,
               tie_audit_id_encoded_engine_reference_intersection_dimension=list(
                   db.execute("select * from tie_checks order by id")),
               reference_control={"value":C,"equivalent":True,"included_in_counts":False},
               refined=db.execute("select count(*) from codes where refined=1").fetchone()[0]))
        logging.info("attempts=%d distinct=%d engine=%.16g",tries,len(rows),best)

    def observe(v,y):
        nonlocal best
        if v<C-1e-6 or v<best or abs(v-C)<=1e-8:
            state=e.build(y)
            verified=score(state)
            assert abs(verified-v)<1e-9
            if verified<best:
                atomic(HERE/"best_state.npy",state)
                best=verified
                put("best",best)
                db.commit()
    report()
    start=last=time.monotonic()
    while time.monotonic()-start<seconds:
        n=len(pool)-1
        # Revisit the live top percentile once each ranked block is populated.
        finalist=db.execute("""select id,s,y,quick from
            (select * from codes order by quick,id limit ?) where refined=0
            order by quick limit 1""",((n+99)//100 if n>=100 else 0,)).fetchone()
        if finalist:
            idx,raw,y,q=finalist
            s=json.loads(raw)
            e=Encoded(s)
            y0=np.frombuffer(y,dtype=float)
            v,y=e.search(rng,20,True,y0,observe)
            if q<v:
                v,y=q,y0
            eq=int(equivalent(s,ref)) if abs(v-C)<=1e-8 else None
            db.execute("update codes set v=?, y=?,eq=?, refined=1 where id=?",(v,y.tobytes(),eq,idx))
        else:
            mode=tries%10
            tries+=1
            parent=pool[int(rng.integers(len(pool)))]
            if mode in (0,2,4,6,8):
                if walked<len(pool):
                    parent=pool[walked]
                    walked+=1
                method="walk"
                s=extend(drop(parent,rng),rng,parent)
            elif mode==3 and len(parent)>11:
                method="subcode"
                s=drop(parent,rng)
            elif mode==7 and len(parent)<14:
                method="supercode"
                s=extend(parent,rng)
            else:
                k=int(rng.choice([2,3,3,4,4,5]))
                if mode==9:
                    method="random_graph"
                    g=binary_graph([p for p,b in zip(graph_pairs,rng.integers(2,size=120)) if b])
                else:
                    method="F4_graph"
                    g=graphs[int(rng.integers(2))].copy()
                    if rng.integers(2):
                        method="perturbed_F4"
                        for _ in range(int(rng.integers(1,5))):
                            i,j=graph_pairs[int(rng.integers(120))]
                            g[i]^=1<<(16+j)
                            g[j]^=1<<(16+i)
                s=cover(g,k,rng)
            if s:
                h=fingerprint(s)
                if not db.execute("select 1 from codes where h=?",(h,)).fetchone():
                    e=Encoded(s)
                    v,y=e.search(rng,2,observe=observe)
                    if n<3:
                        full=score(e.build(y))
                        assert abs(v-full)<1e-9
                        logging.info("control proposal=%d encoded=%.16g engine=%.16g",tries,v,full)
                    eq=int(equivalent(s,ref)) if abs(v-C)<=1e-8 else None
                    db.execute("insert into codes(h,k,method,s,quick,v,y,eq) values(?,?,?,?,?,?,?,?)",
                               (h,16-len(s),method,json.dumps(s),v,v,y.tobytes(),eq))
                    pool.append(s)
        put("rng",rng.bit_generator.state)
        put("tries",tries)
        put("walked",walked)
        db.commit()
        if time.monotonic()-last>15:
            report()
            last=time.monotonic()
    report()
    db.close()


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--seconds",type=float,default=7140)
    try:
        with threadpool_limits(limits=1):
            run(p.parse_args().seconds)
    except Exception:
        logging.exception("structured census failed")
        raise
