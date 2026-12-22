"""Regenerate the solver inputs without team imports or PySAT. Check binary DRAT."""
import gzip
import hashlib
from itertools import combinations, product
import json
import shutil
import subprocess
import sys
from audit import HERE, LATE, frames, ledger, request


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def assignments(sites,letters):
    return sorted(sum(a<<(2*i) for a,i in zip(word,sites))
                  for word in product(letters, repeat=len(sites)))


def encode(cnf, generators, allowed):
    sites = tuple(range(8))
    cuts = list(combinations(sites,4))
    p = [0]
    for g in generators:
        p += [v^g for v in p]
    n = clauses = 0
    cnf.write(b' '*64+b'\n')

    def clause(*terms):
        nonlocal clauses
        clauses += 1
        cnf.write((' '.join(map(str,terms))+' 0\n').encode('ascii'))

    def allocate(s,ids=True):
        nonlocal n
        mask = sum(3<<(2*i) for i in s)
        shifts = {v&mask for v in p}
        variables = {}
        reps = []
        for a in assignments(s,range(4)):
            if a not in variables:
                reps.append(a)
                n += int(ids)
                for offset in shifts:
                    variables[a^offset] = n
        return reps,variables

    reps, v = allocate(sites)
    clause(v[0])
    for a in reps:
        assert all(allowed[a^h]==allowed[a] for h in p)
        if not allowed[a]:
            clause(-v[a])
    partners = {s:[a for a in assignments(s,range(1,4)) if allowed[a]] for s in cuts}
    for domain in partners.values():
        z = [v[a] for a in domain]
        assert z and len(set(z))==len(z)
        clause(*z)
        if len(z)==2:
            clause(-z[0],-z[1])
        elif len(z)>2:
            n += 1
            clause(-z[0],n)
            for literal in z[1:-1]:
                clause(-n,n+1)
                clause(-literal,-n)
                n += 1
                clause(-literal,n)
            clause(-z[-1],-n)
    for s in cuts:
        if 0 in s:
            opposite = tuple(i for i in sites if i not in s)
            for a,b in product(partners[s],partners[opposite]):
                clause(-v[a],-v[b],v[a|b])
    for i in sites:
        def letter(a):
            return (a>>(2*i))&3
        free = sorted(set(range(4))-{letter(a) for a in p})
        if len(free)<2:
            continue
        prefixes = {a:[] for a in free}
        for s in cuts:
            if i not in s:
                continue
            uses = {a:[v[x] for x in partners[s] if letter(x)==a] for a in free}
            for prev,a in zip(free,free[1:]):
                for literal in uses[a]:
                    clause(-literal,*prefixes[prev])
            for a in free[:-1]:
                n += 1
                terms = prefixes[a]+uses[a]
                clause(-n,*terms)
                for j in terms:
                    clause(-j,n)
                prefixes[a]=[n]

    prior = {sites:v}
    for length in (7,6,5,4):
        layer = {}
        for s in combinations(sites,length):
            bases,values = allocate(s,length!=4)
            layer[s] = values
            for i in sites:
                if i in s:
                    continue
                parent = prior[tuple(sorted(s+(i,)))]
                rows = [tuple(parent[a|(b<<(2*i))] for b in range(4)) for a in bases]
                if length==4:
                    for u,w,t in combinations(range(4),3):
                        for sign in (1,-1):
                            for r in rows:
                                clause(sign*r[u],sign*r[w],sign*r[t])
                    continue
                for a,r in zip(bases,rows):
                    clause(-values[a],*r)
                for j in range(4):
                    for a,r in zip(bases,rows):
                        clause(values[a],-r[j])
                for j,k in combinations(range(4),2):
                    for r in rows:
                        clause(-r[j],-r[k])
                break
        prior = layer
    cnf.seek(0)
    cnf.write(f'p cnf {n} {clauses}'.encode('ascii'))
    return n,clauses


def verify(row):
    k = row['frame']
    source = LATE / row['proof']
    assert source.parent==LATE and digest(source)==row['proof_hash']
    cnf, drat, bitmap = [HERE/(k+ext) for ext in ('.cnf','.drat','.bits')]
    try:
        result = subprocess.run([HERE/'audit.exe',bitmap],input=request(k,row['basis']),
                                text=True,check=True,stdout=subprocess.PIPE)
        assert result.stdout.split()[:2]==[k,'open']
        with cnf.open('wb') as f:
            n,c = encode(f,row['basis'],bitmap.read_bytes())
        assert digest(cnf)==row['cnf_hash'], (k,n,c,digest(cnf))
        with gzip.open(source,'rb') as f, drat.open('wb') as dst:
            shutil.copyfileobj(f,dst)
        out = subprocess.run([HERE/'drat-trim.exe',cnf,drat,'-i'],check=True,
                             stdout=subprocess.PIPE).stdout.splitlines()
        assert b's VERIFIED' in out
        info = [s.decode('ascii').rstrip() for s in out if b'in core' in s or s.startswith(b's ')]
        record = {field:row[field] for field in ('frame','basis','proof','proof_hash','cnf_hash')}
        record.update(variables=n,clauses=c,checker=info)
        print(k,n,c,info,flush=True)
        (HERE/(k+'.result')).write_text(json.dumps(record)+'\n',encoding='ascii')
    finally:
        for path in (cnf,drat,bitmap):
            path.unlink(missing_ok=True)


if __name__=='__main__':
    gs,_ = frames()
    rows = [r for r in ledger(LATE,24715)[0] if r['result']=='checked_UNSAT']
    assert len(rows)==11 and all(gs[r['frame']]==r['basis'] for r in rows)
    assert digest(LATE/'drat-trim.c')=='199a4927613b25bd2e9a730f7fa3ac255510308b0ee722af191481c360e1cbaa'
    if sys.argv[1:]!=['collect']:
        for r in rows:
            if len(sys.argv)==1 or r['frame'] in sys.argv[1:]:
                verify(r)
    if len(sys.argv)==1 or sys.argv[1:]==['collect']:
        files = [HERE/(r['frame']+'.result') for r in rows]
        records = [json.loads(path.read_text()) for path in files]
        for r,t in zip(rows,records):
            t['checker'] = [s.rstrip() for s in t['checker']]
            assert 's VERIFIED' in t['checker'] and all(t[x]==r[x] for x in ('frame','proof_hash','cnf_hash'))
        (HERE/'proofs.jsonl').write_text(''.join(json.dumps(t)+'\n' for t in records),encoding='ascii',newline='\n')
        for path in files:
            path.unlink()
        print('Verified',len(records),'certificates')
