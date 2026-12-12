"""Short implication certificates; independent character-geometry check on every class."""
from collections import Counter, defaultdict, deque
import itertools as it
import json
from phase import HERE, N, ALL, ONES, bits, layout, initial, affine_constraints, r, np


def certificate(first):
    a=first.copy()
    todo=deque(i for i,s in enumerate(a) if i and s != ALL)
    queued=set(todo); edges=[]; incoming=defaultdict(list)
    while todo:
        d=todo.popleft();queued.remove(d)
        if not a[d]:
            break
        for b,s in affine_constraints(a[d]):
            mask=ONES[d] if s else ALL ^ ONES[d]
            if a[b]&mask != a[b]:
                a[b]&=mask
                incoming[b].append(len(edges));edges.append((d,b,s))
                if b not in queued:
                    queued.add(b);todo.append(b)
    else:
        return None
    needed=set()

    def cover(b,bad,lim):
        target=first[b]&bad
        opts=[i for i in incoming[b] if i<lim]
        while target:
            i=max(opts,key=lambda i:(target & ((ALL^ONES[edges[i][0]]) if edges[i][2] else ONES[edges[i][0]])).bit_count())
            v,_,s=edges[i];mask=ONES[v] if s else (ALL^ONES[v])
            assert target & ~mask
            target &= mask
            if i not in needed:
                needed.add(i)
                cover(v, (ALL^ONES[b]) if s else ONES[b],i)
    cover(d,ALL,len(edges))
    return dict(empty=d, steps=[edges[i] for i in sorted(needed)])


def geom(conf):
    """Direct parity-check kernel; no r6s2 code. Match its high-bit-first free-coordinate labels."""
    keys=[(0,)]+[(0,i) for i in range(1,64)]+sorted({tuple(sorted((0,i,j,i^j)))
                                for i,j in it.combinations(range(1,64),2)})
    cols=[c for sid in conf for c in (list(keys[sid][1:])+[0,0])[:2]]
    piv=[]; basis={}
    for i,c in enumerate(cols):
        while c and c.bit_length() in basis:
            c ^= basis[c.bit_length()]
        if c:
            basis[c.bit_length()]=c;piv.append(i)
    assert len(piv)==6
    piv_words={}
    for s in range(64):
        y=0;h=0
        for j,i in enumerate(piv):
            if s>>j&1:
                y|=1<<i;h^=cols[i]
        piv_words[h]=y
    non=[j for j in range(16) if j not in piv]
    vectors=[(1<<j)^piv_words[cols[j]] for j in reversed(non)]
    words=[0]
    for w in vectors:
        words += [x^w for x in words]
    cuts={}
    for T in it.combinations(range(8),4):
        mask=sum(3<<(2*j) for j in T)
        cuts[sum(1<<j for j in T)]=tuple(i for i,x in enumerate(words) if i and (x&~mask)==0)
    assert all(len(u)==3 for u in cuts.values())
    return cuts


def run():
    geo=r.Geo(2,6,2)
    path=HERE/'spectral_witnesses.jsonl'
    done={json.loads(l)['key'] for l in path.read_text().splitlines()} if path.exists() else set()
    tally=Counter()
    for text in (HERE/'classes.jsonl').read_text().splitlines():
        row=json.loads(text);k=row['key']
        if k in done:
            continue
        cut=layout(geo,row['conf'])
        ind=geom(row['conf'])
        assert cut==ind
        first=initial(cut); cert=certificate(first)
        if cert:
            a=initial(ind)
            for d,b,s in cert['steps']:
                assert a[d] & ((ALL^ONES[b]) if s else ONES[b])==0
                a[b]&=ONES[d] if s else (ALL ^ ONES[d])
            assert a[cert['empty']]==0
            tally[len(cert['steps'])]+=1
        with path.open('a') as f:
            f.write(json.dumps(dict(key=k, cert=cert),separators=(',',':'))+'\n')
    print('witness lengths',sorted(tally.items()),flush=True)


if __name__=='__main__':
    run()
