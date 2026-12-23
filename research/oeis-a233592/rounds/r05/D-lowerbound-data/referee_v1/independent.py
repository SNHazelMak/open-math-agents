"""From referee_v1: py -X utf8 -B independent.py [length ...]. Standard library only."""
from collections import Counter
from csv import reader
from functools import lru_cache
from itertools import combinations_with_replacement
import json
from math import gcd, isqrt, prod
from pathlib import Path
import sys

root = Path(__file__).resolve().parent.parent
boxes = dict(enumerate(((100,300), (30,300), (20,200), (12,200), (9,150),
                        (7,120), (6,100), (5,100), (4,100)),4))

# Each power of a positive unit of norm 1 and trace v has trace T_h(v).
bound = 10**10
index = {}
for v in range(3, isqrt(bound+2)+1):
    old, x, h = v, v*v-2, 2
    while x <= bound:
        index[x] = max(h, index.get(x,1))
        old, x, h = x, v*x-old, h+1

primes = []
for p in range(2, isqrt(bound)+1):
    for d in primes:
        if d*d > p:
            primes.append(p)
            break
        if p%d == 0:
            break
    else:
        primes.append(p)

@lru_cache(maxsize=200000)
def factors(n):
    assert 1 <= n <= bound
    out = []
    for p in primes:
        if p*p > n:
            break
        while not n%p:
            out.append(p)
            n //= p
    if n>1:
        out.append(n)
    return tuple(out)

def word_stream(m,n,L):
    for head in combinations_with_replacement(range(1,m+1), L-2):
        a,b,c,d = 1,1,1,0
        for e in head:
            a,b,c,d = a*e+b,a*e,c*e+d,c*e
        for e in range(head[-1],n+1):
            A,B,C,D = a*e+b,a*e,c*e+d,c*e
            det = abs(A*D-B*C)
            t,r = divmod(2*B*D,det)
            if r or t<e:
                continue
            x,r = divmod(A*D+B*C,det)
            q = x-1
            if r or t>=q:
                continue
            assert q*((A*D+B*C)*t+2*B*D)==2*A*C*t*t
            yield head+(e,t),q,A,B,C,D,det

def audit(L):
    m,n = boxes[L]
    raw = json.loads((root/f'data-{L}.json').read_bytes())['lengths'][str(L)]
    assert raw['box'] == [m,n]
    stats, freq, pairs, hist, gaps = Counter(), Counter(), Counter(), Counter(), Counter()
    exemplars = {}
    for entry, branch in zip(raw['records'], word_stream(m,n,L), strict=True):
        digits,q,A,B,C,D,det = branch
        t = digits[-1]
        assert tuple(entry['digits']) == digits and entry['q'] == q
        assert q+4 <= bound
        u = prod(p for p,v in Counter(factors(q)+factors(q+4)).items() if v%2)
        assert u == entry['u'] > 1
        assert (q+2)**2-u*isqrt(q*(q+4)//u)**2 == 4
        a,j = entry['a_min'],entry['j']
        b1 = digits[0]
        assert b1 == entry['b1'] and a > b1 and j > 0 and gcd(a,j)==1
        assert a*a*A*(A*t+2*B) == j*j*u*C*(C*t+2*D)
        assert j*j*u > a*a+2*a
        gap = a-b1
        assert gap == entry['a_minus_b1']
        H,M = (j,B) if L%2 else (a,D)
        z,r = divmod(H*det,M)
        f = H-z
        assert r==0 and z>0 and f>0 and (H,z,f)==(entry['H'],entry['z'],entry['f'])
        assert (z*(q+2))%(2*H)==0
        # For these records the primes of H are small or appear in ABCD.
        divisors = set(factors(A)+factors(B)+factors(C)+factors(D))
        left = H
        bu = 1
        for p in divisors:
            if left%p:
                continue
            bad = p!=2 and pow(-u,(p-1)//2,p)!=1
            while left%p==0:
                left //= p
                if bad:
                    bu *= p
        for p in factors(left):
            if p!=2 and pow(-u,(p-1)//2,p)!=1:
                bu *= p
        assert bu == entry['B_u'] and f%bu==0
        pi = index.get(q+2,1) if L%2 else None
        assert pi == entry['pell_index']
        if L%2:
            pairs[u,pi]+=1
            hist[pi]+=1
        weak = L//2-1
        mult,lim = (u,L-2) if L%2 else (1,L-3)
        assert f>=weak and f*f*mult>=lim*lim
        stats['not_forced'] += weak*weak*mult<lim*lim
        assert len(set(digits))==entry['distinct_digits']
        for kind,fail in [('distinct',f<len(set(digits))),('inner',f<len(set(digits[:-1])))]:
            if fail:
                stats[kind]+=1
                for key,w in [('lex',(digits,q,f)),('q',(q,digits,f))]:
                    k = kind+'_'+key
                    if k not in exemplars or w<exemplars[k]:
                        exemplars[k]=w
        rec = q,digits,H,z,f,a,j,u,pi,bu
        for kind,metric in [('min_f',f),('min_gap',gap)]:
            if kind not in exemplars or (metric,rec)<exemplars[kind]:
                exemplars[kind]=(metric,rec)
        stats['count']+=1
        freq[f]+=1
        gaps[gap]+=1
    assert {str(k):v for k,v in freq.items()}==raw['summary']['f_histogram']
    print(L,dict(stats),'min f / n',min(freq),freq[min(freq)],'min gap / n',min(gaps),gaps[min(gaps)])
    print(exemplars)
    if L%2:
        with (root/f'odd-pell-pairs-L{L}.csv').open(newline='') as fh:
            rows = reader(fh)
            assert next(rows)==['u','pell_index','count']
            for ((u,i),count),row in zip(sorted(pairs.items()),rows,strict=True):
                assert tuple(map(int,row))==(u,i,count)
        print('u, pairs, indices:',len({u for u,i in pairs}),len(pairs),sorted(hist.items()))
    return stats['count']

if __name__=="__main__":
    lengths = list(map(int,sys.argv[1:])) or list(boxes)
    print('total',sum(map(audit,lengths)))
