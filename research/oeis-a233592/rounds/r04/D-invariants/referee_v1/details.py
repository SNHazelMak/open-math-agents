"""Small examples, legacy-cycle audit and exact table totals."""
import json
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import sys

source = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(source))
import invariant_scan as old

st = (1,0,52)
for _ in range(4):
    st = old.blazys_step(st,old.floor_state(st))[0]
assert st == (6413,7470914,7468863)
t = st
for i in range(1, 100001):
    t = old.cf_step(t)
    if t == st:
        break
assert i == 12752
print('k=52, i=4, ordinary CF period', i)
c = old.FormClassifier()
assert c.classify((2,2,1))[:2] == c.classify((1,2,2))[:2]
print('legacy conflation', c.classify((2,2,1))[:2])

def exponent(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


for k in range(2, 1000):
    if isqrt(k)**2 == k:
        continue
    st = (1,0,k)
    u,v,U,V,h = 1,0,0,1,1
    history = [1]
    digits = []
    norms = [1]
    disc = [4*k]
    triples = [st]
    for j in range(40):
        b = old.floor_state(st)
        u,v,U,V,h = b*u+h*U,b*v+h*V,u,v,b
        digits.append(b)
        history.append(gcd(u,v))
        norms.append(abs(u*u-k*v*v))
        st = old.blazys_step(st,b)[0]
        triples.append(st)
        A,B,C = st
        disc.append(B*B+4*A*C)
        def mixed(v):
            return any(i<j for i,j in zip(v,v[1:])) and any(i>j for i,j in zip(v,v[1:]))
        if all(mixed(seq) for seq in [history, norms, disc, triples[1:],
                                       [exponent(n,2) for n in norms],
                                       [exponent(d,2) for d in disc]]):
            break
    if len(history) <= 8:
        print('mixed directions',k,digits,history,norms,disc,triples)
        break

data = json.loads((source/'aggregate.json').read_text())['actual']
contents = {int(key):n for key,n in data['u_content_nonzero_counts'].items()}
print('contents: distinct, max bits, 1, >1, 2-powers, rest',len(contents),
      max(contents).bit_length(),contents[1],sum(contents.values())-contents[1],
      sum(v for j,v in contents.items() if j.bit_count()==1),
      sum(v for j,v in contents.items() if j.bit_count()!=1))
for key in ['padic_conductor_changes', 'padic_norm_steps']:
    print(key)
    for p, hist in sorted(data[key].items(),key=lambda kv:int(kv[0])):
        d = Counter({int(j):n for j,n in hist.items()})
        assert min(d)<0<max(d) and 0 not in d
        print(p,d.total(),sum(v for j,v in d.items() if j>0),sum(v for j,v in d.items() if j<0),min(d),max(d))
