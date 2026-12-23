import json, sys
from collections import Counter
from local import local_fail, local_ok, brute_local, relevant_primes
from math import gcd

recs = json.load(open(sys.argv[1] if len(sys.argv) > 1 else 'egypt8_out.json'))
C = Counter()
surv = []
for r in recs:
    n, h, g0, e, z = r['n'], r['h'], r['g0'], r['e'], r['a']-(r['a']-r['z'])
    z = r['z']
    fails = local_fail(n, h, g0, e, z)
    if fails:
        C['localfail'] += 1
        # which kind of prime
        p = fails[0]
        kind = ('h' if h % p == 0 else '')+('g' if g0 % p == 0 else '')+('z' if z % p == 0 else '')
        C['kind_'+kind] += 1
    else:
        C['localok'] += 1
        surv.append(r)
print(C)
print('survivors', len(surv))
for r in surv[:30]:
    print(r)
json.dump(surv, open('local_surv.json', 'w'))
