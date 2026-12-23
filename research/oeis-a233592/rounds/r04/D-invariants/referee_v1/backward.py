"""Independent strict-onset tree in surd coordinates, direct radicand tests."""
from collections import Counter
import json
from math import gcd, isqrt
from pathlib import Path

root = Path(__file__).resolve().parent.parent
saved = json.loads((root / 'backward-analysis.json').read_text())
actual_discs = set()
good = Counter()
for k in range(2, 200001):
    a = isqrt(k)
    g = k - a*a
    if not g:
        continue
    h = gcd(a*a, g)
    disc = 4*a*a*k // (h*h)
    assert disc*h*h == 4*a*a*k
    actual_discs.add(disc)
    if 2*a*a % g == 0:
        q = 4*a*a // g
        good['fixed'] += 1
        good['same_conductor' if disc == q*(q+4) else 'changed_conductor'] += 1
        good['changed_reduced_state'] += 1
assert all(good[key] == n for key, n in saved['good_index2_tails'].items())
print('Actual discriminants', len(actual_discs), 'good cases', good)

counts, rho = Counter(), Counter()
records = set()
max_a = 0
for q in range(1, 201):
    D = q*(q+4)
    level = [(q, 1, 2, ())]
    for depth in range(1, 6):
        nxt = []
        for r,s,t,word in level:
            # x=(r+s sqrt(D))/t, y=(s sqrt(D)-r)/t.
            n = D*s*s - r*r
            cap = word[0] if word else q-1
            for u in range(1, cap+1):
                if (s*(u+1))**2 * D <= (r*(u+1)+u*t)**2:
                    break
                R, S, T = u*(n-r*t), u*t*s, n
                assert (R-u*T)**2 < S*S*D < ((u+1)*T-R)**2
                assert R > 0
                z = gcd(R, S, T)
                R, S, T = R//z, S//z, T//z
                counts[str(depth)] += 1
                new_word = (u,)+word
                if R*T == D*S*S - R*R:
                    rho[str(depth)] += 1
                    if depth >= 2:
                        h = gcd(R,T)
                        A, C = T//h, R//h
                        records.add((q, new_word, (A,2*C,C)))
                        assert 4*C*(A+C) not in actual_discs
                        max_a = max(max_a, 2*C//A)
                        assert not any(a*a % C == 0 for a in range(1, 2*C//A+1))
                if depth < 5:
                    nxt.append((R,S,T,new_word))
        level = nxt
assert counts == saved['backward']['depth_counts']
assert rho == saved['backward']['rho2_counts']
assert records == {(r['q'],tuple(r['word']),tuple(r['state'])) for r in saved['deep_records']}
assert len(records) == len({s for q,w,s in records}) == 218
print('Reduced tree', counts, 'rho=2', rho, 'maximum a bound', max_a)
print('No discriminant matches or admissible a for', len(records), 'deep records')
