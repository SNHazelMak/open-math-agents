"""E10: classify all relaxed n=2 hits recorded by e9_fast.py runs (files e9_*.txt, e9b_*.txt).
For each hit (prefix, q, n0, r, t, rho): a = n0, k = a^2 rho; classify k as good (g | 2a^2) or not; for non-good k,
compare the actual orbit digits of sqrt k with (a, prefix, r, t, q...) and report the agreement length.
"""
import glob, ast
from fractions import Fraction as F
from collections import Counter
from blib import forward

seen = set(); rows = []
for fn in sorted(glob.glob('e9_*.txt') + glob.glob('e9b_*.txt')):
    for line in open(fn):
        line = line.strip()
        if not line.startswith('relaxed'): continue
        pre, q, n0, r, t, rho = ast.literal_eval(line[len('relaxed'):].strip())
        key = (pre, q)
        if key in seen: continue
        seen.add(key)
        rows.append((pre, q, n0, F(r), F(t), F(rho)))
cls = Counter(); near = []
for pre, q, n0, r, t, rho in rows:
    fails = []
    if r.denominator != 1: fails.append('r~Z')
    if t.denominator != 1: fails.append('t~Z')
    if r < pre[-1]: fails.append('r<b')
    if r > t: fails.append('r>t')
    if t >= q: fails.append('t>=q')
    a = n0; k = a*a*rho
    assert k.denominator == 1
    k = int(k); g = k - a*a
    good = (2*a*a) % g == 0
    digs, idx = forward(k, len(pre) + 3)
    agree = 0
    word = [a] + list(pre)
    while agree < len(word) and agree < len(digs) and digs[agree] == word[agree]: agree += 1
    cls[(tuple(fails), 'good k' if good else 'non-good k', 'orbit follows prefix' if agree == len(word) else 'orbit leaves prefix')] += 1
    if not good and agree == len(word):
        near.append((len(pre)+2, pre, q, 'k=%d' % k, 'a=%d' % a, 'r=%s' % r, 'actual next digits %s' % digs[len(word):len(word)+2]))
print('relaxed n=2 hits (distinct):', len(rows))
for kk, v in sorted(cls.items(), key=lambda x: -x[1]): print('  %5d  %s' % (v, kk))
print('non-good radicands whose orbit follows the whole relaxed prefix (near misses):', len(near))
for x in sorted(near, key=lambda z: (z[0], z[1])): print('  ', x)
