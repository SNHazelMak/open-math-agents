"""Verify an exact separator and a different common, literal-sector local primal."""
import gzip
import json
import os
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"
HERE = Path(__file__).resolve().parent
GRAM = HERE.parent / "a777450f-008e-4a32-9cbb-76330ceb9589"
sys.path.insert(0,str(GRAM))
import review_checks as rc
import cert_verify as cv
import numpy as np


def turn(x):
    return rc.rep(rc.encode(rc.perm(rc.word(x), rc.TURN)))


def rational_bound(m, v, i, j, k):
    # Cauchy via rational weighted squares; no square roots and no tolerance.
    return (v[i]+v[j])/2 + abs(m[i])*(19*v[j]+v[k]/19)/2 + abs(m[j])*(19*v[i]+v[k]/19)/2


def separator(a,m):
    A = (0,2,4,6)
    B = (0,2,4,6,9,11,13,15)
    ids = sorted({rc.rep(f*rc.F+rc.pack(w)) for f in (0,1) for w in product(A,B,A,B)})
    use = [x for x in ids if x and m[x]]
    v = {x:a[x]-m[x]**2 for x in use}
    signs = Counter()
    for x,y in combinations(use,2):
        z = x^y
        if z <= y or z not in v:
            continue
        h = rc.pauli_phase(rc.word(x),rc.word(y))
        S = {x,y,z}
        if h%2 or any(turn(t) in S-{t} for t in S):
            continue
        err = min(rational_bound(m,v,i,j,k) for i,j,k in ((x,y,z),(x,z,y),(y,z,x)))
        ctr = (-1)**(h//2)*m[x]*m[y]*m[z]
        if err < abs(ctr):
            signs[1 if ctr>0 else -1] += 1
    print("Nonturn non-anchor unordered triangles separated by the 1,19 bound:",dict(signs))
    assert signs == {-1:128}
    i,j,k = 8738,74272,65538
    assert i^j == k and rc.pauli_phase(rc.word(i),rc.word(j)) == 0
    print("Explicit i,j,k and archive (mean, second moment):")
    for x in (i,j,k):
        print(rc.word(x),str(m[x]),str(a[x]))
    assert not any(turn(t) in {i,j,k}-{t} for t in (i,j,k))
    upper = m[i]*m[j]*m[k]+rational_bound(m,v,i,j,k)
    assert upper == -Q(297890081933,126217237500000000) < -Q(1,430000)
    print("Archived signed J has Gamma_ij=0; joint PSD forces Gamma_ij <=",upper)


def local_primal(a,m):
    # S modulo g has three generators. All nibbles use only low X/high Z;
    # all multiplication and g/turn substitution signs on this lift are +.
    x,y = 8738,65538
    r = turn(y)
    ids = [((x if q&1 else 0) ^ (y if q&2 else 0) ^ (r if q&4 else 0)) for q in range(8)]
    assert len(set(ids)) == 8
    assert all(rc.pauli_phase(rc.word(u),rc.word(v)) == 0 for u,v in product(ids,repeat=2))
    orb = [[0],[1],[2,4],[3,5],[6],[7]]
    assert all({turn(ids[k]) for k in o} == {ids[k] for k in o} for o in orb)
    assert all(len({(m[ids[k]],a[ids[k]]) for k in o})==1 for o in orb)
    table = json.loads(gzip.decompress((cv.HERE / "extended_primal.json.gz").read_bytes()))
    nums = list(map(int,table["p_num"]))
    den = int(table["p_den"])
    lab, phase = cv.sector()
    action = cv.pair_actions()
    co = np.array([1,0,-1,0])
    si = np.array([0,1,0,-1])
    profiles = []
    for u in ids:
        w = rc.word(u)
        fam = "G" if u>=rc.F else "L"
        exponent = phase-(np.roll(phase,-2,axis=1) if fam=="G" else phase)
        for b,(_,j) in enumerate(cv.PAIRS):
            exponent = exponent + action[fam,w[j]][cv.DIGITS[lab,b]]
        assert not si[exponent%4].sum(axis=1).any()
        profiles.append(co[exponent%4].sum(axis=1))
    mass = Counter()
    for p, profile in zip(nums,zip(*profiles,strict=True),strict=True):
        mass[tuple(map(int,profile))] += Q(p,den)
    ch = lambda z,k: (-1)**((z&k).bit_count()%2)
    buckets = {}
    for z in range(8):
        rz = (z&1) | ((z&2)<<1) | ((z&4)>>1)
        profile = tuple(2*(ch(z,k)+ch(rz,k)) for k in range(8))
        buckets.setdefault(profile,set()).add(z)
    assert set(buckets) == set(mass) and all(t>0 for t in mass.values())
    mean = [m[u] for u in ids]
    def law(s,z):
        return sum(ch(z,k)*s[k] for k in range(8))/8
    for profile,zs in buckets.items():
        assert sum(law(mean,z) for z in zs) == mass[profile]
    # Rational independent mean-zero noises on the five non-anchor orbits;
    # 0 or +/-t, with probabilities 1-v/t² or v/(2t²).
    scales, qs = [], []
    for o in orb[1:]:
        i = ids[o[0]]
        v = a[i]-m[i]**2
        t = Q(1+isqrt(v.numerator*10**6//v.denominator),1000)
        scales.append(t)
        qs.append((v/(2*t*t),1-v/(t*t),v/(2*t*t)))
        assert all(p>=0 for p in qs[-1]) and sum(qs[-1])==1
    vals = [Q(0)]*8
    sq = vals.copy()
    mom = [[Q(0)]*8 for _ in range(8)]
    tri = Q(0)
    low = Q(1)
    total = Q(0)
    for signs in product((-1,0,1), repeat=5):
        s = mean[:]
        for o,t,h in zip(orb[1:],scales,signs,strict=True):
            for k in o:
                s[k] += h*t
        weight = prod(v[h+1] for v,h in zip(qs,signs,strict=True))
        total += weight
        law_z = [law(s,z) for z in range(8)]
        low = min(low,min(law_z))
        assert low>0 and sum(law_z)==1
        pm = {p:sum(law_z[z] for z in zs) for p,zs in buckets.items()}
        assert all(sum(pm[p]*p[k]/4 for p in pm)==s[k] for k in range(8))
        for k in range(8):
            vals[k] += weight*s[k]
            sq[k] += weight*s[k]*s[k]
            for j in range(8):
                mom[k][j] += weight*s[k]*s[j]
        tri += weight*s[1]*s[2]*s[3]
    assert total==1 and vals==mean and sq==[a[u] for u in ids]
    # This is exactly the H restriction of all_five.py: no fresh leg is in H.
    for k,j in product(range(8),repeat=2):
        baseline = sq[k] if any(k in o and j in o for o in orb) else mean[k]*mean[j]
        assert mom[k][j] == baseline
    assert tri == m[ids[1]]*m[ids[2]]*m[ids[3]]
    saved=json.loads((HERE/"local_primal.json").read_text())
    assert ids==saved["ids"] and orb[1:]==saved["nonanchor_noise_orbits"]
    assert scales==list(map(Q,saved["noise_scales"]))
    assert vals==list(map(Q,saved["means"])) and sq==list(map(Q,saved["second_diagonals"]))
    assert tri==Q(saved["three_point_value_for_separated_triangle"])
    print("Sector-profile masses:",{tuple(sorted(zs)):str(mass[p]) for p,zs in buckets.items()})
    print("Grouped basis masses can be reweighted within each profile, preserving all 8192 means.")
    print("Rational repair scales:",list(map(str,scales)),"minimum character probability:",low)
    print("Repaired common Gamma_ij:",tri,"on the 8 quotient rows (16 physical)")
    print("All 64 entries of M on the subgroup coincide with the all-five global lift.")
    # For the aggregate companion column, use C=K-Gamma on this small group:
    # off-diagonal absolute entries <= a_(u+v)+sqrt(a_u a_v).
    cap = max(sq[1:])
    assert cap < Q(1,50)
    margin = 1-cap-(len(ids)-2)*2*cap-Q(len(ids)-1,65536-1)
    assert margin>Q(7,10)
    print("Companion after adjoining all full aggregate columns: lower bound",margin)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    a,m=rc.archive()
    separator(a,m)
    local_primal(a,m)
    print("PASS")
