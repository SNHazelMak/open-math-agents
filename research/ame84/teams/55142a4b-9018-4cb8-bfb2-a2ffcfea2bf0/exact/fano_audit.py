"""Replay the cyclic-site obstruction using a second shortening and Fano kernels."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import argparse
import json
import os
import time
import traceback

HERE = Path(__file__).resolve().parent


def log(*msg):
    with (HERE / "fano.log").open("a", encoding="utf-8") as f:
        print(time.strftime("%FT%T"), *msg, file=f)


def record(name, generate, replay):
    path = HERE / (name + ".json")
    if path.exists() and not replay:
        return json.loads(path.read_text())
    obj = json.loads(json.dumps(generate()))
    if replay:
        assert obj == json.loads(path.read_text()), name
    else:
        tmp = path.with_suffix(".partial")
        tmp.write_text(json.dumps(obj, separators=(",", ":"), sort_keys=True))
        os.replace(tmp, path)
    return obj


def weight(x):
    return ((x | (x >> 1)) & 0x1555).bit_count()


def coordinates(i, x):
    labels = sorted({min(y, y ^ i) for y in range(8)})
    return labels.index(min(x, x ^ i))


T = [[coordinates(i, x) for x in range(8)] for i in range(1, 7)]
K = [sum(t[x] << (2*i) for i, t in enumerate(T)) for x in range(8)]
assert sorted(map(weight, K)) == [0,5,5,5,5,5,5,6]
assert all(K[x] ^ K[y] == K[x ^ y] for x in range(8) for y in range(8))
RED = [min(x ^ k for k in K) for x in range(4096)]


def types():
    remaining = []
    excluded = Counter()
    for r in range(4):
        torsion = 2**(6-r)
        for z in range(1,9):
            # On the two-torsion each cyclic alphabet contributes at most one bit.
            if r and z * 2**(r-1) < 5*(2**r-1):
                excluded["weight of doubles"] += 1
            elif torsion > 2**(8-min(z,4)):
                excluded["four-site injection"] += 1
            elif (2*z+3*(8-z))*torsion < 20*(torsion-1):
                excluded["weight of torsion"] += 1
            else:
                assert r == 0
                for a in combinations_with_replacement(range(2),z):
                    for b in combinations_with_replacement(range(3),8-z):
                        two = sorted(a+b)[:2]
                        m = 64 >> sum(two)
                        if 10*(m-1) <= 9*m:
                            remaining.append([z,list(a),list(b)])
    assert remaining == [[1,[1],[2]*7]]
    return dict(remaining=remaining, excluded_group_types=excluded)


def action(g):
    lookup = []
    for i in range(6):
        j = g[i+1]-1
        lookup.append([(T[j][g[T[i].index(s)]] << (2*j)) for s in range(4)])

    def apply(x):
        return RED[sum(row[(x >> (2*i)) & 3] for i, row in enumerate(lookup))]
    assert all(apply(k) == 0 for k in K)
    return apply


def census():
    # Cosets capable of extending the rank-three twice-shortened kernel.
    h = Counter()
    good = set()
    for q in set(RED):
        d = min(weight(q ^ k) for k in K)
        h[d] += 1
        if d >= 4:
            good.add(q)
    plane = {tuple(sorted((a, b, RED[a ^ b]))) for a, b in combinations(good, 2)
             if RED[a ^ b] in good}
    # Independent labeled enumeration by ordered generators, checking physical words.
    physical = {x for x in range(4096) if min(weight(x ^ k) for k in K) >= 4}
    labeled = sum((x ^ y) in physical for x in physical for y in physical)
    assert labeled == 6*8**2*len(plane)
    group = []
    for a,b,c in permutations(range(1,8),3):
        g = [0,a,b,a^b,c,a^c,b^c,a^b^c]
        if g[7] == 7 and len(set(g)) == 8:
            group.append(action(g))
    assert len(group) == 24
    unseen = plane.copy()
    classes = []
    while unseen:
        key = min(unseen)
        images = [tuple(sorted(map(f,key))) for f in group]
        orbit = set(images)
        assert orbit <= unseen and len(orbit)*images.count(key) == 24
        unseen -= orbit
        classes.append(dict(key=key, marked_orbit=sorted(orbit),
                            marked_automorphisms=images.count(key)))
    return dict(kernel=K, six_site_shell=dict(h), physical_ordered_pairs=labeled,
                marked_planes=len(plane), classes=classes)


def certificate(key):
    rows = [k ^ q ^ (label << 12) for label,q in enumerate([0,*key]) for k in K]
    assert len(set(rows)) == 32 and min(map(weight,rows[1:])) == 5
    assert all(a ^ b in rows for a in rows for b in rows)
    # Complete disjoint cosets with explicit nearest codeword witnesses.
    remaining = set(range(16384))
    witnesses = []
    for x in range(16384):
        if x not in remaining:
            continue
        coset = {x ^ y for y in rows}
        assert coset <= remaining
        e = min(coset, key=lambda v: (weight(v), v))
        witnesses.append([x,e])
        remaining -= coset
    assert len(witnesses) == 512 and not remaining
    return dict(codewords=rows, leaders=witnesses,
                shells=dict(Counter(weight(e) for _,e in witnesses)))


def run(replay):
    record("s3_group_bound", types, replay)
    data = record("s3_fano_census", census, replay)
    assert len(data["classes"]) == 1
    cls, = data["classes"]
    key = cls["key"]
    cert = record("s3_fano_class_"+"_".join(map(str,key)), lambda: certificate(key), replay)
    # A unique marked orbit makes all seven ways to mark the unmarked code equivalent.
    aut = 7 * cls["marked_automorphisms"]
    n, rem = divmod(7*6*5*8, aut)
    s2 = json.loads((HERE / "s2_short_census.json").read_text())
    assert rem == 0 and n == s2["rooted"] == s2["classes"][0]["root_mass"]
    assert len(s2["classes"]) == 1
    s2key = s2["classes"][0]["key"]
    s2class = json.loads((HERE / ("s2_class_"+"_".join(map(str,s2key))+".json")).read_text())
    assert cert["shells"] == s2class["coset_minimum_histogram"]
    assert max(map(int,cert["shells"])) == 3
    result = record("s3_fano_result", lambda: dict(automorphisms=aut, triple_root_mass=n,
                    mixed_supports=0, phase_tests=0, classes=1, shells=cert["shells"]), replay)
    log("replayed" if replay else "saved", result)


if __name__ == "__main__":
    try:
        parser = argparse.ArgumentParser()
        parser.add_argument("--replay", action="store_true")
        if not __debug__:
            raise RuntimeError("run without -O")
        if not parser.parse_args().replay:
            run(False)
        run(True)
    except Exception:
        log(traceback.format_exc())
        raise SystemExit(1)
