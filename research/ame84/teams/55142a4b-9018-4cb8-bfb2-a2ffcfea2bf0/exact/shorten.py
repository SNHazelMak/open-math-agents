"""Independent cyclic-site census by shortening, then coset covering radius."""
from collections import Counter
from itertools import combinations, permutations, product
import argparse
import json
import os
from pathlib import Path
import time
import traceback

HERE = Path(__file__).resolve().parent
LINES = sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 32), 2)})
INDEX = {line: i for i, line in enumerate(LINES)}
ROOT = tuple(INDEX[t] for t in ((1, 2, 3), (4, 8, 12), (5, 16, 21)))


def log(*msg):
    with (HERE / "shorten.log").open("a", encoding="utf8") as f:
        print(time.strftime("%FT%T"), *msg, file=f)


def record(name, generate, replay):
    path = HERE / (name + ".json")
    if path.exists() and not replay:
        return json.loads(path.read_text())
    value = json.loads(json.dumps(generate()))
    if replay:
        assert value == json.loads(path.read_text())
    else:
        p = path.with_suffix(".partial")
        p.write_text(json.dumps(value, separators=(",", ":"), sort_keys=True))
        os.replace(p, path)
    return value


def span(cols):
    vals = [0]
    for v in cols:
        vals += [a ^ v for a in vals]
    return vals


def rooted():
    # Each hyperplane contains at most two lines. Every pair is skew.
    h = [sum(1 << x for x in range(1, 32)
             if all((x & v).bit_count() % 2 == 0 for v in line)) for line in LINES]
    ok2 = [[not (set(a) & set(b)) for a in LINES] for b in LINES]
    parts = Counter()
    leaves = set()

    def extend(prefix, start):
        parts[len(prefix)] += 1
        if len(prefix) == 7:
            leaves.add(tuple(sorted(prefix)))
            return
        for i in range(start, len(LINES)):
            if all(ok2[i][j] for j in prefix) and all(
                    not (h[i] & h[a] & h[b]) for a, b in combinations(prefix, 2)):
                extend(prefix + (i,), i + 1)

    extend(ROOT, 0)
    return leaves, dict(parts)


def normal_forms(conf):
    # All choices sending an ordered triple onto ROOT. The pair sums intersect
    # the third line in its unique nonzero dependency point.
    for ia, ib, ic in permutations(conf, 3):
        a, b, c = (LINES[i] for i in (ia, ib, ic))
        (p, r), = [(v, w) for v in a for w in b if v ^ w in c]
        for q, s, t in product(set(a)-{p}, set(b)-{r}, set(c)-{p ^ r}):
            seq = span([p, q, r, s, t])
            assert len(set(seq)) == 32
            lut = dict(zip(seq, range(32)))
            yield tuple(sorted(INDEX[tuple(sorted(lut[v] for v in LINES[i]))] for i in conf))


def census():
    leaves, counts = rooted()
    remaining = set(leaves)
    classes = []
    while remaining:
        key = min(remaining)
        orbit = set(normal_forms(key))
        assert key in orbit and orbit <= remaining
        remaining -= orbit
        classes.append({"key": key, "root_mass": len(orbit)})
    # Independent labeled mass check via colored graph of triple compatibilities:
    # independently compute rank of every required pair and triple.
    def rank(ids):
        return len(set(span([x for i in ids for x in LINES[i][:2]])))
    singles = [i for i in range(len(LINES)) if all(rank((i,j)) == 16 for j in ROOT)
               and all(rank((i,*jk)) == 32 for jk in combinations(ROOT,2))]
    pairs = {i: {j for j in singles if j > i and rank((i,j)) == 16 and
                 all(rank((i,j,k)) == 32 for k in ROOT)} for i in singles}
    independent = set()
    for i, nxt in pairs.items():
        for j in nxt:
            tri = {k for k in nxt & pairs[j] if rank((i,j,k)) == 32}
            for k in tri:
                for l in tri & pairs[k]:
                    if rank((i,k,l)) == rank((j,k,l)) == 32:
                        independent.add(tuple(sorted(ROOT + (i,j,k,l))))
    assert independent == leaves
    return {"root_counts": counts, "classes": classes, "rooted": len(leaves)}


def quotient(conf):
    words = [sum((((x & a).bit_count() % 2) + 2*((x & b).bit_count() % 2)) << (2*i)
                 for i,(a,b,_) in enumerate(LINES[j] for j in conf)) for x in range(32)]
    assert len(set(words)) == 32
    def weight(x):
        return ((x | (x >> 1)) & 0x1555).bit_count()
    assert min(map(weight, words[1:])) >= 5
    unseen = set(range(1 << 14))
    hist = Counter()
    far = []
    for v in range(1 << 14):
        if v not in unseen:
            continue
        coset = [v ^ x for x in words]
        d = min(map(weight, coset))
        unseen.difference_update(coset)
        hist[d] += 1
        if d >= 4:
            far.append(v)
    assert not unseen and sum(hist.values()) == 512
    return {"key": conf, "coset_minimum_histogram": dict(hist), "extendible": far}


def covering_certificate(conf):
    # Independent parity-check quotient: reduce by binary pivot rows, then
    # exhaust errors shell by shell. Store one checkable leader per syndrome.
    basis = {}
    def reduce(x):
        for pivot in sorted(basis, reverse=True):
            if x >> pivot & 1:
                x ^= basis[pivot]
        return x
    for row in range(5):
        bits = [v >> row & 1 for j in conf for v in LINES[j][:2]]
        x = reduce(sum(b << i for i,b in enumerate(bits)))
        assert x
        basis[x.bit_length()-1] = x
    leaders = {}
    shell = []
    for d in range(8):
        before = len(leaders)
        for sites in combinations(range(7),d):
            for values in product((1,2,3), repeat=d):
                e = sum(t << (2*i) for t,i in zip(values,sites))
                leaders.setdefault(reduce(e), e)
        shell.append(len(leaders)-before)
        if len(leaders) == 512:
            break
    assert len(leaders) == 512 and all(reduce(e) == s for s,e in leaders.items())
    return dict(shell=shell, syndrome_leaders=sorted(leaders.items()))


def structure():
    cases = []
    for r,z in product(range(4),range(1,9)):
        if r and z * (1 << (r-1)) < 5*((1<<r)-1):
            reason = "doubles"
        elif (1 << (6-r)) > 2**min(4,z)*4**(4-min(4,z)):
            reason = "four torsion images"
        elif z == 8 and 8*(1 << (5-r)) < 5*((1 << (6-r))-1):
            reason = "torsion weight sum"
        elif r == 0 and z >= 2:
            reason = "shorten two cyclic sites"
        else:
            reason = "shorten marked site"
        cases.append([r,z,reason])
    assert [row[:2] for row in cases if row[-1]=="shorten marked site"] == [[0,1]]
    return cases


def run(replay):
    record("s2_group_types", structure, replay)
    data = record("s2_short_census", census, replay)
    log("shortened census", data["root_counts"], "classes", len(data["classes"]))
    lifted = 0
    for row in data["classes"]:
        key = row["key"]
        cert = record("s2_class_"+"_".join(map(str,key)), lambda: quotient(key), replay)
        assert cert["key"] == key
        covering = record("s2_leaders_"+"_".join(map(str,key)),
                          lambda: covering_certificate(key), replay)
        assert {str(i):v for i,v in enumerate(covering["shell"])} == cert["coset_minimum_histogram"]
        lifted += len(cert["extendible"])
        log("class", key, cert["coset_minimum_histogram"])
    if lifted:
        raise AssertionError("positive extension conflicts with session-one empty support census")
    record("s2_result", lambda: dict(shortened_classes=len(data["classes"]),
                                     rooted_shortened=data["rooted"], extendible_cosets=lifted,
                                     mixed_supports=0, phase_tests=0), replay)
    log("complete", "replay" if replay else "census", "no eligible phase classes")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--replay", action="store_true")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("run without -O")
    if not args.replay:
        run(False)
    run(True)


if __name__ == "__main__":
    try:
        main()
    except Exception:
        log(traceback.format_exc())
        raise SystemExit(1)
