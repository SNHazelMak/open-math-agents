"""Census of cyclic-site index-four supports, plus flatness/phase certificates."""
import argparse
from collections import Counter, deque
import hashlib
import itertools as it
import json
import os
from pathlib import Path
import sqlite3
import sys
import time
import traceback

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REF = ROOT / "notes" / "aletheia" / "fde80ef3-27c7-4640-bbe5-bfc9c2ade798"
sys.path.insert(0, str(REF))
# Only pure functions/constants; neither module's archived-team readers run.
from check_census import FRAME, IDX, SUB, no_frame, table
from check_fourier import freq_masks, initial, physical, planes


def save(name, value):
    dest = HERE / name
    temp = dest.with_suffix(".partial")
    temp.write_text(json.dumps(value, separators=(",", ":"), sort_keys=True), encoding="utf8")
    os.replace(temp, dest)


def log(*msg):
    with (HERE / "progress.log").open("a", encoding="utf8") as f:
        print(time.strftime("%FT%T"), *msg, file=f)


def structural():
    # B=Z4^r x F2^(6-2r), V=2B, T=B[2]. Projection on any four sites injects.
    cases = []
    for r, z in it.product(range(4), range(1, 9)):
        if r and (1 << (r-1))*z < 5*((1 << r)-1):
            reason = "sum weights in 2B (only cyclic sites contribute)"
        elif (1 << (6-r)) > 2**min(4,z)*4**(4-min(4,z)):
            reason = "four-site torsion image too small"
        elif z == 8 and 8*(1 << (5-r)) < 5*((1 << (6-r))-1):
            reason = "sum weights in B[2], all sites cyclic"
        elif r == 0 and z >= 2:
            reason = "shorten two rank-at-most-one sites: size >=16, length 6, d>=5"
        else:
            reason = "enumerate"
        cases.append([r, z, reason])
    assert [v[:2] for v in cases if v[-1] == "enumerate"] == [[0, 1]]
    assert 4*5*(16-1) > 3*6*16  # strict for every shortened size >=16
    assert no_frame() == 120
    return cases


class Census:
    def __init__(self):
        perms = []
        for order in it.permutations(range(3)):
            for basis in it.product(*(it.permutations(SUB[FRAME[i]][1:], 2) for i in order)):
                lut = table(it.chain.from_iterable(basis))
                perms.append([IDX[tuple(sorted(lut[x] for x in s))] for s in SUB])
        self.perm = np.array(perms, dtype=np.int16)
        assert len(np.unique(self.perm, axis=0)) == 1296
        self.reps = sorted(set(map(int, self.perm[:,1:64].min(axis=0))))
        self.hs = [tuple(a for a in range(1,64) if all((a & x).bit_count()%2 == 0 for x in s))
                   for s in SUB]
        self.forbid = [sum(1 << i for i in range(64,715) if a in self.hs[i]) for a in range(64)]
        self.triples = np.array([(list(s[1:]) + [0]*3)[:3] for s in SUB])
        self.lookup = {tuple(sorted(row)):i for i,row in enumerate(self.triples)}
        self.normalizers = {i:self.perm[self.perm[:,i] == self.perm[:,i].min()] for i in range(1,64)}

    def leaves(self, line, count_only=False):
        counts = [sum(a in self.hs[s] for s in [*FRAME,line]) for a in range(64)]
        assert max(counts) <= 3
        legal = (1 << 715) - (1 << 64)
        for a, n in enumerate(counts):
            if n == 3:
                legal &= ~self.forbid[a]
        def dfs(prefix, mask):
            if count_only and len(prefix) == 3:
                yield mask.bit_count()
                return
            while mask:
                b = mask & -mask
                s = b.bit_length()-1
                mask ^= b
                if len(prefix) == 3:
                    yield tuple([line,*prefix,s])
                    continue
                child = mask | b
                for a in self.hs[s]:
                    counts[a] += 1
                    if counts[a] == 3:
                        child &= ~self.forbid[a]
                yield from dfs([*prefix,s], child)
                for a in self.hs[s]:
                    counts[a] -= 1
        return dfs([], legal)

    def images(self, root):
        line, *others = root
        h = self.normalizers[line]
        mark = int(h[0,line])
        return {(mark, *row) for row in np.sort(h[:,others], axis=1).tolist()}

    def frames(self, conf):
        found = set()
        for t in it.combinations(range(8),3):
            basis = [x for i in t for x in SUB[conf[i]][1:3]]
            direct = table(basis)
            if len(set(direct)) != 64:
                continue
            inv = np.argsort(direct)
            rest = [s for j,s in enumerate(conf) if j not in t]
            mapped = sorted(self.lookup[tuple(sorted(inv[row]))] for row in self.triples[rest])
            assert 0 < mapped[0] < 64 <= mapped[1]
            found.add(min(self.images(mapped)))
        return sorted(found)

    def clique_count(self, line):
        # Independent generation: compatibility of pairs, then clique intersections.
        # Include self-edges, since distinct sites can carry equal subspaces.
        annih = [sum(1 << x for x in range(1,64)
                     if not any((x & v).bit_count()%2 for v in s)) for s in SUB]
        fixed = [annih[s] for s in [*FRAME,line]]
        a = [v for v in annih[64:] if not any(v & x & y & z for x,y,z in it.combinations(fixed,3))]
        neigh = [{j for j in range(i,len(a))
                  if not any(v & a[j] & x & y for x,y in it.combinations(fixed,2))}
                 for i,v in enumerate(a)]
        counts = [len(a),sum(map(len,neigh)),0,0]
        for i,ni in enumerate(neigh):
            for j in ni:
                tri = {k for k in ni & neigh[j] if not any(a[i]&a[j]&a[k]&x for x in fixed)}
                counts[2] += len(tri)
                for k in tri:
                    for l in tri & neigh[k]:
                        if a[i]&a[j]&a[k]&a[l]:
                            continue
                        if any(a[k]&a[l]&(a[i]|a[j])&x for x in fixed):
                            continue
                        counts[3] += 1
        return counts

    def archive_check(self):
        # A low-rank site cannot belong to a frame, so it appears in every
        # base-715 rooted key, including the minimum key of its full class.
        archive = ROOT / "teams" / "ca83a689-b37d-483d-9928-ee5b6cd96469" / "exact" / "classes.sqlite"
        with sqlite3.connect(archive.as_uri()+"?mode=ro&immutable=1",uri=True) as db:
            keys = [k for k, in db.execute("select key from result order by key")]
        order = np.lexsort((np.arange(715), self.perm.min(axis=0)))
        ranks = Counter()
        for key in keys:
            digits = []
            for _ in range(5):
                key, u = divmod(key,715)
                digits.append(len(SUB[order[u]]))
            assert key == 0
            ranks[min(digits)] += 1
        assert len(keys) == 1579
        return dict(ranks)

    def census(self):
        roots = {}
        masses = {}
        clique = {}
        for line in self.reps:
            seen = set()
            for leaf in self.leaves(line):
                if leaf in seen:
                    continue
                orbit = self.images(leaf)
                assert leaf in orbit and seen.isdisjoint(orbit)
                seen.update(orbit)
                roots[min(orbit)] = len(orbit)
            # Independent of generator: unpruned bit-count leaves vs orbit-image mass.
            raw = sum(self.leaves(line, count_only=True))
            clique[line] = self.clique_count(line)
            assert raw == len(seen) == clique[line][-1]
            masses[line] = raw
            log("line", line, "eligible mass", raw)
        classes = []
        used = set()
        for root in sorted(roots):
            if root in used:
                continue
            conf = [*FRAME,*root]
            forms = self.frames(conf)
            assert root == forms[0] and used.isdisjoint(forms) and set(forms) <= roots.keys()
            used.update(forms)
            classes.append(dict(conf=conf, forms=forms, mass=sum(roots[x] for x in forms)))
        assert used == roots.keys() and sum(x["mass"] for x in classes) == sum(masses.values())
        archive = self.archive_check()
        assert sum(v for k,v in archive.items() if k < 4) == len(classes)
        return dict(classes=classes, roots=len(roots), line_mass=masses,
                    clique_prefix_counts=clique, archived_min_space_sizes=archive)


def phase(conf, ones):
    words = physical(conf)
    # Cyclic symbol is the integer with low parity bit and one free high bit.
    # Check the relabelled subgroup annihilator directly in the physical alphabet.
    cols = [(list(SUB[s][1:]) + [0,0])[:2] for s in conf]
    checksum = table(it.chain.from_iterable(cols))
    assert set(words) == {i for i,x in enumerate(checksum) if not x}
    pl = planes(words, 8)
    dom, diag = initial(pl, 8, ones)
    assert not diag
    queue = deque(i for i,s in enumerate(dom) if s != (1<<1024)-1)
    steps = []
    while queue:
        d = queue.popleft()
        if not dom[d]:
            return dict(method="Fourier", steps=steps, empty=d)
        s = dom[d]
        for e in range(1,1024):
            hit = ones[e] & s
            if hit and hit != s:
                continue
            par = int(bool(hit))
            new = dom[e] & (ones[d] if par else ~ones[d])
            if new != dom[e]:
                dom[e] = new
                steps.append([d,e,par])
                queue.append(e)
    # A fully explicit physical symbol permutation transports *all* phase tests,
    # including the repaired exceptional-class proof. No archived DB verdict used.
    return dict(method="binary theorem by identity symbol map", columns=cols,
                support_sha256=hashlib.sha256(np.asarray(sorted(words),dtype="<u2").tobytes()).hexdigest(),
                theorem="fde80ef3-27c7-4640-bbe5-bfc9c2ade798/draft_1.md section 1")


def replay(conf, cert, ones):
    assert conf[:3] == FRAME and 0 < conf[3] < 64 and min(conf[4:]) >= 64
    words = physical(conf)
    assert all(sum(any((a & x).bit_count()%2 for x in SUB[i]) for i in conf) >= 5
               for a in range(1,64))
    # Pair explicitly mod four on the marked site, binary dot elsewhere.
    checks = []
    for a in [1<<i for i in range(6)]:
        check = []
        for j,s in enumerate(conf):
            x,y = (list(SUB[s][1:])+[0,0])[:2]
            p,q = (a & x).bit_count()%2, (a & y).bit_count()%2
            check.append([(2*p*t if j == 3 else 2*(p*(t%2)+q*(t//2))) % 4 for t in range(4)])
        checks.append(check)
    assert len(set(words)) == 1024
    for check in checks:
        assert all(sum(v[(w>>(2*i))&3] for i,v in enumerate(check))%4 == 0 for w in words)
    dom, diag = initial(planes(words,8),8,ones)
    assert not diag
    if cert["method"] == "Fourier":
        for d,e,p in cert["steps"]:
            assert 0 < d < 1024 and 0 < e < 1024 and p in (0,1)
            assert dom[d] & (~ones[e] if p else ones[e]) == 0
            dom[e] &= ones[d] if p else ~ones[d]
        assert 0 < cert["empty"] < 1024 and not dom[cert["empty"]]
    else:
        assert cert == phase(conf,ones)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--replay", action="store_true")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("requires Python without -O")
    cases = structural()
    c = Census()
    if args.smoke:
        for line in reversed(c.reps):
            leaf = next(c.leaves(line),None)
            if leaf:
                conf = [*FRAME,*leaf]
                assert min(c.images(leaf)) in c.frames(conf)
                ones = freq_masks(1024)
                cert = phase(conf, ones)
                replay(conf, cert, ones)
                log("smoke", conf, cert["method"])
                return
        # Empty census: test the independent clique checker on one frame shape.
        prefix = c.clique_count(c.reps[-1])
        assert prefix[-2] > 0 and prefix[-1] == 0
        log("smoke: no eligible leaf; largest line orbit prefix counts",prefix,
            "archived minimum space size histogram", c.archive_check())
        return
    census = c.census()
    census.update(structural=cases)
    if args.replay:
        assert json.loads((HERE/"census.json").read_text()) == json.loads(json.dumps(census))
    else:
        save("census.json", census)
    log("census complete", len(census["classes"]), "classes", census["roots"], "rooted")
    ones = freq_masks(1024)
    hist = Counter()
    for row in census["classes"]:
        conf = row["conf"]
        fname = "class_" + "_".join(map(str,conf[3:])) + ".json"
        if (HERE/fname).exists() or args.replay:
            record = json.loads((HERE/fname).read_text())
            assert record["conf"] == conf
            cert = record["certificate"]
            replay(conf, cert, ones)
        else:
            cert = phase(conf, ones)
            replay(conf, cert, ones)
            save(fname, dict(conf=conf, certificate=cert))
        hist[cert["method"]] += 1
    log("completed", dict(hist))
    if not args.replay:
        save("summary.json",dict(classes=sum(hist.values()), methods=hist, roots=census["roots"],
                                 mass=sum(census["line_mass"].values())))


if __name__ == "__main__":
    try:
        main()
    except Exception:
        log(traceback.format_exc())
        raise SystemExit(1)
