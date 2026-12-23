import argparse
import faulthandler
import json
import os
import sys
import time
import traceback
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
START = time.monotonic()
LOG = (HERE / "run.log").open("a", buffering=1)
faulthandler.enable(LOG)
sys.path.insert(0, str(HERE.parents[2]))
import pysolvers
from pysat.solvers import Cadical195, Glucose4

ALL = 65535
BITS = [3 << (2 * i) for i in range(8)]
CUTS = [sum(c) for c in combinations(BITS, 4)]
HALF = [m for m in CUTS if m & 3]
WT = [sum(bool(x & b) for b in BITS) for x in range(65536)]
SHORT = [x for x in range(65536) if WT[x] in (1, 2)]
OFF = {}


def log(*msg):
    print(round(time.monotonic() - START, 2), *msg, file=LOG)


def offsets(m):
    if m not in OFF:
        OFF[m] = [sum(t) for t in product(*(range(0, b+1, b//3) for b in BITS if b & m))]
    return OFF[m]


def patterns(n):
    P = list(permutations(range(n)))
    seen = set()
    for tail in combinations_with_replacement(P, 4):
        a = (P[0],) + tail
        if a in seen or any(max(c.count(i) for i in range(n)) > 2 for c in zip(*a)):
            continue
        yield a
        for b in (a, tuple(tuple(p.index(i) for i in range(n)) for p in a)):
            for ref in b:
                for r in P:
                    z = [ref[i] for i in r]
                    seen.add(tuple(sorted(tuple(z.index(p[i]) for i in r) for p in b)))


def roots(a):
    n = len(a[0])
    words = [sum(i << (6 + 2*j) for j in range(5)) for i in range(n)]
    words += [sum(p.index(i) << (6 + 2*j) for j, p in enumerate(a)) for i in range(n)]
    return sorted(w+d for w in words for d in (0, 21))


class Formula:
    def __init__(self, s, out):
        self.s, self.out = s, out
        self.top, self.count = 65536, 0
        out.write(b" " * 64 + b"\n")

    def new(self):
        self.top += 1
        return self.top

    def emit(self, *c):
        self.s.add_clause(c)
        self.count += 1
        self.out.write(((" ".join(map(str, c))) + " 0\n").encode())

    def finish(self):
        self.out.seek(0)
        self.out.write(f"p cnf {self.top} {self.count}".encode())
        self.out.flush()

    def group(self, xs):
        y = self.new()
        self.emit(-y, *xs)
        for x in xs:
            self.emit(-x, y)
        for x, z in combinations(xs, 2):
            self.emit(-x, -z)
        return y

    def exact(self, xs, k):
        # Prefix thresholds, with both directions of the recurrence.
        prev = []
        for x in xs:
            row = []
            for j in range(min(k, len(prev)+1)):
                y = self.new()
                row.append(y)
                a = [prev[j]] if j < len(prev) else []
                if a:
                    self.emit(-a[0], y)
                self.emit(-y, *a, x)
                if j:
                    self.emit(-y, *a, prev[j-1])
                    self.emit(-prev[j-1], -x, y)
                else:
                    self.emit(-x, y)
            if len(prev) == k:
                self.emit(-prev[-1], -x)
            prev = row
        if len(prev) < k:
            self.emit()
        else:
            self.emit(prev[-1])

    def overlap(self, m, p, q, known=()):
        # 0 or 2 joint columns; at an anchored pair exactly two.
        joint = []
        for u in offsets(ALL ^ m):
            x, y = (p | u)+1, (q | u)+1
            if x-1 in self.dead or y-1 in self.dead:
                continue
            t = self.new()
            self.emit(-t, x)
            self.emit(-t, y)
            self.emit(-x, -y, t)
            joint.append(t)
        if not known:
            dummy = self.new()
            joint.extend([dummy, dummy])
        self.exact(joint, 2)

    def build(self, fixed):
        self.dead = {x ^ d for x in fixed for d in SHORT}
        for x in fixed:
            self.emit(x+1)
        for x in sorted(self.dead):
            self.emit(-x-1)
        for u in offsets(ALL ^ 63):
            if u not in fixed:
                self.emit(-u-1, -(u+21)-1)
        # Complete a known corner pair's block: third row at the
        # common column must contain every exclusive column.
        self.done = set()
        for m in CUTS:
            for x, y in combinations(fixed, 2):
                if (x ^ y) & (ALL ^ m):
                    continue
                p, q, w = x & m, y & m, x & (ALL ^ m)
                key = m, p, q
                if key not in self.done:
                    self.done.add(key)
                    self.overlap(m, p, q, True)
                rs = [r for r in offsets(m) if r not in (p,q) and (r|w) not in self.dead]
                for u in offsets(ALL ^ m):
                    if u == w:
                        continue
                    for a,b in ((p,q),(q,p)):
                        if (a|u) in self.dead:
                            continue
                        for r in rs:
                            self.emit(-(a|u)-1, (b|u)+1, -(r|w)-1, (r|u)+1)
        log("anchored", self.count, len(self.done))
        # Every six-coordinate projection is injective. Share seven-site ORs.
        seven, six = {}, {}
        for a, b in combinations(BITS, 2):
            if a not in seven:
                seven[a] = {x: self.group([x+t+1 for t in offsets(a)])
                            for x in offsets(ALL ^ a)}
            six[a|b] = {x: self.group([seven[a][x+t] for t in offsets(b)])
                        for x in offsets(ALL ^ a ^ b)}
        for m in CUTS:
            omit = sum([b for b in BITS if not m & b][:2])
            rest = ALL ^ omit ^ m
            for x in offsets(m):
                self.exact([six[omit][x+t] for t in offsets(rest)], 3)
        log("base", self.top, self.count)

    def inspect(self, C):
        assert len(C) == 768
        equations = []
        bad = 0
        for m in CUTS:
            columns = defaultdict(list)
            for x in C:
                columns[x & (ALL ^ m)].append(x & m)
            assert len(columns) == 256 and all(len(v) == 3 for v in columns.values())
            pairs = defaultdict(list)
            for u, rows in columns.items():
                for pair in combinations(sorted(rows), 2):
                    pairs[pair].append(u)
            for (p,q), us in pairs.items():
                if len(us) != 2:
                    assert (m,p,q) not in self.done
                    self.done.add((m,p,q))
                    self.overlap(m,p,q)
                    bad += 1
                elif m in HALF:
                    u,v = us
                    equations.append((p|u,q|u,p|v,q|v))
        log("model", len(C), "violated pairs", bad)
        return bad, equations


def labels(equations):
    # Sparse elimination over Z/(2^744); choose a pivot dividing its row.
    mod = 1 << 744
    basis = {}
    for a,b,c,d in equations:
        row, rhs = {a:1,b:-1,c:-1,d:1}, mod//2
        while row:
            pivot = min(row, key=lambda i: (row[i] & -row[i], i))
            v = row[pivot] & -row[pivot]
            if rhs % v:
                return None
            scale = pow(row[pivot]//v, -1, mod)
            row = {i:t*scale % mod for i,t in row.items()}
            rhs = rhs*scale % mod
            if pivot not in basis:
                basis[pivot] = v,row,rhs
                break
            w, old, result = basis[pivot]
            if w > v:
                basis[pivot] = v,row,rhs
                w,old,result,v,row,rhs = v,row,rhs,w,old,result
            for i,t in old.items():
                row[i] = (row.get(i,0) - (v//w)*t) % mod
                if not row[i]:
                    del row[i]
            rhs = (rhs - (v//w)*result) % mod
        else:
            if rhs:
                return None
    # After division by the pivot the rows are upper triangular mod 2,
    # but not necessarily triangular over the full ring. Lift one bit at a time.
    z = defaultdict(int)
    order = sorted(basis, reverse=True)
    for bit in range(744):
        for p in order:
            v,row,rhs = basis[p]
            if (v << bit) >= mod:
                continue
            residual = (rhs-sum(t*z[i] for i,t in row.items())) % mod
            assert residual % (v << bit) == 0
            if residual & (v << bit):
                z[p] |= 1 << bit
    assert all((z[a]-z[b]-z[c]+z[d]) % mod == mod//2 for a,b,c,d in equations)
    return z


def save(C,z,name):
    import numpy as np
    from engine.core import Problem
    state = np.zeros((4,)*8, complex)
    for x in C:
        state[tuple((x >> (2*i)) & 3 for i in range(8))] = np.exp(2j*np.pi*(z[x]/(1 << 744)))
    state /= np.linalg.norm(state)
    err = float(Problem(8,4).metrics(state)["max_err"])
    log("metrics", err)
    if err < 0.4641016151377557:
        np.save(HERE/"pending.npy",state)
        os.replace(HERE/"pending.npy",HERE/"best_state.npy")
    if err < 1e-12:
        np.save(HERE/f"HIT-{name}.npy",state)
        (HERE/f"HIT-{name}.json").write_text(json.dumps(dict(max_err=err, bits=744, labels={x:z[x] for x in C})))


def verify(name):
    with Glucose4() as check, (HERE/f"{name}.cnf").open("rb") as f:
        header = next(f).split()
        for line in f:
            check.add_clause(list(map(int,line.split()[:-1])))
        with (HERE/f"{name}.drat").open("rb") as proof, (HERE/f"{name}.rup").open("w") as out:
            n = 0
            while True:
                op = proof.read(1)
                assert op in (b"a",b"d")
                clause = []
                val = shift = 0
                while (byte := proof.read(1)) != b"\0":
                    t = byte[0]
                    val |= (t & 127) << shift
                    if t & 128:
                        shift += 7
                    else:
                        assert 2 <= val <= 2*int(header[2])+1
                        clause.append(-(val >> 1) if val & 1 else val >> 1)
                        val = shift = 0
                assert shift == 0
                if op == b"d":
                    continue
                if check.propagate(assumptions=[-x for x in clause])[0]:
                    raise ValueError(f"not RUP at {n}")
                print(*clause,0,file=out)
                n += 1
                if not clause:
                    log("RUP verified",name,n)
                    return
                check.add_clause(clause)


def run(name,a,end,budget,chunk):
    log("start", name, a, roots(a))
    with Cadical195() as s, (HERE/f"{name}.cnf").open("wb") as out:
        s.configure(dict(elim=0,block=0,condition=0,cover=0,decompose=0))
        s.prfile = (HERE/f"{name}.drat").open("w+b")
        s.prfp = pysolvers.cadical195_tracepr(s.cadical, s.prfile)
        f = Formula(s,out)
        f.build(roots(a))
        stats = s.accum_stats()
        while time.monotonic() < end and stats["conflicts"] < budget:
            s.conf_budget(min(chunk,budget-stats["conflicts"]))
            res = s.solve_limited()
            stats = s.accum_stats()
            log(name,res,stats)
            if res is False:
                break
            if res:
                C = sorted(t-1 for t in s.get_model() if 0 < t <= 65536)
                bad, equations = f.inspect(C)
                if not bad:
                    z = labels(equations)
                    if z is not None:
                        save(C,z,name)
                        return "HIT", stats
                    with (HERE/f"{name}.rejects").open("a") as rec:
                        print(json.dumps(C),file=rec)
                    f.emit(*[-x-1 for x in C])
        else:
            return "open", stats
        f.finish()
        pysolvers.flushpr(s.prfp)
    verify(name)
    return "closed",stats


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds",type=float,default=14280)
    parser.add_argument("--budget",type=int,default=10000000)
    parser.add_argument("--case",type=int)
    parser.add_argument("--chunk",type=int,default=2500)
    parser.add_argument("--audit",action="store_true")
    args = parser.parse_args()
    cases = [*patterns(3),*patterns(4)]
    assert len(cases) == 39
    if args.audit:
        for i,a in enumerate(cases):
            assert all(WT[x^y] >= 3 for x,y in combinations(roots(a),2))
            log("orbit",i,a,roots(a))
        assert labels([(0,1,2,3),(2,3,4,5),(0,1,4,5)]) is None
        assert labels([(0,1,2,3),(2,3,4,5)]) is not None
        log("audit successful",sum(len(a[0]) == 3 for a in cases),sum(len(a[0]) == 4 for a in cases))
        return
    end = START + args.seconds
    for i,a in enumerate(cases):
        if args.case is not None and i != args.case:
            continue
        if time.monotonic() >= end:
            break
        name = f"orbit{i:02}"
        limit = end if args.case is not None else time.monotonic()+(end-time.monotonic())/(39-i)
        try:
            status,stats = run(name,a,limit,args.budget,args.chunk)
            log(name,status,stats)
            if status == "open":
                for ext in ("cnf","drat"):
                    (HERE/f"{name}.{ext}").unlink()
            with (HERE/"notebook.md").open("a") as note:
                print(f"\n- {'Verified (exact RUP)' if status == 'closed' else 'Numerical'}: {name} {status}; {stats}. Reproduce: job command with `--case {i}`.",file=note)
            if status == "HIT":
                break
        except Exception:
            traceback.print_exc(file=LOG)
            log(name,"open, exception")


if __name__ == "__main__":
    main()
