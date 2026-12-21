"""Extend fixed words only as compelled by transverse cuts and invariant high fibers."""
from collections import defaultdict, Counter
from itertools import product, combinations
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

from period2_gpt62astra_r2 import census

def pi(w):
    a,b,c,d,e,f,g,h = w
    return (d,a,b,c,h,e,f,g)

def turns(x):
    y = pi(x)
    return {x, y, pi(y), pi(pi(y))}

def dup(w):
    a,b,c,d = w
    return (a,b,a,b,c,d,c,d)

def high(w):
    return tuple(a >> 1 for a in w)

def combine(c,d,S):
    return tuple(a if i in S else b for i,(a,b) in enumerate(zip(c,d)))

pairs = ((0,2),(1,3),(4,6),(5,7))
transverse = [set(s) for s in product(*pairs) if 0 in s]
cuts = list(combinations(range(8),4))

class Ext:
    def __init__(self, base):
        self.fixed = {dup(w) for w in base}
        self.pool = IDPool()
        self.ws = {}
        self.clauses = []
        self.sources = Counter()
        for w in self.fixed:
            self.clauses.append([self.label(w)])
        for S in transverse:
            for w in self.fixed:
                options = set()
                for d in self.fixed:
                    if sum(x!=y for x,y in zip(w,d)) < 6:
                        continue
                    if len(self.fixed)==32:
                        highdist = sum((x>>1)!=(y>>1) for x,y in zip(w,d))//2
                        dist = sum(x!=y for x,y in zip(w,d))//2
                        if (highdist,dist) not in ((2,3),(4,4)):
                            continue
                    x = combine(w,d,S)
                    options.add(self.label(x))
                self.clauses.append(sorted(options))
        self.sources["diagonals and matching"] = len(self.clauses)
        # A pi-fixed high pattern has exactly one four-cycle of support.
        for ha,hb in product(range(2),repeat=2):
            options = set()
            for a,b in product(combinations(range(4),2),repeat=2):
                w = tuple((2*ha+int(i in a)) for i in range(4)) + tuple(
                    (2*hb+int(i in b)) for i in range(4))
                if len(turns(w)) == 4:
                    options.add(self.label(w))
            self.clauses.append(sorted(options))
        self.sources["constant high fibers"] = 4
        # For each pi^2-invariant high fiber, every low bit is balanced;
        # four words XOR to zero. If two fixed low words are present and
        # two others are transposed, the latter pair sum to their XOR.
        fibers = defaultdict(list)
        for w in self.fixed:
            fibers[high(w)].append(w)
        for h, fixed in fibers.items():
            if len(fixed) == 4:
                if any(sum(w[i]%2 for w in fixed)!=2 for i in range(8)):
                    self.clauses.append([])
                continue
            assert len(fixed) == 2
            opts = set()
            for z in product(range(2),repeat=8):
                w = tuple(2*a+b for a,b in zip(h,z))
                y = pi(pi(w))
                if y==w:
                    continue
                if any(sum(u[i]%2 for u in [w,y]+fixed)!=2 for i in range(8)):
                    continue
                opts.add(self.label(w))
            self.clauses.append(sorted(opts))
            self.sources["nonconstant invariant high fibers"] += 1
        def caps(groups, desc):
            start = len(self.clauses)
            for vs in groups.values():
                if len(vs) > 2:
                    self.clauses += CardEnc.atmost(vs,2,vpool=self.pool,
                                                  encoding=EncType.seqcounter).clauses
            self.sources[desc] = len(self.clauses)-start
        for S in cuts:
            groups = defaultdict(list)
            for w,v in self.ws.items():
                groups[tuple(w[i] for i in S)].append(v)
            caps(groups,"last cut caps")
        groups = defaultdict(list)
        for w,v in self.ws.items():
            for i,a in enumerate(w):
                groups[(high(w),i,a%2)].append(v)
        caps(groups,"high caps")
        ws = sorted(self.ws)
        for j,w in enumerate(ws):
            for u in ws[:j]:
                if sum(a!=b for a,b in zip(w,u)) < 3:
                    self.clauses.append([-self.ws[w],-self.ws[u]])
    def label(self,w):
        orbit = turns(w)
        v = self.pool.id(min(orbit))
        for u in orbit:
            self.ws[u] = v
        return v
    def solve(self):
        with Solver(name='g4', bootstrap_with=self.clauses) as so:
            so.conf_budget(150)
            for attempt in range(1):
                verdict=so.solve_limited()
                if verdict is not True:
                    return verdict
                pos = {z for z in so.get_model() if z>0}
                curr = {w for w,v in self.ws.items() if v in pos}
                # Three corners oblige a fourth (whether directly modeled or not).
                support = set(curr)
                while True:
                    forced = set()
                    error = False
                    for S in cuts:
                        J = sorted(set(range(8))-set(S))
                        byrow,bycol=defaultdict(set),defaultdict(set)
                        for w in support:
                            r,c=tuple(w[i] for i in S),tuple(w[i] for i in J)
                            byrow[r].add(c)
                            bycol[c].add(r)
                        if any(len(z)>2 for z in byrow.values()):
                            error=True
                            break
                        for r,cs in byrow.items():
                            if len(cs)!=2:
                                continue
                            a,b=cs
                            for t in bycol[a]^bycol[b]:
                                c = a if t not in bycol[a] else b
                                w = [0]*8
                                for i,k in zip(S,t):w[i]=k
                                for i,k in zip(J,c):w[i]=k
                                forced.add(tuple(w))
                    if error or not forced-support:
                        break
                    support.update(forced)
                if not error:
                    print("Partial extension",len(curr),"closure",len(support),flush=True)
                    return True
                so.add_clause([-self.ws[w] for w in curr])
            return None

def main():
    for base,m in census():
        if len(base)!=32:continue
        print("Fixed-word type:",len(base),"orbit",m," ".join(
            ''.join(map(str,w)) for w in base),flush=True)
        e=Ext(base)
        print("Candidate physical words",len(e.ws),"CNF clauses",len(e.clauses),flush=True)
        print("Bounded hybrid screen (None means inconclusive):",e.solve(),flush=True)

if __name__ == '__main__':
    main()
