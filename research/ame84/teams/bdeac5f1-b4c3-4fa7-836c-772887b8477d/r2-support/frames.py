"""Orderly generation of binary period subgroups, including deficient sites."""
import os
import sys
from pathlib import Path
from itertools import combinations
from collections import Counter
import time
import sqlite3
import numpy as np

OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(OUT/"vendor"))
os.environ["MPLCONFIGDIR"] = str(OUT)
from igraph import Graph


def catalogue(d):
    points = range(1, 1 << d)
    lines = sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(points,2)})
    spaces = [()] + [(x,) for x in points] + lines
    graph = Graph(len(spaces), [(i,x) for i in range(1 << d,len(spaces)) for x in spaces[i]])
    colours = [0]+[10]*len(points)+[20]*len(lines)
    covers = [sum(1 << (a-1) for a in points if any((a & x).bit_count()%2 for x in space))
              for space in spaces]
    full = (1 << len(points))-1
    pairs = [sum(1 << j for j,line in enumerate(lines)
                 if any(v & (1 << (x-1)) for x in line)) for v in covers]
    allpairs = (1 << len(lines))-1
    seen = [set() for _ in range(9)]

    def rec(seq, loads, unions):
        if len(seq) == 8:
            rows = [sum(((x >> j)&1) << (2*i+k) for i,t in enumerate(seq)
                        for k,x in enumerate(spaces[t][:2])) for j in range(d)]
            yield rows
            return
        # Orbit representatives for a possible extra column.
        gens = graph.automorphism_group(color=colours)
        used = set()
        for i in reversed(range(len(spaces))):
            if i in used:
                continue
            todo = [i]
            used.add(i)
            while todo:
                t = todo.pop()
                for g in gens:
                    if g[t] not in used:
                        used.add(g[t])
                        todo.append(g[t])
            v = covers[i]
            newloads = [m | (v & p) for m,p in zip(loads,[full]+loads)]
            # A one-space needs >=3 occupied sites, a two-space >=5.
            if len(seq)>=5 and newloads[len(seq)-5] != full:
                continue
            newunions = [m | (pairs[i] & p) for m,p in zip(unions,[allpairs]+unions)]
            if len(seq)>=3 and newunions[len(seq)-3] != allpairs:
                continue
            colours[i] += 1
            perm = graph.canonical_permutation(color=colours)
            # Order points canonically, then use the first independent basis.
            change = {0:0}
            for x in perm:
                if x not in points:
                    continue
                if x not in change:
                    change.update({y^x:z+len(change) for y,z in change.items()})
                if len(change)==1 << d:
                    break
            child = seq+(i,)
            key = b"".join(sorted(bytes(sorted(change[x] for x in spaces[t])).ljust(3,b"\0")
                                  for t in child))
            if key not in seen[len(child)]:
                seen[len(child)].add(key)
                yield from rec(child,newloads,newunions)
            colours[i] -= 1
    yield from rec((), [0]*3,[0]*5)


def build(s, stop):
    db = sqlite3.connect(OUT/"frames.db")
    db.execute("CREATE TABLE IF NOT EXISTS frame(d INTEGER, basis TEXT, priority INTEGER, status TEXT DEFAULT 'unknown', PRIMARY KEY(d,basis))")
    db.execute("CREATE TABLE IF NOT EXISTS frontier(d INTEGER PRIMARY KEY, generated INTEGER, complete INTEGER)")
    db.execute("PRAGMA temp_store=MEMORY")
    for d in (0,1,2,3,5,4):
        if db.execute("SELECT 1 FROM frontier WHERE d=? AND complete=1",(d,)).fetchone():
            continue
        n = 0
        deadline = (stop+time.monotonic())/2 if d==5 else stop
        for rows in catalogue(d):
            n += 1
            weights = s.weight[s.span(rows)[1:]]
            assert np.all(weights>=3)
            priority = int(10*(weights==3).sum()+(weights==4).sum())
            db.execute("INSERT OR IGNORE INTO frame(d,basis,priority) VALUES(?,?,?)",
                       (d,",".join(map(str,rows)),priority))
            if n%500 == 0 or time.monotonic()>=deadline:
                db.execute("INSERT OR REPLACE INTO frontier VALUES(?,?,0)",(d,n))
                db.commit()
                s.log(d=d,generated=n,complete=False)
                if time.monotonic()>=deadline:
                    break
        else:
            db.execute("INSERT OR REPLACE INTO frontier VALUES(?,?,1)",(d,n))
            db.commit()
            s.log(d=d,generated=n,complete=True)
            continue
        if time.monotonic()>=stop:
            break
    return db


def report(s, db):
    for d in range(6):
        bins = Counter(dict(db.execute("SELECT status,count(*) FROM frame WHERE d=? GROUP BY status",(d,))))
        frontier = db.execute("SELECT generated,complete FROM frontier WHERE d=?",(d,)).fetchone()
        s.log(d=d, frames=sum(bins.values()), SAT=bins["SAT"], checked_UNSAT=bins["checked_UNSAT"],
              unknown=bins["unknown"]+bins["timeout"]+bins["unchecked"], detail=dict(bins),
              frontier=frontier)


def unresolved(d):
    """Exact lazy list including any unfinished suffix, even after a hard kill."""
    db = sqlite3.connect(OUT/"frames.db")
    try:
        for rows in catalogue(d):
            result = db.execute("SELECT status FROM frame WHERE d=? AND basis=?",
                                (d,",".join(map(str,rows)))).fetchone()
            status = result[0] if result else "not_generated"
            if status not in {"empty_side","no_rectangle","no_disjoint","checked_UNSAT"}:
                yield rows,status
    finally:
        db.close()
