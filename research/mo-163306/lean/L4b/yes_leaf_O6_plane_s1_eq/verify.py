"""Finite necessary-condition check for q=4, |D:E|=2, abelian A, |P|=8192."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "L4" / "yes_leaf_O6_plane_s1_eq"))
from search import lin, span, words


def solutions(square, f, s, twist):
    # Coordinates b1,b2,b3,a,u.  In both families the a coefficient
    # vanishes in every tail; keep the slot for the L4 solver.
    rows = (square, (1,0,0,0,0), (0,2,0,0,0), (0,0,f,s,0), (1,2,twist,0,3))
    for p in words(rows,3,False):
        yield p[5:]


def central():
    counts = Counter()
    for f,s in ((4,1),(4,3),(1,4),(3,4)):
        for q,d in product(range(1,8),repeat=2):
            if q==d:
                continue
            for b3,a in ((0,d),(d,0),(d,d)):
                square = (q,q,b3,a,0)
                for twist in range(8):
                    for l,m,n,c,x,y,_,_,v in solutions(square,f,s,twist):
                        if len(span([x,y,v,16]))!=16 or len(span([c,x,y]))!=4:
                            continue
                        counts["faithful"] += 1
                        if c&3:
                            continue
                        counts["top"] += 1
                        if n not in span([v,16]) or len(span([l,m,n,c,x,y]))!=8:
                            continue
                        m2 = len(span([lin(square,x),lin(square,y)]))
                        n2 = len(span([lin(square,v)]))
                        counts[m2,n2] += 1
                        assert m2!=n2
    return counts


def noncentral():
    counts = Counter()
    for q,twist in product(range(1,8),repeat=2):
        square = (q,q,0,0,0)
        for _,_,_,c,x,y,_,_,v in solutions(square,3,0,twist):
            if len(span([x&3,y&3,v&3]))!=4:
                continue
            counts["spanning"] += 1
            if c&3:
                continue
            m2 = len(span([lin(square,x),lin(square,y)]))
            n2 = len(span([lin(square,v)]))
            counts[m2,n2] += 1
            assert m2!=n2
    return counts


if __name__=="__main__":
    print("central",central())
    print("noncentral",noncentral())
