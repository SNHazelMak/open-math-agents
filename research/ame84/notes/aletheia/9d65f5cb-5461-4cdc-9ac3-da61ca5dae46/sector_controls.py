"""Genuine literal-sector controls for all large-reduction projector equations."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"qed"/"twisted-44-nogo-96644ba6"/"L3"))
import transport_verify_r1 as old


def main():
    cases={(s,):v for s,v in old.SINGLES.items()} | old.PAIRS
    ht=[]
    counts=Counter()
    for bad,code in cases.items():
        rows=old.matrix(code)
        pars=old.twist(rows,old.graph_phases(rows),3)
        fails=set()
        pattern=set()
        for k in (1,2,3,4):
            for S in combinations(range(8),k):
                mask=sum(3<<(2*j) for j in S)
                rank=old.rank([r&~mask for j,r in enumerate(rows) if mask>>j&1])
                if k<4:
                    assert rank==2*k
                elif rank<8:
                    fails.add(old.site_rep("".join(str(old.LABELS[j]) for j in S)))
                    pattern.add(tuple(sorted(sum(j in S for j in pair) for pair in ((0,2),(4,6),(1,3),(5,7)))))
        assert fails==set(bad)
        # A low-weight L label is on at most two complete pairs; a weight-4
        # G label uses one D on each of four pairs. Both patterns must be flat
        # or contain only a smaller flat support. Basis changes are onsite.
        covers=not {(0,0,2,2),(1,1,1,1)}.intersection(pattern)
        if covers:
            ht.append(",".join(bad))
        counts[tuple(sorted(pattern))]+=1
        print(",".join(bad), "literal twist params",pars,"1/2/3-marginals flat; failed patterns",sorted(pattern))
    print("Genuine H-low-weight + all 5/6/7 projector controls:",ht)
    assert len(cases)==12 and len(ht)>0
    # Character 3 means i^3=-i. Enumerate the nine-orbit subsystems rather
    # than extrapolating from independent per-cut witnesses.
    for subset in combinations(old.TESTS,9):
        assert any(not set(subset).intersection(bad) for bad in cases)
    print("All 220 nine-orbit subsystems have one common normalized 3-uniform sector control.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
