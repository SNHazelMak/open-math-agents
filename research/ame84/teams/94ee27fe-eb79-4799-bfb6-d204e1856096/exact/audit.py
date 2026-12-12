"""Census orbit-mass check and exact Fourier diagnostic for squared moduli."""
from collections import Counter
import json
from census import HERE, Census, np, r, store
from phase import layout, ONES, ALL


def main():
    c=Census()
    rows=[json.loads(line) for line in (HERE/'classes.jsonl').read_text().splitlines()]
    assert len({k for row in rows for k in row['forms']}) == sum(len(row['forms']) for row in rows)
    roots=set(c.cs.rep_ranks)
    mass=0
    diag=Counter()
    survivors={}
    for row in rows:
        for key in row['forms']:
            ranks=c.rank[c.decode(key)[3:]]
            imgs=c.per[:,ranks]
            imgs.sort(axis=1)
            stab=int(np.all(imgs==ranks,axis=1).sum())
            n=int((imgs[:,0]==ranks[0]).sum())
            assert ranks[0] in roots and stab and n%stab==0
            mass+=n//stab
        cuts=layout(c.g,row['conf'])
        allow=ALL
        for a,b,_ in cuts.values():
            allow &= ONES[a] | ONES[b]
        diag[allow.bit_count()]+=1
        if allow:
            survivors[row['key']]=allow.bit_count()
    store('mass_diagonal.json', dict(dfs_mass=mass, diagonal_free_frequency_histogram=dict(diag),
                                      classes_with_nonconstant_diagonal=survivors))
    print('mass:',mass,'diagonals:',diag,flush=True)


if __name__=='__main__':
    main()
