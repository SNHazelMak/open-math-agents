"""Generate and verify finite-field dual rows for the 512-support exclusion."""
from itertools import combinations
from collections import defaultdict, Counter
from pathlib import Path
import json
from opposite_gpt62astra_r2 import main
from rectangle_core_gpt62astra_r2 import allowed,sub,high
from joint_gpt62astra_r2 import opposite,prune

def pi(w):
    a,b,c,d,e,f,g,h=w
    return d,a,b,c,h,e,f,g

def shifts(w):return [w,pi(w),pi(pi(w)),pi(pi(pi(w)))]

def cutmask(C):return sum(1<<j for j in C)

def generate():
    base,op=main()
    initial,fix=allowed(set(base))
    cases=[]
    for words in op:
        F=fix|{opposite(w) for w in words}
        cuts=list(combinations(range(8),4))
        W,F=prune(initial,F)
        ids={w:i for i,w in enumerate(sorted(set(min(shifts(w)) for w in W-F)))}
        n=len(ids); eq={}
        def display(w,mask):
            if mask<256:return sub(w,[i for i in range(8) if mask>>i&1])
            return 2*sum((a>>1)<<i for i,a in enumerate(w))+(w[mask-256]&1)
        for mask in [cutmask(C) for C in cuts]+list(range(256,264)):
            g=[[] for _ in range(256 if mask<256 else 512)]
            counted=Counter(display(w,mask) for w in F)
            for w in W-F:g[display(w,mask)].append(ids[min(shifts(w))])
            for v,ls in enumerate(g):
                if mask>=256 and (v>>1).bit_count()%2:continue
                cc=Counter(ls);b=(2-counted[v])%3
                x=sum(1<<i for i,k in cc.items() if k%3==1)+(int(b==1)<<n)
                y=sum(1<<i for i,k in cc.items() if k%3==2)+(int(b==2)<<n)
                if x|y:eq.setdefault((x,y),(mask,v))
        def add(a,b):
            x,y=a;z,t=b; u=~(x|y);v=~(z|t)
            return (u&z)|(x&v)|(y&t),(u&t)|(y&v)|(x&z)
        piv={};mask=(1<<n)-1; rows=sorted(eq,key=lambda a:((a[0]|a[1]).bit_count(),eq[a]))
        for j,r in enumerate(rows):
            vec=r; combo=(1<<j,0)
            while (q:=(vec[0]|vec[1])&mask):
                i=q&-q
                if i not in piv:
                    piv[i]=(vec,combo) if vec[0]&i else (vec[::-1],combo[::-1])
                    break
                u,v=piv[i]
                if vec[0]&i:u,v=u[::-1],v[::-1]
                vec=add(vec,u);combo=add(combo,v)
            else:
                if any(vec):
                    if vec[1]:combo=combo[::-1]
                    chk=(0,0);terms=[]
                    for k,u in enumerate(rows):
                        if combo[0]>>k&1:chk=add(chk,u);s=1
                        elif combo[1]>>k&1:chk=add(chk,u[::-1]);s=2
                        else:continue
                        terms.append((*eq[u],s))
                    assert chk==(1<<n,0)
                    print("cert",len(cases),len(W),len(ids),len(terms),flush=True)
                    cases.append({"opposite":["".join(map(str,w)) for w in sorted(words)],"dual":terms})
                    break
        else:
            raise RuntimeError("No direct-saturation certificate for this case")
    assert len(cases)==16
    path=Path(__file__).with_name('cert512_gpt62astra_r2.json')
    path.write_text(json.dumps(cases,separators=(',',':'))+'\n',encoding='ascii')

if __name__=="__main__":generate()
