import os,re,sys
out=r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861\search\out"
d=r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861\aletheia\g10"
def isprime(x):
    if x<2: return False
    i=2
    while i*i<=x:
        if x%i==0: return False
        i+=1
    return True
nrs={};cover={};rows={}
for fn in os.listdir(out):
    m=re.fullmatch(r"nr_(\d+)\.txt",fn)
    if m: nrs[int(m.group(1))]=int(open(os.path.join(out,fn)).read().split()[0])
    m=re.fullmatch(r"ag_(\d+)_(\d+)\.txt",fn)
    if m:
        for line in open(os.path.join(out,fn)):
            p=line.split()
            if len(p)<7: continue
            rows[(int(p[0]),int(p[1]))]=(p[2],int(p[3]))
# coverage of rows (not .done) for n<=511
missing=[]
for n in range(1,512):
    if n not in nrs: missing.append((n,'nr')); continue
    for i in range(1,nrs[n]+1):
        if (n,i) not in rows: missing.append((n,i))
print("missing rows <=511:",len(missing),missing[:10])
gap=[];eq=[];down=[];allup=[]
for (n,i),(f,s) in rows.items():
    if n>511 or f not in('ok','big'): continue
    if s%n==0 and isprime(s//n):
        allup.append((n,i,s,s//n))
        if s>511: gap.append((n,i,s,s//n))
    if n%s==0 and isprime(n//s): down.append((n,i,s))
    if s==n: eq.append((n,i))
gap.sort();allup.sort()
print("p|G| rows n<=511:",len(allup)," with s>511:",len(gap))
print("down:",sorted(down))
ref=set()
for line in open(os.path.join(d,"O3_gap_ids.txt")):
    p=line.split()
    if len(p)>=4: ref.add((int(p[0]),int(p[1]),int(p[2]),int(p[3])))
refle=set(x for x in ref if x[0]<=511)
print("ref rows:",len(ref)," ref<=511:",len(refle))
print("mine-ref:",sorted(set(gap)-refle)[:20], len(set(gap)-refle))
print("ref-mine:",sorted(refle-set(gap))[:20], len(refle-set(gap)))
# n<=511 with flags big having s unknown? any big with s==0?
print("big s==0:",sum(1 for (n,i),(f,s) in rows.items() if n<=511 and f=='big' and s==0))
with open(os.path.join(d,"O3_ver1_gap_mine.txt"),"w") as fh:
    for r in gap: fh.write("%d %d %d %d\n"%r)
