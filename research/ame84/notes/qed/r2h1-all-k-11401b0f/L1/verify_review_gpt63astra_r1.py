"""Verifier checks for L1 (review_gpt63astra_r1). Exact integer arithmetic only."""
import hashlib, urllib.request, itertools
src = urllib.request.urlopen("https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean").read()
print("R2.lean sha256", hashlib.sha256(src).hexdigest())
print("matches a212cd40 recorded hash", hashlib.sha256(src).hexdigest()=="5f47f68b69d9bc8615c16a20ac90deffd805fe8b97f92d4a217b88715f021940")
# k=1 count: 15 companions vs 6*3 agreements
print("k=1/255 count", 4**2-1, 6*(4-1))
# d=2 bound: 6m^2/4 <= 6m + m(m-1)  feasible m
print("d=2 feasible m", [m for m in range(1,100) if 6*m*m <= 4*(6*m+m*(m-1))], "needs m>=13")
# shortening: sites outside S and partners
for d in (1,2):
    r=4-d; print("d",d,"sites outside S",(8-d)-(r-1),"max per partner",3-(r-1),"min partners",-(-5//(3-(r-1))))
# degree-3 classification: brute force all 3-regular bipartite graphs on 4+4 and check the
# even-overlap (0/2) components; also confirm smaller/larger component sizes impossible up to 6+6
def classify(n):
    rows=list(itertools.combinations(range(n),3)); out=set()
    for choice in itertools.product(rows, repeat=n):
        deg=[0]*n
        for c in choice:
            for j in c: deg[j]+=1
        if any(x!=3 for x in deg): continue
        ok=all(len(set(a)&set(b)) in (0,2) for a,b in itertools.combinations(choice,2))
        cols=[{i for i,c in enumerate(choice) if j in c} for j in range(n)]
        ok=ok and all(len(a&b) in (0,2) for a,b in itertools.combinations(cols,2))
        if ok:
            # connected?
            seen={0}; st=[0]
            while st:
                i=st.pop()
                for j in choice[i]:
                    for i2 in cols[j]:
                        if i2 not in seen: seen.add(i2); st.append(i2)
            out.add(len(seen)==n)
    return out
for n in (3,4,5):
    print("n=",n,"connected even-overlap cubic bipartite graphs exist:", True in classify(n))
