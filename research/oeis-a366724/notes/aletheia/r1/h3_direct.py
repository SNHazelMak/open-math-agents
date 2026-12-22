"""Direct brute force of H3 exactly as stated in Lean, for small k, plus reformulation checks:
 (a) Lean point set == {p(m): 0<=m<=N};  (b) Lean bound B(k,j) == p(T(j)-1) for j<=k-1, and B(k,k) >= p(N);
 (c) no (k,j,t,m) satisfies the Lean hypothesis."""
import sys
T=lambda n:n*(n+1)//2
def S(k,r): return sum(s*(k+1-s) for s in range(r))
Kmax=int(sys.argv[1]); bad=0
for k in range(2,Kmax+1):
    K=k+1; N=T(k-1)+1
    pts={0}|{S(k,jp)+(r+1)*(k+1-jp) for jp in range(1,k) for r in range(jp)}|{S(k,k)+1}
    # p(m)
    g=[0]; r=1
    for m in range(1,N+1):
        while not (T(r-1)<m<=T(r)): r+=1
        g.append(K-r)
    p=[0]
    for m in range(1,N+1): p.append(p[-1]+g[m])
    if pts!=set(p): print('pointset mismatch',k); bad+=1
    for j in range(2,k+1):
        B=S(k,j)+(j-1)*(k+1-j)
        if j<=k-1 and B!=p[T(j)-1]: print('bound mismatch',k,j); bad+=1
        if j==k and B<p[N]: print('bound k',k); bad+=1
        for t in range(B+1):
            for m in range(1,t//j+1 if j else 1):
                if all(i*m<=t and (t-i*m) in pts for i in range(j+1)):
                    print('H3 counterexample',k,j,t,m); bad+=1
print('bad',bad)
