SizeScreen([3000,24]);;
Five:=function()
  local k,w,b,p,q,M,N,h,i,j,ims,l,s,pq,got,ker,sub,u,v,e,t;
  k:=GF(2); w:=k^5; b:=CanonicalBasis(w); p:=NullMat(5,5,k);
  p[1]:=b[4]; p[2]:=b[5];
  got:=[]; i:=0; j:=0;
  for sub in Subspaces(w,2) do
    M:=BasisVectors(Basis(sub)); N:=BasisVectors(Basis(Subspace(w,NullspaceMat(TransposedMat(M)))));
    ker:=Filtered(Elements(Subspace(w,N)),a->not IsZero(a));
    for u in ker do for v in ker do
      if u=v then continue; fi;
      q:=TransposedMat([u,v])*M;
      i:=i+1;
      if q*p<>p*q or RankMat(p+q+p*q)<>2 then continue; fi;
      ims:=Concatenation(p,q); l:=RankMat(ims);
      for h in Filtered(Elements(w),a->not IsZero(a) and IsZero(ims*a)) do
        e:=NullspaceMat(TransposedMat([h]));
        if ForAny([p,q,p+q+p*q],a->IsZero(e*a)) then continue; fi;
        s:=RankMat(Concatenation(e*p,e*q)); pq:=RankMat(p*q);
        AddSet(got,[l,s,pq]); j:=j+1;
        if l=3 and s=2 then
          if pq<>0 or Number([p,q,p+q],a->RankMat(Concatenation(e*p,e*q,a))=2)<>1 then Error("8"); fi;
        elif l=3 and s=1 then
          t:=First(Elements(w),a->not IsZero(a*h));
          if pq<>1 or RankMat([t,t*p,t*q,t*p*q])<>4 then Error("7"); fi;
        elif l=2 and s=2 and pq<>0 then Error("plane"); fi;
      od;
    od; od;
  od;
  Print("rank-two square-zero differences=",i," marked pairs=",j," profiles=",got,"\n");
end;;
Tensor:=function()
  local k,v,w,mats,D,Q,A,B,C,g,t,p,l,a,x,c,n;
  k:=GF(2); v:=k^2; w:=Elements(v);
  mats:=Tuples(w,2); n:=0; c:=0;
  for A in mats do for B in mats do
    D:=[A,B,A+B];
    if RankMat(Concatenation(A,B))<>2 or ForAny(D,IsZero) then continue; fi;
    for C in mats do
      if ForAll(D,g->ForAll(w,t->IsZero((t*g)*(t*C)))) and not IsZero(C) then Error("alternating"); fi;
      if ForAll(D,g->ForAll(w,t->IsZero((t*g)*(t*C)))) then n:=n+1; fi;
    od;
    for l in Filtered(w,u->not IsZero(u)) do
      if Number(D,g->not IsZero(g*l))<2 then Error("line span"); fi;
      for p in Filtered(w,u->not IsZero(u)) do
        a:=First(w,u->not IsZero(u*p));
        if ForAll(D,g->ForAll(Filtered(w,u->IsZero(u*p)),t->IsZero(t*g*l))) then
          if Number(D,g->not IsZero(a*g*l))<>2 then Error("scalar image"); fi;
          c:=c+1;
        fi;
      od;
    od;
  od; od;
  Print("restricted spanning pairs=",n," scalar hyperplane tests=",c,"\n");
  for Q in mats do for A in mats do
    if RankMat(Q)=2 and ForAll(w,x->IsZero((x*Q)*(x*A))) and RankMat(A)=1 then Error("alternating rank"); fi;
  od; od;
end;;
Five();
Tensor();
Print("DONE planes\n");
QUIT;
