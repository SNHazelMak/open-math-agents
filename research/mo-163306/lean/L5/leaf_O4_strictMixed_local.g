SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# A nonzero fourth-term control for the abelian supplement test.
L5Fourth := function()
  local P,B,N,F,L,r,s,c,b,G,H,O;
  P:=DirectProduct(DihedralGroup(32),CyclicGroup(2));
  r:=Image(Embedding(P,1),First(AsList(Source(Embedding(P,1))),x->Order(x)=16));
  s:=Image(Embedding(P,1),First(AsList(Source(Embedding(P,1))),x->Order(x)=2 and not IsOne(x)));
  if s=r^8 then
    s:=First(AsList(Image(Embedding(P,1))),x->Order(x)=2 and x<>r^8);
  fi;
  c:=First(AsList(Image(Embedding(P,2))),x->Order(x)=2);
  B:=Subgroup(P,[r,c]); N:=Subgroup(P,[r^2,s]);
  F:=X->CommutatorSubgroup(CommutatorSubgroup(DerivedSubgroup(X),X),X);
  O:=[];
  for b in [c,r,r*c] do
    G:=ClosureGroup(N,b);
    H:=NormalClosure(G,Subgroup(G,[b]));
    L:=CommutatorSubgroup(CommutatorSubgroup(CommutatorSubgroup(H,N),N),N);
    if F(G)<>ClosureGroup(F(N),L) then Error("fourth"); fi;
    Add(O,Size(L));
  od;
  if O<>[1,2,2] or Size(F(P))<>2 then Error("control"); fi;
  Print("D32 x C2: fourth extras ",O,"\n");
end;;
L5Fourth();

L5Linear := function()
  local f,v,a,b,c,d,x,y,z,p,q,w,num,g,h,n,t,u,r,mask,j,k,M,Id,off,mat,A,G,good;
  f:=GF(2); z:=Zero(f); v:=Elements(f); num:=0;
  # Surjective rho, rank d=1: all columns of the two odd operators mod z.
  for a in v do for b in v do for x in v do for y in v do for n in v do
    t:=a*x+b*y;
    if a*n+(1+b)*t<>a*(n+(a+b)*x) then Error("odd correction"); fi;
    if n=(a+b)*x then
      mat:=[[x,y],[x,x],[x,y],[n,t]];
      if x=z and y<>z and RankMat(mat)<>1 then Error("weak"); fi;
      if x<>z and y=z and RankMat(mat)<>2 then Error("strong"); fi;
    fi;
    num:=num+1;
  od;od;od;od;od;
  Print("rank-one doubling, surjective rho: ",num," columns\n");
  # j2=r=1, d rho=0, a=k: first four maps must be zero or identical mod z.
  p:=List([0..7],i->List([1..3],j->(QuoInt(i,2^(j-1)) mod 2)*One(f)));
  q:=p[1]; good:=0;
  for a in p do for b in p do for c in p do
    if c=q then continue; fi;
    mat:=Set([[a,q],[b,q],[q,b],[c,a],[q,q]]);
    if Length(mat)>2 then continue; fi;
    if a<>q or b<>q then Error("mod z"); fi;
    good:=good+1;
  od;od;od;
  Print("mod-z pencil controls: ",good,"\n");
  # Every binary two-by-two endomorphism, with an order-three multiplication G.
  G:=[[0,1],[1,1]]*One(f); Id:=G+G^2; num:=0;
  for a in v do for b in v do for c in v do for d in v do
    A:=[[a,b],[c,d]]; off:=G*A+A*G;
    if not A+A^2 in [0*Id,Id,off,off+Id] then Error("field"); fi;
    num:=num+1;
  od;od;od;od;
  Print("field corrections: ",num,"\n");
  # Distinct scalar s,z: injective linear maps on the plane have no
  # common value on a given direction when their sum is also injective.
  good:=0;
  for a in p do for b in p do for c in p do for d in p do
    if RankMat([a,b])=2 and RankMat([c,d])=2 and RankMat([a+c,b+d])=2 then
      if a=c or b=d or a+b=c+d then Error("two-plane"); fi;
      good:=good+1;
    fi;
  od;od;od;od;
  Print("pairs with injective sum: ",good,"\n");
end;;
L5Linear();

# Centralizer estimate for an enlargement of the CD top. Enumerate all
# nonabelian groups through order 32 and sample the even-numbered order-64
# families at a fixed stride. Each Y here plays the role of N.
L5Top := function()
  local n,i,Y,subs,c,m,J,C,T,cnt;
  cnt:=0;
  for n in [8,16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if n=64 and i mod 32<>2 then continue; fi;
      Y:=SmallGroup(n,i); if IsAbelian(Y) then continue; fi;
      subs:=NormalSubgroups(Y);
      c:=List(subs,X->Size(X)*Size(Centralizer(Y,X)));
      m:=Maximum(c);
      J:=First(subs,X->Size(X)=Maximum(List(Filtered([1..Length(c)],j->c[j]=m),j->Size(subs[j]))) and
                       Size(X)*Size(Centralizer(Y,X))=m);
      C:=Centralizer(Y,J);
      for T in subs do
        if IsSubgroup(J,T) then continue; fi;
        if Index(C,Centralizer(C,T))<2*Index(T,Intersection(J,T)) then Error("strict top"); fi;
        cnt:=cnt+1;
      od;
    od;
  od;
  Print("CD top strict enlargements: ",cnt,"\n");
end;;
L5Top();

L5Field := function()
  local f,v,F,A,a,b,c,d,num,z,g,D,w,idx;
  f:=GF(2); v:=Elements(f); g:=[[0,1],[1,1]]*One(f); num:=0;
  D:=Filtered(AsList(f^2),x->not IsZero(x));
  for a in v do for b in v do for c in v do for d in v do
    A:=[[a,b],[c,d]]; F:=g*A+A*g;
    if not IsZero(F) and (F^2<>g+g^2 or F=g+g^2) then Error("field involution"); fi;
    for z in D do
      # If the derived action moves T, constant ranks modulo z on its
      # three columns would force absorption into the common base.
      idx:=Set(D,x->RankMat([z,x*F]));
      if not IsZero(F) and Length(idx)=1 then Error("derived"); fi;
      if ForAll(D,x->RankMat([z,x+x*F])=1) or IsZero(F) then
        if Length(Set(D,x->RankMat([z,x,x*F])))=1 then Error("Frattini"); fi;
      fi;
      num:=num+1;
    od;
  od;od;od;od;
  Print("field correction / z controls: ",num,"\n");
end;;
L5Field();

L5Split := function()
  local f,v,a,b,c,d,A,O,g,Id,S,cnt,X,y,chi;
  f:=GF(2); v:=Elements(f); Id:=IdentityMat(2,f);
  g:=[[1,0],[0,0]]*One(f); cnt:=0;
  for a in v do for b in v do for c in v do for d in v do
    A:=[[a,b],[c,d]]; O:=g*A+A*g; S:=A+A^2;
    if S<>b*c*Id+(1+a+d)*O then Error("split identity"); fi;
    if not IsZero(S) and S<>O then
      if IsZero(b*c) then Error("split odd correction"); fi;
      cnt:=cnt+1;
    fi;
  od;od;od;od;
  if cnt<>4 then Error("split count"); fi;
  Print("split matrices without scalar correction: ",cnt,"\n");
  # First column of the split operator is an eigenvector when rho(T)
  # lies on the first axis. Also test the remaining transvection column
  # when nu(T) alone is nonzero.
  for a in v do for b in v do for d in v do
    A:=[[a,b],[0,d*One(f)]]*One(f);
    X:=[1,0]*One(f);
    if not IsZero((A+A^2)*X) then Error("axis"); fi;
    y:=[0,1]*One(f);
    for chi in v do
      if not IsZero(y*((1+A[2][2])*(A*y+chi*X))) then Error("other axis"); fi;
    od;
  od;od;od;
end;;
L5Split();

L5Sandwich := function()
  local F,M,D,U,A,B,S,nn,n,i,cnt,idx,G,r,s;
  F:=FrattiniSubgroup; cnt:=[0,0,0];
  for n in [16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if n=64 and i mod 19<>1 then continue; fi;
      M:=SmallGroup(n,i); if IsAbelian(M) then continue; fi;
      U:=Centre(M); nn:=NormalSubgroups(M);
      for D in Filtered(nn,X->Index(M,X)=4 and IsSubgroup(X,F(M))) do
        A:=F(D);
        for B in Filtered(nn,X->IsAbelian(X) and IsSubgroup(X,U) and Size(ClosureGroup(X,D))=n) do
          S:=ClosureGroup(ClosureGroup(U,F(B)),CommutatorSubgroup(B,M));
          if F(M)<>ClosureGroup(A,Intersection(S,F(M))) then Error("kernel Frattini"); fi;
          if Index(F(M),A)*Size(Intersection(S,A))<>Index(S,U)*Size(Intersection(U,F(M))) then
            Error("index formula");
          fi;
          idx:=Index(S,U);
          if idx in [1,2,4] then cnt[Position([1,2,4],idx)]:=cnt[Position([1,2,4],idx)]+1; fi;
        od;
      od;
    od;
  od;
  Print("kernel index formula [1,2,4]: ",cnt,"\n");
  G:=DihedralGroup(16); r:=First(AsList(G),x->Order(x)=8);
  s:=First(AsList(G),x->Order(x)=2 and x<>r^4);
  M:=DirectProduct(G,G); U:=Centre(M);
  B:=Subgroup(M,List([1,2],i->Image(Embedding(M,i),r)));
  D:=Subgroup(M,Concatenation(List([1,2],i->List([r^2,s],x->Image(Embedding(M,i),x)))));
  S:=ClosureGroup(ClosureGroup(U,F(B)),CommutatorSubgroup(B,M)); A:=F(D);
  if Index(S,U)<>4 or Index(F(M),A)*Size(Intersection(S,A))<>4*Size(Intersection(U,F(M))) then
    Error("split example");
  fi;
  Print("D16 x D16 index-four control: ",Index(S,U),"\n");
end;;
L5Sandwich();

L5Deep := function()
  local F,K,Q,n,i,N,D,t,A,W,m,cnt;
  F:=FrattiniSubgroup; K:=X->F(F(X)); Q:=X->CommutatorSubgroup(F(X),X); cnt:=0;
  for n in [16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if n=64 and i mod 11<>1 then continue; fi;
      N:=SmallGroup(n,i); W:=Centre(N);
      if IsAbelian(N) or not IsElementaryAbelian(W) then continue; fi;
      for D in Filtered(NormalSubgroups(N),X->Index(N,X)=4 and IsCyclic(N/X)) do
        A:=F(D);
        if not IsSubgroup(ClosureGroup(A,W),DerivedSubgroup(N)) then continue; fi;
        if not IsSubgroup(ClosureGroup(Q(D),K(D)),Q(N)) then Error("deep Q"); fi;
        if not IsAbelian(F(N)) then continue; fi;
        t:=First(AsList(N),x->not (x^2 in D));
        if K(N)<>ClosureGroup(K(D),t^4) then Error("deep K"); fi;
        cnt:=cnt+1;
      od;
    od;
  od;
  Print("deep cyclic-extension controls: ",cnt,"\n");
end;;
L5Deep();
QUIT;
