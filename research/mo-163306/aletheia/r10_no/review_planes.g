SizeScreen([4000,24]);;
CheckPlane:=function(r)
  local pts,perm,d,t,e,h,k,x,y,P,D,N,M,F,H,X,A,T,K,R,I,g,G,C,v,obs;
  # Right multiplication on x^i y^j t^a d^b e^c h^p k^q in an order-1024
  # P/J model.  The kernels are NOT isomorphic; test only local identities.
  pts:=Cartesian([0..1],[0..1],[0..3],[0..7],[0..1],[0..1],[0..1]);
  perm:=func->PermList(List(pts,z->PositionSorted(pts,CallFuncList(func,z))));
  d:=perm({i,j,a,b,c,p,q}->[i,j,a,(b+1) mod 8,c,p,q]);
  t:=perm({i,j,a,b,c,p,q}->[i,j,(a+1) mod 4,(b+4*c+2*QuoInt(a+1,4)) mod 8,(b+c) mod 2,p,q]);
  e:=perm({i,j,a,b,c,p,q}->[i,j,a,b,1-c,p,q]);
  h:=perm({i,j,a,b,c,p,q}->[i,j,a,b,c,1-p,q]);
  k:=perm({i,j,a,b,c,p,q}->[i,j,a,b,c,p,1-q]);
  x:=perm({i,j,a,b,c,p,q}->[1-i,j,a,b,c,(p+b) mod 2,(q+(r-1)*a) mod 2]);
  y:=perm({i,j,a,b,c,p,q}->[i,1-j,a,b,c,(p+(r-1)*a) mod 2,(q+b+(r-1)*a) mod 2]);
  P:=Group(d,t,e,h,k,x,y); D:=Group(d,e,h,k);
  M:=ClosureGroup(D,[x,y]); N:=ClosureGroup(D,t);
  F:=DerivedSubgroup(N); H:=DerivedSubgroup(M); X:=DerivedSubgroup(P);
  A:=FrattiniSubgroup(M);
  R:=z->ClosureGroup(FrattiniSubgroup(DerivedSubgroup(z)),CommutatorSubgroup(DerivedSubgroup(z),z));
  K:=R(N); T:=Intersection(A,F);
  if Size(P)<>1024 or AbelianInvariants(N)<>[2,2,2,8] or AbelianInvariants(M)<>AbelianInvariants(N)
     or AbelianInvariants(D/F)<>[2,2,4] or AbelianInvariants(D/H)<>[2,8]
     or F<>Group(d^4,e) or H<>Group(h,k) or X<>ClosureGroup(F,H)
     or T<>Group(d^4) or T<>K or not IsTrivial(R(M)) or not IsSubgroup(Centre(P),T)
     or t^4<>d^2 or not d^2 in Centre(P) or Comm(d,t)<>e then Error("joint quotient model"); fi;
  obs:=0;
  for v in [x,y,x*y] do
    G:=ClosureGroup(N,v); C:=DerivedSubgroup(G); I:=Intersection(C,H);
    if Index(C,F)<>2^r or C<>ClosureGroup(I,F) or Size(I)<>2^r or
       R(G)<>ClosureGroup(K,ClosureGroup(CommutatorSubgroup(I,N),FrattiniSubgroup(I))) then
      Error("lifted plane"); fi;
    for g in Filtered(Elements(G),z->not z in N and Order(z)=2) do
      obs:=obs+1;
      if not (g*v^-1 in ClosureGroup(X,[t^2,d])) or not Comm(d,g) in ClosureGroup(H,T)
         or not Comm(d,g)^g=Comm(d,g)^-1 or not Comm(t,g)^g=Comm(t,g)^-1 then Error("lift"); fi;
    od;
  od;
  Print("P/J order=",Size(P)," r=",r," exterior lifts=",obs," class M,N=",NilpotencyClassOfGroup(M),",",NilpotencyClassOfGroup(N),"\n");
end;;
CheckPlane(1); CheckPlane(2);
CheckBinary:=function()
  local p,q,k,w,a,b,t,n,g,forms,m,x,y;
  n:=0;
  for p in Tuples([0,1],2) do
    q:=[p[1],p[2],(p[1]+p[2]) mod 2];
    for k in Tuples([0,1],3) do
      w:=List([1..3],i->k[i]*q[i]);
      if w[1]=w[3] and w[2]=w[3] and w[1]<>0 then Error("tensor"); fi;
      n:=n+1;
    od;
  od;
  forms:=[];
  for t in Tuples([0,1],6) do
    a:=NullMat(4,4,GF(2)); g:=1;
    for x in [1..3] do for y in [x+1..4] do
      a[x][y]:=t[g]*Z(2); a[y][x]:=a[x][y]; g:=g+1;
    od; od;
    if RankMat(a)=2 then Add(forms,a); fi;
  od;
  m:=0;
  for a in forms do for b in forms do
    if RankMat(a+b)=2 then
      if RankMat(Concatenation(a,b))<>3 then Error("radical"); fi;
      m:=m+1;
    fi;
  od; od;
  Print("binary tensor cases=",n," rank-two ordered pencils=",m,"\n");
end;;
CheckBinary();
QUIT;
