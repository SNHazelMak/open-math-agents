SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Stats:=rec();;
IncRef:=function(k)
  if not IsBound(Stats.(k)) then Stats.(k):=0; fi;
  Stats.(k):=Stats.(k)+1;
end;;
ELref:=function(H,R)
  return Filtered(AsList(H),x->x^2 in R and ForAll(GeneratorsOfGroup(H),y->Comm(x,y) in R));
end;;
LocalTest:=function(P,N,G,R)
  local S,ext,T,k,c,A,H,e,x,y,z,i,j,a,b,gen,weak,sz;
  gen:=GeneratorsOfGroup(P);
  T:=ClosureGroup(CommutatorSubgroup(R,P),List(GeneratorsOfGroup(R),x->x^2));
  ext:=List(G,g->Filtered(AsList(g),x->not x in N and x^2 in R and ForAll(GeneratorsOfGroup(N),a->Comm(x,a) in R)));
  IncRef("rows");
  if IsSubset(N,R) then
    S:=List(G,g->ELref(g,R)); A:=ELref(N,R);
    for k in [1..3] do
      H:=Filtered(S[k],x->x in N);
      Assert(0,IsSubset(A,H));
      if ext[k]<>[] then
        IncRef("L2escape");
        Assert(0,Set(H)=Set(A) and Length(S[k])=2*Length(A));
        Assert(0,Set(S[k])=Union(Set(A),Set(A,x->x*ext[k][1])));
      fi;
    od;
    if Length(Set(S,Length))=1 then
      IncRef("equal"); Assert(0,Length(Set(ext,IsEmpty))=1);
    fi;
  fi;
  for k in [1..3] do
    i:=k mod 3+1; j:=i mod 3+1;
    if IsEmpty(ext[i]) or IsEmpty(ext[j]) then continue; fi;
    z:=Filtered(AsList(G[k]),a->not a in N and a^2 in R);
    if z=[] then continue; fi;
    IncRef("L1");
    if Length(z)>Length(ext[k]) then IncRef("weakZ"); fi;
    if IsEmpty(ext[k]) then IncRef("onlyWeakZ"); fi;
    if Size(T)>1 then IncRef("positiveT"); fi;
    for x in Union(ext[i],ext[j]) do
      Assert(0,ForAll(gen,a->ForAll(gen,b->Comm(Comm(x,a),b) in T)));
    od;
    for x in ext[i] do for y in ext[j] do
      c:=Comm(x,y);
      Assert(0,c^2 in T and ForAll(gen,a->Comm(c,a) in T));
      if c in T then IncRef("identity"); else IncRef("involution"); fi;
    od; od;
  od;
end;;
RunLocal:=function(P,allR)
  local G,N,R,L,ms;
  ms:=MaximalSubgroups(P);
  L:=NormalSubgroups(P);
  for N in L do
    if Index(P,N)<>4 or not IsSubset(N,FrattiniSubgroup(P)) then continue; fi;
    G:=Filtered(ms,g->IsSubset(g,N)); Assert(0,Length(G)=3);
    for R in L do
      if allR or IsSubset(N,R) then LocalTest(P,N,G,R); fi;
    od;
  od;
end;;
for n in [4,8,16,32] do
  for i in [1..NumberSmallGroups(n)] do
    if n<32 or not IsAbelian(SmallGroup(n,i)) then RunLocal(SmallGroup(n,i),n<32); fi;
  od;
  Print(n," ",Stats,"\n");
od;
RunLocal(DirectProduct(DihedralGroup(8),ElementaryAbelianGroup(4)),false);
RunLocal(DirectProduct(SymmetricGroup(3),ElementaryAbelianGroup(4)),false);
Print("DONE ",Stats,"\n");
QUIT;
