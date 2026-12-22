SizeScreen([4000,24]);;
OnlyFunctions:=true;;
Read("cosci/c1/gen1/probe.g");;
SizesH:=g->Size(DerivedSubgroup(g));;
NormImH:=function(B,g,k) return Subgroup(B,List(GeneratorsOfGroup(B),x->(x^g*x)^k)); end;;
FreeH:=function(X,L,t,u,s)
  local p,r,f,g,h,j;
  f:=Size(CommutatorSubgroup(L,Group(t))); g:=Size(CommutatorSubgroup(L,Group(u)));
  h:=Size(CommutatorSubgroup(L,Group(u*t))); j:=Size(CommutatorSubgroup(L,X));
  p:=1-1/f-1/g-1/h+2/j;
  r:=Sum(Filtered(CharacterDegrees(X),x->x[1]=4),x->x[2]);
  Assert(0,p*Size(L)=4*r);
  if r>0 then s[2]:=s[2]+1; fi;
  s[1]:=s[1]+1;
  return [f,g,h,j,p];
end;;
AxisH:=function(P,M,N,G,s)
  local D,A,L,T,Y,t,w,k,b,n,m,ot,a,u,roots,Ni,U,rows,info;
  D:=Intersection(M,N);
  A:=First(MaximalSubgroups(M),IsAbelian);
  L:=First(MaximalSubgroups(N),IsAbelian);
  if A=fail or L=fail or SizesH(N)<8 then return; fi;
  Assert(0,IsNormal(P,A) and IsNormal(P,L) and EvIso(M,N));
  T:=Intersection(A,D);
  Assert(0,T=Intersection(L,D));
  n:=Minimum(List(Difference(Elements(L),Elements(T)),Order)); k:=n/2;
  t:=First(GeneratorsOfGroup(N),x->not x in L);
  w:=First(GeneratorsOfGroup(M),x->not x in A);
  Assert(0,Size(NormImH(A,w,k))=Size(NormImH(L,t,k)));
  roots:=List(G,g->Number(Elements(g),x->x^n=One(g) and not x in N));
  if IsSubgroup(L,D) then
    s[3]:=s[3]+1;
    rows:=List(G,g->FreeH(g,L,t,First(GeneratorsOfGroup(Intersection(g,M)),x->not x in D),s));
    if SizesH(N)>=16 and Length(Set(rows,v->v[5]))=1 then
      for u in Filtered(Elements(M),x->not x in A) do
        Assert(0,Size(CommutatorSubgroup(L,Group(u*t)))<=2 and IsSubgroup(DerivedSubgroup(N),CommutatorSubgroup(L,Group(u))));
      od;
      Assert(0,Length(Set(roots))>1);
    fi;
    Print("containment f,n,roots,actions ",[SizesH(N),n,roots,rows],"\n");
  else
    s[4]:=s[4]+1;
    b:=First(Elements(L),x->not x in T and x^n=One(L));
    Y:=ClosureGroup(A,b);
    Assert(0,IsAbelian(Y) and Length(Set(roots))>1);
    Print("noncontainment f,n,roots ",[SizesH(N),n,roots],"\n");
  fi;
end;;
AxisControl:=function(P,s)
  local M,N,G,tt,m,tr,Ms;
  Ms:=EvKernelsToC4(P); tt:=EvTriples(P);
  for tr in tt[2] do
    N:=tr[1]; if SizesH(N)<>16 then continue; fi;
    M:=First(Ms,m->Size(ClosureGroup(m,N))=Size(P) and AbelianInvariants(m)=AbelianInvariants(N) and EvIso(m,N));
    if M<>fail then AxisH(P,M,N,tt[1]{tr[2]},s); return; fi;
  od;
  Error("control marking missing");
end;;
SamplesH:=function(n,s)
  local P,X,L,t,u,i,ms,A,ids;
  ids:=Set(List([0..60],i->1+QuoInt(i*NrSmallGroups(n),61)));
  for i in ids do
    X:=SmallGroup(n,i);
    ms:=MaximalSubgroups(X); if Length(ms)>31 then continue; fi;
    L:=fail;
    for A in ms{[2..Length(ms)]} do
      L:=Intersection(ms[1],A);
      if IsAbelian(L) then break; fi;
    od;
    if L=fail or not IsAbelian(L) then continue; fi;
    t:=First(GeneratorsOfGroup(X),x->not x in L);
    u:=First(GeneratorsOfGroup(X),x->not x in ClosureGroup(L,t));
    FreeH(X,L,t,u,s);
  od;
  Print("order ",n," cumulative ",s,"\n");
end;;
ssH:=[0,0,0,0];;
for nameH in ["cand_axis1","cand_axis2"] do
  Read(Concatenation("cosci/c1/test3/",nameH,".g"));
  AxisControl(Candidate(),ssH);
od;
for ns in [16,32,64,128,256,512] do SamplesH(ns,ssH); od;
Print("axes done ",ssH,"\n");
