SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Independent check of the uniform-line calculation.  The first column
# has rank one and the second lies in its line on the first column's kernel.
MarkerBits7:=function()
  local V,zero,z,p,a,b,c,A,B,r,i,st;
  V:=AsList(GF(2)^3);zero:=Zero(V[1]);st:=[0,0];
  for z in Difference(V,[zero]) do
    for p in Difference(V,[zero]) do
      for a in V do for b in [zero,z] do
        A:=[zero,p,p];B:=[b,a,b+a];
        r:=List([1..3],i->RankMat([A[i],B[i]]));
        st[1]:=st[1]+1;
        if Length(Set(r))=1 then
          st[2]:=st[2]+1;Assert(0,p=z and b=z);
        fi;
      od;od;
    od;
  od;
  Print("uniform marker [tests, uniform] ",st,"\n");
end;;

# Concrete order-4096 semidirect-product control for the elementary
# marker, not a marked witness. Coordinates:
# s,d,t,w act on k0,k1,p,a,u,z,z0,z1; W(k_i)=z_i.
MarkerGroup7:=function()
  local f,r,X,g,s,d,t,w,k0,k1,p,a,u,z,z0,z1,T,N,J,v,H,L,G,Q,R,delta,i,forms;
  f:=GeneratorsOfGroup(FreeGroup(12));r:=SingleCollector(f,2);
  SetConjugate(r,5,1,f[5]*f[9]);
  SetConjugate(r,6,1,f[6]*f[8]);
  SetConjugate(r,7,1,f[7]*f[10]);
  SetConjugate(r,6,2,f[6]*f[7]);
  SetConjugate(r,8,2,f[8]*f[10]);
  SetConjugate(r,5,3,f[5]*f[7]);
  SetConjugate(r,9,3,f[9]*f[10]);
  SetConjugate(r,5,4,f[5]*f[11]);
  SetConjugate(r,6,4,f[6]*f[12]);
  X:=GroupByRws(r);g:=Pcgs(X);Assert(0,Size(X)=4096);
  s:=g[1];d:=g[2];t:=g[3];w:=g[4];k0:=g[5];k1:=g[6];
  p:=g[7];a:=g[8];u:=g[9];z:=g[10];z0:=g[11];z1:=g[12];
  T:=Subgroup(X,[p,a,u,z,z0,z1]);J:=ClosureGroup(T,w);
  N:=ClosureGroup(J,Subgroup(X,[s,d,t]));forms:=[];
  Assert(0,Index(X,N)=4 and Centralizer(T,Subgroup(X,[s,d]))=Subgroup(X,[u,z,z0,z1]));
  for v in [k0,k1,k0*k1] do
    H:=ClosureGroup(J,v);L:=ClosureGroup(H,s);G:=ClosureGroup(N,v);
    delta:=Comm(v,s);Q:=CommutatorSubgroup(L,H);
    Assert(0,Q=Subgroup(X,[Comm(v,w),z,delta]));
    R:=CommutatorSubgroup(Q,G);
    Assert(0,R=Subgroup(X,[Comm(delta,d),Comm(delta,t)]) and R=Subgroup(X,[z]));
    Add(forms,List([d,t],x->Order(Comm(delta,x))-1));
  od;
  Print("group marker [order, forms] ",[Size(X),forms],"\n");
end;;

# Check the restriction-to-T identities on actions of two commuting
# operators in small elementary normal sections (no CD hypotheses).
Restrict7:=function(n,cap)
  local start,id,X,C,S,D,Q,s,d,T,U,z1,z2,J,st;
  start:=Runtime();st:=[0,0,0];
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    X:=SmallGroup(n,id);
    if IsAbelian(X) then continue;fi;
    for C in Filtered(NormalSubgroups(X),C->IsElementaryAbelian(C) and Size(C)>=4) do
      T:=CommutatorSubgroup(C,X);
      if Size(T)<2 then continue;fi;
      Q:=RightTransversal(X,Centralizer(X,C));
      S:=Filtered(Q,x->ForAll(GeneratorsOfGroup(C),c->Comm(c,x) in Centre(X)));
      for s in S do for d in Q do
        if not Comm(d,s) in Centralizer(X,C) then continue;fi;
        U:=Centralizer(T,Subgroup(X,[s,d]));
        J:=Subgroup(X,List(GeneratorsOfGroup(C),c->Comm(c,d)));
        st[1]:=st[1]+1;
        if d^2 in Centralizer(X,C) then
          Assert(0,IsSubset(U,J));st[2]:=st[2]+1;
        fi;
        z1:=Subgroup(X,List(GeneratorsOfGroup(J),c->Comm(c,d)));
        z2:=Subgroup(X,List(GeneratorsOfGroup(C),c->Comm(c,d^2)));
        Assert(0,z1=z2);
        if Size(z1)>1 then st[3]:=st[3]+1;fi;
      od;od;
    od;
  od;
  Print("operators ",n," [pairs, involutory, nonzero square] ",st,"\n");
end;;

MarkerBits7();MarkerGroup7();
for n7 in [16,32,64,128] do Restrict7(n7,12000);od;
QUIT;
