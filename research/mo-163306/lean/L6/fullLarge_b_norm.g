SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
NormB:=function(B,g,s)
  local Y,T,i,V,r,j,h;
  Y:=B; T:=ClosureGroup(FrattiniSubgroup(B),CommutatorSubgroup(B,Group(g)));
  for i in [0..8] do
    V:=CommutatorSubgroup(B,Group(g^(2^i)));
    if Size(V)=1 then break; fi;
    Y:=V;
  od;
  if i<2 or Size(Y)<4 then return; fi;
  s[1]:=s[1]+1;
  Assert(0,not IsCyclic(Y));
  r:=CommutatorSubgroup(T,Group(g));
  Assert(0,Size(r)>=4^(i-1));
  if Size(r)=4^(i-1) then s[2]:=s[2]+1; fi;
  for j in [1..i-1] do
    h:=g^(2^j);
    V:=CommutatorSubgroup(B,Group(h));
    Assert(0,Size(V)>=4^(i-j));
    s[3]:=s[3]+1;
  od;
end;;
RunNormB:=function(P,s)
  local B,g;
  for B in Filtered(NormalSubgroups(P),b->Size(b)>=4 and IsAbelian(b)) do
    for g in GeneratorsOfGroup(P) do
      if Order(g)>=4 then NormB(B,g,s); fi;
    od;
  od;
end;;
stN:=[0,0,0];;
for iN in [1..NumberSmallGroups(64)] do RunNormB(SmallGroup(64,iN),stN); od;
Print("small order 64: ",stN,"\n");
JordanB:=function(m,s)
  local d,gens,base,act,ext;
  d:=2^(m-1)+2;
  gens:=List([1..d],i->(2*i-1,2*i));
  base:=Group(gens);
  act:=GroupHomomorphismByImages(base,base,gens,Concatenation(List([1..d-1],i->gens[i]*gens[i+1]),[gens[d]]));
  ext:=SemidirectProduct(Group(act),base);
  NormB(Image(Embedding(ext,2)),Image(Embedding(ext,1),act),s);
end;;
for mN in [2..5] do JordanB(mN,stN); od;
Print("plus four binary Jordan actions: ",stN,"\n");
QUIT;
