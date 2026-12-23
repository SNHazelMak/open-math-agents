SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
RefB:=g->Omega(Centre(g),2,1);;
RefNext:=function(g,r)
  local f;
  if g=r then return g; fi;
  f:=NaturalHomomorphismByNormalSubgroup(g,r);
  return PreImage(f,RefB(Image(f)));
end;;
nums:=[0,0,0,0,0,0,0,0];;
DivTest:=function(P,id)
  local R,MM,g,b,s,a,L,z,idx,t,h,e,k,N,W,j,phi,der,G;
  R:=RefB(P); MM:=MaximalSubgroups(P); L:=[];
  for g in MM do
    nums[1]:=nums[1]+1;
    b:=RefB(g); s:=RefNext(g,b);
    Assert(0,IsSubset(R,CommutatorSubgroup(b,P)));
    Assert(0,IsSubset(b,CommutatorSubgroup(CommutatorSubgroup(s,P),P)));
    if Size(b)<>2*Size(R) then continue; fi;
    a:=RefNext(g,R);
    phi:=Intersection(b,FrattiniSubgroup(g))=R;
    der:=Intersection(b,DerivedSubgroup(g))=R;
    if phi then Assert(0,a=s); nums[2]:=nums[2]+1; fi;
    if der and a<>s then nums[3]:=nums[3]+1; fi;
    Add(L,[g,b,s,a,phi,der]);
  od;
  for idx in Combinations([1..Length(L)],2) do
    N:=Intersection(L[idx[1]][1],L[idx[2]][1]);
    if not IsSubset(N,R) then continue; fi;
    G:=Filtered(L,t->IsSubset(t[1],N));
    if Length(G)<>3 or G{[1,2]}<>L{idx} or not ForAll(G,t->IsSubset(N,t[2])) then continue; fi;
    W:=RefB(N); if Size(W)<>4*Size(R) then continue; fi;
    nums[4]:=nums[4]+1;
    if ForAll(G,t->t[5]) then nums[5]:=nums[5]+1; fi;
    if ForAll(G,t->t[6]) then nums[6]:=nums[6]+1; fi;
    if ForAll(G,t->IsSubset(N,t[4])) and ForAny(G,t->not IsSubset(N,t[3])) then
      nums[7]:=nums[7]+1;
      if ForAll(G,t->t[6]) then nums[8]:=nums[8]+1; fi;
      if nums[7]<4 then Print("Example ",id," ",List(G,t->[Size(t[3]),Size(t[4]),t[5],t[6]]),"\n"); fi;
    fi;
  od;
end;;
ArchiveRun:=function(n,ids)
  local i;
  for i in ids do DivTest(SmallGroup(n,i),[n,i]); od;
  Print("DONE ",n," ",nums,"\n");
end;;
Read("ids64.g");; Read("ids128.g");;
QUIT;
