SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
GapH:=function(X,s)
  local I,J,U,j,t,C,W,A,S,R,N,H,K,B;
  I:=Irr(X); if ForAny(I,chi->chi[1]=4) then return; fi;
  s[1]:=s[1]+1;
  J:=Filtered(I,chi->chi[1]<=2);
  U:=Intersection(List(J,KernelOfCharacter));
  N:=X/U;
  if Size(U)>1 then s[2]:=s[2]+1; fi;
  S:=List(Filtered(J,chi->chi[1]=2),chi->Filtered([1..Length(J)],i->J[i][1]=1 and J[i]*chi=chi));
  Assert(0,ForAll(S,v->Length(v) in [2,4]));
  for t in Combinations(S,2) do Assert(0,Length(Intersection(t))>=2); od;
  if Length(S)>0 and Length(Intersection(S))=1 then
    Assert(0,Index(N,Centre(N))<=8 and Size(DerivedSubgroup(N))<=8);
    s[3]:=s[3]+1;
  fi;
  if Size(DerivedSubgroup(N))>8 then
    Assert(0,Number(MaximalSubgroups(N),IsAbelian)=1);
    s[4]:=s[4]+1;
  fi;
end;;
Print("no degree four, nontrivial R2, no common sign, unique abelian maximal forced\n");
for ns in [16,32,64,128,256,512] do
  st:=[0,0,0,0];;
  ids:=Union([1..Minimum(10,NrSmallGroups(ns))],List([0..39],j->1+QuoInt(j*NrSmallGroups(ns),40)));;
  for idH in ids do GapH(SmallGroup(ns,idH),st); od;
  GapH(DihedralGroup(IsPcGroup,ns),st);
  Print(ns," ",st,"\n");
od;
Print("degree four done\n");
