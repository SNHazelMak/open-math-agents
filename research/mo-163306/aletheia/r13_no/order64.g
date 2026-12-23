SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Regular13:=function()
  local i,h,b,hyp,a,d,t,n,c,l,u,v,j,g,fr,m,rs,ss,x,y,sl,pi,f,act,k,r,z,p;
  n:=[0,0,0,0,0,0,0,0]; fr:=FrattiniSubgroup;
  for i in [1..NrSmallGroups(64)] do
    h:=SmallGroup(64,i); b:=fr(h);
    if Size(b)<>4 or not IsAbelian(h) then continue; fi;
    hyp:=MaximalSubgroups(h);
    for a in Combinations(hyp,2) do
      d:=Intersection(a[1],a[2]); t:=Filtered(hyp,j->IsSubgroup(j,d));
      if Length(t)<>3 then Error("cover"); fi;
      n[1]:=n[1]+1;
      if not ForAll(t,j->Size(fr(j))=2) then continue; fi;
      if Size(fr(d))<>1 or d<>Omega(h,2,1) or not ForAll(t,j->Omega(j,2,1)=d) then Error("omega"); fi;
      n[2]:=n[2]+1;
    od;
  od;
  for i in [1..NrSmallGroups(8)] do
    h:=SmallGroup(8,i); g:=SylowSubgroup(AutomorphismGroup(h),2);
    for act in List(ConjugacyClassesSubgroups(g),Representative) do
      c:=ClosureGroup(fr(h),List(Cartesian(Elements(h),Elements(act)),u->u[1]^-1*Image(u[2],u[1])));
      t:=Filtered(NormalSubgroups(h),j->j<>h and ForAll(GeneratorsOfGroup(act),v->Image(v,j)=j));
      for j in t do
        if ClosureGroup(j,c)=h then Error("fixed functional"); fi;
        n[3]:=n[3]+1;
        for l in t do
          if ClosureGroup(j,l)=h then
            if Index(h,c)<4 or (not IsElementaryAbelian(h) and c<>fr(h)) then Error("two summands"); fi;
            n[4]:=n[4]+1;
          fi;
        od;
      od;
      if IsElementaryAbelian(h) and Size(fr(DerivedSubgroup(act)))<>1 then Error("GL3"); fi;
    od;
  od;
  k:=GF(2); p:=Elements(k^2); v:=Filtered(p,w->not IsZero(w));
  for x in v do for y in v do
    if x=y then continue; fi;
    for l in p do
      if ForAll([l,l+x],j->RankMat([y,j])<>2) then Error("square plane"); fi;
      n[5]:=n[5]+1;
    od;
    for z in Elements(k^1) do
      rs:=List(v,j->RankMat([[j*x,Zero(k)],[z[1]*(j*x),j*y]]*One(k)));
      if Length(Set(rs))=1 then Error("centre planes"); fi;
      n[6]:=n[6]+1;
    od;
  od; od;
  for x in v do for y in p do for z in p do
    rs:=List(v,j->RankMat([[x*j,Zero(k)],[y*j,z*j]]*One(k)));
    if not IsZero(z) and Length(Set(rs))=1 then Error("three R"); fi;
    n[7]:=n[7]+1;
  od; od; od;
  for x in v do
    if SortedList(List(v,j->2^(5-IntFFE(x*j))))<>[16,16,32] then Error("centre line"); fi;
    n[8]:=n[8]+1;
  od;
  Print("covers, omega, fixed, two summands, square plane, centre planes, three R, centre line ",n,"\n");
end;;
Regular13();
Print("DONE order64\n");
QUIT;
