SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckCubes:=function()
  local n,i,P,N,B,b,g,S,count,start,Z,ns,Q,d,gens,pow,V,lin,v,y,c,z,D,Y,j,hit;
  start:=Runtime(); count:=[0,0,0,0,0,0];
  pow:=function(H,q) return Subgroup(H,List(AsList(H),x->x^q)); end;
  for n in [16,32,64,128] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start>85000 then break; fi;
      if n=64 and i mod 4<>0 then continue; fi;
      if n=128 and i mod 53<>0 then continue; fi;
      P:=SmallGroup(n,i); Z:=Centre(P);
      if NilpotencyClassOfGroup(P)<>3 or not IsElementaryAbelian(Z) then continue; fi;
      ns:=NormalSubgroups(P);
      for N in Filtered(ns,H->Index(P,H) in [2,4]) do
        for B in Filtered(ns,H->IsAbelian(H) and not IsSubgroup(N,H)) do
          b:=First(AsList(B),x->not x in N and x^2 in Z);
          if b=fail then continue; fi;
          S:=ClosureGroup(N,b);
          Assert(0,pow(N,4)=pow(S,4));
          Assert(0,pow(DerivedSubgroup(N),2)=pow(DerivedSubgroup(S),2));
          Assert(0,ForAll(AsList(N),g->(g*b)^4=g^4));
          count[1]:=count[1]+1;
          if Exponent(N)>4 then count[2]:=count[2]+1; fi;
          if Exponent(DerivedSubgroup(N))>2 then count[3]:=count[3]+1; fi;
        od;
      od;
    od;
  od;
  V:=Filtered(AsList(GF(2)^2),x->not IsZero(x));
  D:=Filtered(AsList(GF(2)^3),x->not IsZero(x));
  Z:=List(V,v->Concatenation(v,[Zero(GF(2))]));
  for y in Tuples(D,2) do
    Y:=[y[1],y[2],y[1]+y[2]];
    if IsZero(Y[3]) or ForAny([1..3],j->Z[j]=Y[j]) then continue; fi;
    for d in D do
      hit:=Filtered([1..3],j->d=Y[j] or d=Y[j]+Z[j]);
      Assert(0,Length(hit)<=2);
      count[4]:=count[4]+1;
      if Length(hit)=2 then count[5]:=count[5]+1; fi;
      if d in Z then count[6]:=count[6]+1; fi;
    od;
  od;
  Print("Class-three and pencil tests ",count," CPU ms ",Runtime()-start,"\n");
end;;
CheckCubes();
CheckLabels:=function()
  local V,P,z,d,v,G,i,j,k,wts,profiles,n,s,t,trips,tag,forms,M,R;
  V:=Filtered(AsList(GF(2)^4),x->not IsZero(x));
  P:=V{[1,2,3]};
  n:=0; s:=0; t:=0;
  for z in V do for d in V do
    profiles:=[];
    for v in P do
      trips:=[z,d,v]; tag:=[];
      for i in [1..7] do
        M:=List([1..3],j->((QuoInt(i,2^(j-1))) mod 2)*trips[j]);
        if RankMat(M)=1 then Add(tag,i); fi;
      od;
      Add(profiles,Length(tag));
    od;
    n:=n+1;
    if Size(Set(profiles))=1 then
      s:=s+1;
      Assert(0,not z in P and not d in P);
      if z=d then Assert(0,profiles[1]=4); t:=t+1;
      else Assert(0,profiles[1]=3); fi;
    fi;
  od; od;
  Print("Rank-three label profiles [all,constant,repeated] ",[n,s,t],"\n");
end;;
CheckLabels();
QUIT;
