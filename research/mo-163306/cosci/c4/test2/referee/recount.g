SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Candidate:=fail;;
Read("../../../../evolve/evaluate.g");;
RefB:=g->Omega(Centre(g),2,1);;
NextRef:=function(g,r)
  local f;
  f:=NaturalHomomorphismByNormalSubgroup(g,r);
  return PreImage(f,RefB(Image(f)));
end;;
Recount:=function(n,hi)
  local P,i,ms,r,gg,N,t,a,k,bs,f,b,low,z,c;
  c:=[0,0,0,0];
  for i in [1..hi] do
    P:=SmallGroup(n,i); if IsAbelian(P) then continue; fi;
    t:=EvTriples(P); ms:=t[1]; bs:=List(ms,RefB);
    for r in t[2] do
      N:=r[1]; gg:=ms{r[2]}; c[1]:=c[1]+1;
      low:=LowerCentralSeries(N);
      if Length(low)>3 then c[2]:=c[2]+1; fi;
      a:=bs{r[2]};
      while a[1]=a[2] and a[2]=a[3] and IsSubset(N,a[1]) do
        b:=a[1]; c[3]:=c[3]+1;
        a:=List(gg,g->NextRef(g,b));
        if ForAll(a,s->not IsSubset(N,s)) then c[4]:=c[4]+1; fi;
      od;
    od;
  od;
  Print("DONE ",n," ",hi," ",c," ",Runtime(),"\n");
  return c;
end;;
sums:=[0,0,0,0];;
for n in [16,32,64,128] do
  sums:=sums+Recount(n,Minimum(1177,NrSmallGroups(n)));
od;
Print("Total ",sums,"\n");
QUIT;
