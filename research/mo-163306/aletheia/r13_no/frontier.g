SizeScreen([4000,24]);;
Frontier13:=function()
  local y,z,b,h,t,u,s,i,f,c,g,n,k,x,a,r,d,e,typ;
  n:=[0,0,0,0]; k:=GF(2);
  for typ in [[4,4,2,2,2],[8,2,2,2,2],[4,4,4,2],[8,4,2,2],[16,2,2,2]] do
    y:=AbelianGroup(IsPcGroup,typ); b:=FrattiniSubgroup(y);
    for z in AllSubgroups(y) do
      if Size(z)<>32 or not IsCyclic(y/z) then continue; fi;
      s:=Intersection(b,z); u:=FrattiniSubgroup(z);
      for t in Filtered(Elements(y),a->not a^2 in z) do
        if ClosureGroup(u,t^4)<>s then Error("intersection"); fi;
        n[1]:=n[1]+1;
      od;
      if s<>u then continue; fi;
      if Index(Omega(z,2,1),Intersection(Omega(z,2,1),s))<8 then continue; fi;
      if Length(typ)=4 or AbelianInvariants(z)<>[2,2,2,4] then Error("short lifts"); fi;
      n[2]:=n[2]+1;
    od;
  od;
  g:=CyclicGroup(4);
  c:=Filtered(Elements(AutomorphismGroup(g)),a->Order(a)<=2);
  for x in c do for a in c do
    if ForAll([x,a,x*a],i->Order(i)=2) then Error("inversion"); fi;
    n[3]:=n[3]+1;
  od; od;
  for r in [2..4] do
    e:=Elements(k^r);
    for x in Filtered(e,a->not IsZero(a)) do
      for a in Filtered(e,d->not IsZero(d) and d<>x) do
        if RankMat([x,a,x+a])<>2 then Error("two lifts"); fi;
        n[4]:=n[4]+1;
      od;
    od;
  od;
  Print("norm, short lifts, cyclic inversion, rank: ",n,"\n");
end;;
Frontier13();
Print("DONE frontier\n");
QUIT;
