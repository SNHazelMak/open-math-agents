SizeScreen([240,50]);;
Read("../screenlib.g");
ScreenSelfTest();
g:=SmallGroup(512,1);;
low:=Filtered(SMALL_GROUPS_512_TYPES,x->x[3]<=3);;
if low[1][1]<>1 or low[Length(low)][2]<>60903 or
   ForAny([2..Length(low)],j->low[j][1]<>low[j-1][2]+1) then Error("catalogue order"); fi;
for row in SMALL_GROUPS_512_TYPES do
  for i in Set(row{[1,2]}) do
    if Length(AbelianInvariants(SmallGroup(512,i)))<>row[3] then Error("rank"); fi;
  od;
od;
Print("Ranks at catalogue boundaries OK: ",low,"\n");
P7Shifts:=function(p)
  local z,q,i,c,E,t,D,b,y,x,f,m,gs,theta,g,v,expected,actual;
  z:=Centre(p);
  if not IsCyclic(z) or Size(z)<4 or IsAbelian(p) then return [0,0,0]; fi;
  t:=First(z,x->Order(x)=2);
  q:=NaturalHomomorphismByNormalSubgroup(p,z); i:=Image(q); c:=Centre(i);
  E:=Omega(c,2,1); D:=[];
  gs:=GeneratorsOfGroup(p);
  for b in E do
    x:=PreImagesRepresentative(q,b);
    y:=First(List(AsList(z),a->x*a),a->a^2=t);
    if y=fail then continue; fi;
    Add(D,b);
    theta:=function(g)
      if Comm(y,g)=t then return 1; fi;
      if not IsOne(Comm(y,g)) then Error("bad commutator"); fi;
      return 0;
    end;
    f:=GroupHomomorphismByImages(p,p,gs,List(gs,g->g*y^theta(g)));
    if f=fail or Size(Image(f))<>Size(p) then Error("not an automorphism"); fi;
  od;
  if Length(D)*2<Size(E) or Size(Subgroup(i,D))<>Length(D) then Error("D"); fi;
  if not ForAll(D,b->b in FrattiniSubgroup(i)) then return [1,Length(D)-1,0]; fi;
  m:=LogInt(Length(D),2);
  v:=List(D,b->List(gs,g->Order(Comm(PreImagesRepresentative(q,b),g))-1));
  if Length(Set(v))<>Length(D) then Error("character injection"); fi;
  expected:=m*(m+1)/2;
  actual:=0;
  if m>0 then actual:=RankMat(List(v,a->Flat(List(a,x->x*a)))*One(GF(2))); fi;
  if actual<>expected then Error("shift span"); fi;
  return [1,Length(D)-1,1];
end;;
for n in [16,32,64,128] do
  counts:=Sum([1..NrSmallGroups(n)],i->P7Shifts(SmallGroup(n,i)));
  Print("TRANSVECTIONS ",n," ",counts,"\n");
od;
Print("CONTROL COMPLETE\n");
QUIT;
