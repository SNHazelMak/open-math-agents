# Independent census: GAP 4.16.1, polycyclic. No input files or target lists.
SizeScreen([240,120]);;
LoadPackage("polycyclic");;

V2hom:=function(w,z)
  return Product(w,x->Product(z,y->Gcd(x,y)));
end;;

V2aut:=function(z)
  local s,c,j;
  s:=V2hom(z,z);
  for c in Collected(z) do
    for j in [1..c[2]] do s:=s*(1-1/3^j); od;
  od;
  return s;
end;;

# Coordinates on Omega_1 of the multiplier. It suffices to know a
# homomorphism there; only the longer target factors can receive a row.
V2good:=function(g,pc,ep,iso,z)
  local k,a,kt,b,x,t,r,lifts,rows,values,choices,v,mat,good,raw,i,j,y;
  k:=Image(iso);
  a:=IndependentGeneratorsOfAbelianGroup(k);
  kt:=List(a,Order);
  lifts:=List(SmallGeneratingSet(g),x->PreImagesRepresentative(ep,Image(pc,x)));
  rows:=[];
  for b in IndependentGeneratorsOfAbelianGroup(Centre(g)) do
    t:=PreImagesRepresentative(ep,Image(pc,b^(Order(b)/3)));
    r:=[];
    for x in lifts do
      y:=Image(iso,Comm(t,x));
      v:=IndependentGeneratorExponents(k,y);
      v:=List([1..Length(kt)],i->3*v[i]/kt[i]);
      if not ForAll(v,IsInt) then Error("commutator not killed by 3"); fi;
      Add(r,v*One(GF(3)));
    od;
    Add(rows,r);
  od;
  choices:=[];
  for i in kt do
    for j in z do
      if i<=j then Add(choices,[0,1,2]); else Add(choices,[0]); fi;
    od;
  od;
  good:=0;
  for values in Cartesian(choices) do
    mat:=List([1..Length(kt)],i->List([1..Length(z)],
        j->values[(i-1)*Length(z)+j]*One(GF(3))));
    if RankMat(List(rows,r->Concatenation(r*mat)))=Length(rows) then
      good:=good+1;
    fi;
  od;
  raw:=V2hom(kt,z);
  return good*(raw/Product(choices,Length));
end;;

V2census:=function(m)
  local types,z,i,g,w,c,v,h,hw,pair,pc,ep,iso,kt,cost,aut,
        raw,good,fr,stats,idx,nonab;
  types:=List(Concatenation(List([Maximum(2,8-m)..6],Partitions)),
              pa->Reversed(SortedList(List(pa,x->3^x))));
  types:=Filtered(types,z->z[1]>=9);
  stats:=List([1,2],x->[0,0,0,0,0]);
  nonab:=0;
  for i in [1..NrSmallGroups(3^m)] do
    g:=SmallGroup(3^m,i);
    if IsAbelian(g) then continue; fi;
    nonab:=nonab+1;
    w:=Reversed(SortedList(AbelianInvariants(g)));
    c:=Reversed(SortedList(AbelianInvariants(Centre(g))));
    v:=Size(g)/Product(c);
    ep:=fail; fr:=fail; aut:=fail;
    for z in types do
      if m=7 and w[1]<z[1] then continue; fi;
      h:=V2hom(w,z);
      if v*h*Product(z,y->y/Gcd(w[1],y))>6561 then continue; fi;
      hw:=Reversed(SortedList(Concatenation(List(w,x->List(z,y->Gcd(x,y))))));
      if Length(c)>Length(hw) or ForAny([1..Length(c)],j->c[j]>hw[j]) then continue; fi;
      if m=7 and h>Product(c) then
        if fr=fail then fr:=Exponent(Intersection(Centre(g),FrattiniSubgroup(g))); fi;
        if fr<z[1] then continue; fi;
      fi;
      if h>Product(z)*Product(c) then Error("F3"); fi;
      idx:=1;
      if h=Product(z)*Product(c) then idx:=2; fi;
      stats[idx][1]:=stats[idx][1]+1;
      pair:=[3^m,i,z];
      if ep=fail then
        pc:=IsomorphismPcpGroup(g);
        ep:=SchurExtensionEpimorphism(Image(pc));
        iso:=IsomorphismPcGroup(TorsionSubgroup(Kernel(ep)));
        kt:=AbelianInvariants(Image(iso));
      fi;
      if Exponent(Image(iso))<c[1] then
        Print("TEST ",pair," ",idx," F5\n");
        stats[idx][2]:=stats[idx][2]+1;
        continue;
      fi;
      if aut=fail then aut:=Size(AutomorphismGroup(g)); fi;
      cost:=aut*V2aut(z);
      raw:=V2hom(kt,z);
      if cost>=6561*raw then
        Print("TEST ",pair," ",idx," F6 ",cost," ",raw,"\n");
        stats[idx][3]:=stats[idx][3]+1;
        continue;
      fi;
      good:=V2good(g,pc,ep,iso,z);
      Print("TEST ",pair," ",idx," F7 ",cost," ",raw," ",good,"\n");
      if cost>6561*good then
        stats[idx][4]:=stats[idx][4]+1;
      else
        stats[idx][5]:=stats[idx][5]+1;
        Print("SURVIVES ",pair," W=",w," C=",c," M=",kt," h=",h,
              " cost=",cost," R=",good,"\n");
      fi;
    od;
  od;
  Print("TOTAL ",m," nonabelian=",nonab," strict,extra=",stats,"\n");
end;;
for m in [3..7] do V2census(m); od;
Print("V2 complete\n");
QUIT_GAP(0);
