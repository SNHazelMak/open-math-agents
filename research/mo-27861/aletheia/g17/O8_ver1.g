# Run in g17. Independent layer counts and polycyclic relation module.
SizeScreen([240,100]);;
LoadPackage("polycyclic");;
O8Full:=IsBound(GAPInfo.SystemEnvironment.O8_FULL);;
O8Layers:=inv->List([1..7],j->Number(inv,x->x>=3^j));;
O8Targets:=[];
for n in [9,27,81,243,729] do
  for i in [1..NrSmallGroups(n)] do
    g:=SmallGroup(n,i);
    if IsAbelian(g) and Exponent(g)>=9 then
      Add(O8Targets,[n,Exponent(g),O8Layers(AbelianInvariants(g)),
          Reversed(SortedList(AbelianInvariants(g))),Size(AutomorphismGroup(g))]);
    fi;
  od;
od;
Print("TARGETS ",Length(O8Targets),"\n");
O8Extensions:=function(q,ep,iso,z,raw)
  local gens,rows,b,y,maps,r;
  gens:=List(GeneratorsOfGroup(q),x->PreImagesRepresentative(ep,x));
  rows:=[];
  for b in Filtered(Elements(Centre(q)),x->Order(x)=3) do
    y:=PreImagesRepresentative(ep,b);
    Add(rows,Set(gens,x->Image(iso,Comm(y,x))));
  od;
  if ForAny(rows,row->ForAll(row,IsOne)) then return 0; fi;
  maps:=AllHomomorphisms(Image(iso),AbelianGroup(z));
  if Length(maps)<>raw then Error("wrong number of maps"); fi;
  r:=Number(maps,f->ForAll(rows,row->ForAny(row,x->not IsOne(Image(f,x)))));
  return r;
end;;

O8Profile:=function(n,w,c)
  local ans,z,l,w0,h,hom,v,k,fr;
  ans:=[]; w0:=O8Layers(w); k:=O8Layers(c); v:=n/Product(c);
  for z in O8Targets do
    if n*z[1]<6561 then continue; fi;
    l:=List([1..7],j->Maximum(w0[j],Minimum(z[3][j],1)));
    if v*3^(l*z[3])>6561 then continue; fi;
    hom:=List([1..7],j->w0[j]*z[3][j]);
    if ForAny([1..7],j->k[j]>hom[j]) then continue; fi;
    h:=3^Sum(hom);
    if h>Product(c)*z[1] then Error("size bound"); fi;
    fr:=false;
    if n=2187 then
      if Maximum(w)<z[2] then continue; fi;
      if h=Product(c) then
        if hom<>k then Error("embedding"); fi;
      elif h=3*Product(c) then
        if Maximum(c)<z[2] then continue; fi;
        fr:=true;
      else Error("index");
      fi;
    fi;
    Add(ans,[z,fr,h=Product(c)*z[1]]);
  od;
  return ans;
end;;

O8Census:=function(n,first,last)
  local stats,cache,i,g,c,w,key,record,z,fr,ab,cubes,ep,q,iso,m,raw,a,cost,r;
  stats:=[0,0,0,0,0,0,0]; cache:=rec();
  for i in [first..last] do
    g:=SmallGroup(n,i);
    if IsAbelian(g) then continue; fi;
    stats[1]:=stats[1]+1;
    c:=AbelianInvariants(Centre(g)); w:=AbelianInvariants(g);
    key:=String([c,w]);
    if not IsBound(cache.(key)) then cache.(key):=O8Profile(n,w,c); fi;
    fr:=fail; ep:=fail; a:=fail;
    for record in cache.(key) do
      z:=record[1];
      if record[2] then
        if fr=fail then
          ab:=NaturalHomomorphismByNormalSubgroup(g,DerivedSubgroup(g));
          cubes:=Set(Elements(Image(ab)),x->x^3);
          fr:=Maximum(List(Filtered(Elements(Centre(g)),x->Image(ab,x) in cubes),Order));
        fi;
        if fr<z[2] then continue; fi;
      fi;
      if record[3] then
        Print("EXTRA ",[n,i,z[4]]," W=",w," C=",c,"\n");
        stats[7]:=stats[7]+1;
        if n>243 and not O8Full then continue; fi;
      else
        stats[2]:=stats[2]+1;
        Print("PAIR ",[n,i,z[4]],"\n");
      fi;
      if not O8Full then
        if n=729 and i>179 then continue; fi;
        if n=2187 and not (i<=95 or i in [472..487] or i in [789..795]) then continue; fi;
      fi;
      if ep=fail then
        q:=Image(IsomorphismPcpGroup(g));
        ep:=SchurExtensionEpimorphism(q);
        iso:=IsomorphismPcGroup(TorsionSubgroup(Kernel(ep)));
        m:=AbelianInvariants(Image(iso));
      fi;
      if Exponent(Image(iso))<Maximum(c) then
        Print("F5 ",[n,i,z[4]]," M=",m,"\n");
        stats[3]:=stats[3]+1; continue;
      fi;
      raw:=3^(O8Layers(m)*z[3]);
      if a=fail then a:=Size(AutomorphismGroup(g)); fi;
      cost:=a*z[5];
      if cost>=6561*raw then
        Print("F6 ",[n,i,z[4]]," lhs=",cost," raw=",raw,"\n");
        stats[4]:=stats[4]+1; continue;
      fi;
      if raw>2187 then
        Print("DEFER ",[n,i,z[4]]," lhs=",cost," raw=",raw," M=",m,"\n");
        continue;
      fi;
      r:=O8Extensions(q,ep,iso,z[4],raw);
      Print("F7 ",[n,i,z[4]]," lhs=",cost," raw=",raw," good=",r,"\n");
      stats[5]:=stats[5]+1;
      if cost<=6561*r then
        Print("LEFT ",[n,i,z[4]]," R=",r," lhs=",cost,"\n");
        stats[6]:=stats[6]+1;
      fi;
    od;
  od;
  Print("RANGE ",[n,first,last]," stats=",stats,"\n");
end;;
for n in [27,81,243,729,2187] do
  O8Census(n,1,NrSmallGroups(n));
od;
Print("O8 verifier census complete\n");
QUIT_GAP(0);
