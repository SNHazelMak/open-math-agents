# Cyclic-centre obstruction at target 256. Any survivors print a summary after the map counts.
SizeScreen([200,100]);;
P3Maps:=function(I,p,e,mult)
  local ep,K,C,rows,Z,homs,gens,imgs,chi,vals,h,poss,r,k,s,t;
  if Maximum(Concatenation([1],mult))<Exponent(Centre(I)) then return 0; fi;
  ep:=EpimorphismSchurCover(I);
  K:=Kernel(ep); C:=Source(ep);
  if Size(K)<>Product(mult) or not IsSubgroup(Centre(C),K) or not IsSubgroup(DerivedSubgroup(C),K) then Error("cover"); fi;
  Z:=CyclicGroup(p^e);
  gens:=IndependentGeneratorsOfAbelianGroup(K);
  imgs:=List(gens,x->Filtered(AsList(Z),y->Order(x) mod Order(y)=0));
  rows:=List(Filtered(AsList(Centre(I)),x->Order(x)=p),x->List(GeneratorsOfGroup(C),y->Comm(PreImagesRepresentative(ep,x),y)));
  poss:=0;
  for vals in Cartesian(imgs) do
    chi:=GroupHomomorphismByImagesNC(K,Z,gens,vals);
    if ForAll(rows,r->ForAny(r,t->not IsOne(Image(chi,t)))) then poss:=poss+1; fi;
  od;
  return poss;
end;;
P3Quot:=function(p,m,max)
  local i,I,w,u,z,v,e,t,diag,s,b,l,a,sz,r;
  l:=[];
  for i in [1..NrSmallGroups(p^m)] do
    I:=SmallGroup(p^m,i);
    if IsAbelian(I) then continue; fi;
    w:=SortedList(AbelianInvariants(I)); z:=SortedList(AbelianInvariants(Centre(I)));
    v:=m-LogInt(Size(Centre(I)),p);
    sz:=fail;
    for e in [Maximum(2,max+1-m)..max-v-1] do
      if p=2 and Maximum(w)<p^2 then continue; fi;
      if max=m+1 and Maximum(w)<p^e then continue; fi;
      if Length(z)>Length(w) or ForAny([1..Length(z)],j->z[j]>Minimum(p^e,w[Length(w)-Length(z)+j])) then continue; fi;
      t:=e+Sum(w{[1..Length(w)-1]},x->LogInt(Gcd(x,p^e),p));
      if v+t>max then continue; fi;
      if sz=fail then
        sz:=Size(AutomorphismGroup(I));
        a:=AbelianInvariantsMultiplier(I);
      fi;
      if sz*(p-1)*p^(e-1)>=p^max*Product(a,x->Gcd(x,p^e)) then continue; fi;
      r:=P3Maps(I,p,e,a);
      Print("maps ",[p,m,e,i,w,z,v,t,sz,a,r],"\n");
      if sz*(p-1)*p^(e-1)>p^max*r then continue; fi;
      if not IsBound(l[e]) then l[e]:=[]; fi;
      Add(l[e],[i,w,z,v,t,sz,a]);
    od;
  od;
  for e in [1..Length(l)] do if IsBound(l[e]) then
    Print("p,m,e,max ",[p,m,e,max]," #",Length(l[e])," ",Collected(List(l[e],x->x{[2..7]})),"\n");
  fi; od;
end;;
for m in [5..7] do P3Quot(2,m,8); od;
Print("DONE\n");
QUIT;
