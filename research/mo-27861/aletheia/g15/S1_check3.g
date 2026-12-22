# Independent rerun of the O7 quotient list, computing central lifts by commutator rows.
SizeScreen([240,100]);;
S1Incoming := function()
  local hom,zs,a,b,n,i,I,C,w,d,pairs,weak,ties,mu,autI,z,J,q,Z,M,h,m,
        ep,S,K,g,rows,tuples,t,phi,num,profiles,D,f1,f2,E,rel,total;
  hom:=function(u,v) return Product(u,x->Product(v,y->Gcd(x,y))); end;
  zs:=[]; ties:=[]; total:=0;
  for a in [1..3] do
    for b in Cartesian(List([1..a],x->[1..7-2*a])) do
      if IsSortedList(b) then Add(zs,List(b,x->2^x)); fi;
    od;
  od;
  for n in [8,16,32,64,128] do
    pairs:=0; weak:=0;
    for i in [1..NrSmallGroups(n)] do
      I:=SmallGroup(n,i);
      if IsAbelian(I) then continue; fi;
      C:=Centre(I); J:=Index(I,C); w:=AbelianInvariants(I); d:=Length(w);
      mu:=fail;
      for z in zs do
        if n*Product(z)<512 or Exponent(C)>Maximum(z) then continue; fi;
        h:=Maximum(hom(w,z),Maximum(z)*2^(Length(z)*d-1));
        if J*h>256 then continue; fi;
        pairs:=pairs+1;
        if mu=fail then mu:=AbelianInvariantsMultiplier(I); autI:=Size(AutomorphismGroup(I)); fi;
        Z:=AbelianGroup(z); m:=hom(mu,z); q:=autI*Size(AutomorphismGroup(Z));
        if q>=256*m then continue; fi;
        weak:=weak+1; total:=total+m;
        ep:=SchuMu(I,2); S:=Source(ep); K:=Kernel(ep);
        if IdGroup(Image(ep))<>[n,i] or not IsCentral(S,K) or not IsSubgroup(DerivedSubgroup(S),K) or
          SortedList(AbelianInvariants(K))<>SortedList(mu) then Error("cover"); fi;
        g:=IndependentGeneratorsOfAbelianGroup(K);
        rows:=List(Filtered(AsList(Centre(Image(ep))),x->Order(x)=2),
                x->List(GeneratorsOfGroup(S),y->Comm(PreImagesRepresentative(ep,x),y)));
        tuples:=Cartesian(List(g,x->Filtered(AsList(Z),y->IsOne(y^Order(x)))));
        if Length(tuples)<>m then Error("map coverage"); fi;
        num:=0; profiles:=[];
        D:=DirectProduct(S,Z); f1:=Embedding(D,1); f2:=Embedding(D,2);
        for t in tuples do
          phi:=GroupHomomorphismByImages(K,Z,g,t);
          if phi=fail then Error("map"); fi;
          if not ForAll(rows,r->ForAny(r,x->not IsOne(Image(phi,x)))) then continue; fi;
          num:=num+1;
          if Length(profiles)>=2 then continue; fi;
          rel:=List([1..Length(g)],j->Image(f1,g[j])/Image(f2,t[j]));
          E:=D/Subgroup(D,rel);
          if Size(Centre(E))<>Size(Z) or Size(E)<>n*Size(Z) then Error("pushout"); fi;
          AddSet(profiles,[Exponent(E),Size(LowerCentralSeries(E)[3])]);
        od;
        if q<256*num or (q=256*num and Length(profiles)<2) then Error("residual"); fi;
        if q=256*num then Add(ties,[n,i,z,q,m,num,profiles]); fi;
      od;
    od;
    Print("order=",n," pairs=",pairs," weak survivors=",weak,"\n");
  od;
  Print("maps=",total," strict ties=",ties,"\n");
  if total<>824 or Length(ties)<>2 then Error("totals"); fi;
end;;
S1Incoming();;
Print("DONE\n");
QUIT;
