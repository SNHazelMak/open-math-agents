SizeScreen([200,100]);;
P3Rank:=function(m)
  local i,I,w,u,z,v,e,t,sz,a,Z,h,mul,n,cnt,k,r,s,ep,K,C,gens,imgs,rows,chi,vals;
  cnt:=[0,0,0,0];
  for i in [1..NrSmallGroups(2^m)] do
    I:=SmallGroup(2^m,i);
    w:=SortedList(AbelianInvariants(I));
    if Length(w)<>2 or IsAbelian(I) then continue; fi;
    v:=m-LogInt(Size(Centre(I)),2);
    if v>3 then continue; fi;
    for z in [[2,4],[4,4],[2,8]] do
      if Product(z)*Size(I)<=256 or v+LogInt(Product(z),2)+2>8 then continue; fi;
      t:=Product(w,x->Product(z,y->Gcd(x,y)));
      if t*2^v>256 or Exponent(Centre(I))>Maximum(z) then continue; fi;
      cnt[1]:=cnt[1]+1;
      a:=AbelianInvariantsMultiplier(I);
      if Maximum(Concatenation([1],a))<Exponent(Centre(I)) then continue; fi;
      cnt[2]:=cnt[2]+1;
      Z:=AbelianGroup(z);
      sz:=Size(AutomorphismGroup(I))*Size(AutomorphismGroup(Z));
      mul:=Product(a,x->Product(z,y->Gcd(x,y)));
      if sz>=256*mul then continue; fi;
      cnt[3]:=cnt[3]+1;
      ep:=EpimorphismSchurCover(I);
      K:=Kernel(ep); C:=Source(ep);
      if Size(K)<>Product(a) or not IsSubgroup(Centre(C),K) or not IsSubgroup(DerivedSubgroup(C),K) then Error("cover"); fi;
      gens:=IndependentGeneratorsOfAbelianGroup(K);
      imgs:=List(gens,x->Filtered(AsList(Z),y->Order(x) mod Order(y)=0));
      rows:=List(Filtered(AsList(Centre(I)),x->Order(x)=2),x->List(GeneratorsOfGroup(C),y->Comm(PreImagesRepresentative(ep,x),y)));
      r:=0;
      for vals in Cartesian(imgs) do
        chi:=GroupHomomorphismByImagesNC(K,Z,gens,vals);
        if ForAll(rows,s->ForAny(s,k->not IsOne(Image(chi,k)))) then r:=r+1; fi;
      od;
      Print("maps ",[m,i,w,z,v,t,sz,a,r],"\n");
      if sz>256*r then continue; fi;
      cnt[4]:=cnt[4]+1;
    od;
  od;
  Print("m=",m," counts=",cnt,"\n");
end;;
for m in [5..7] do P3Rank(m); od;
Print("DONE\n");
QUIT;
