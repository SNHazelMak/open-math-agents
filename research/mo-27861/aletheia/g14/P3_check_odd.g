# Independent order-3^6 quotient check of the odd-prime |Out|=p analysis.
SizeScreen([220,100]);;
P3Odd:=function()
  local i,I,w,b,v,e,t,mu,cnt,s,r,ep,K,C,gens,Z,imgs,vals,chi,rows,good,prof,cl,d;
  cnt:=[0,0,0,0,0,0];
  prof:=[];
  for i in [1..NrSmallGroups(729)] do
    I:=SmallGroup(729,i);
    if IsAbelian(I) then continue; fi;
    w:=Reversed(SortedList(AbelianInvariants(I)));
    b:=Reversed(SortedList(AbelianInvariants(Centre(I))));
    v:=LogInt(Index(I,Centre(I)),3);
    cl:=NilpotencyClassOfGroup(I)+1;
    for e in [2..4] do
      if Maximum(w)<3^e then continue; fi;
      t:=Sum(w,x->LogInt(Gcd(x,3^e),3));
      if t+v>7 or Length(b)>Length(w)
         or ForAny([1..Length(b)],j->b[j]>Minimum(w[j],3^e)) then continue; fi;
      cnt[1]:=cnt[1]+1;
      mu:=AbelianInvariantsMultiplier(I);
      if Maximum(Concatenation([1],mu))<b[1] then continue; fi;
      cnt[2]:=cnt[2]+1;
      s:=Size(AutomorphismGroup(I))*2*3^(e-1);
      if s>=3^7*Product(mu,x->Gcd(x,3^e)) then continue; fi;
      cnt[3]:=cnt[3]+1;
      ep:=EpimorphismSchurCover(I); K:=Kernel(ep); C:=Source(ep);
      if Size(K)<>Product(mu) or not IsSubgroup(Centre(C),K) or not IsSubgroup(DerivedSubgroup(C),K) then Error("cover"); fi;
      gens:=IndependentGeneratorsOfAbelianGroup(K); Z:=CyclicGroup(3^e);
      imgs:=List(gens,x->Filtered(AsList(Z),y->Order(x) mod Order(y)=0));
      rows:=List(Filtered(AsList(Centre(I)),x->Order(x)=3),
           x->List(GeneratorsOfGroup(C),y->Comm(PreImagesRepresentative(ep,x),y)));
      good:=0;
      for vals in Cartesian(imgs) do
        chi:=GroupHomomorphismByImagesNC(K,Z,gens,vals);
        if ForAll(rows,r->ForAny(r,d->not IsOne(Image(chi,d)))) then good:=good+1; fi;
      od;
      Print("i,e,class,w,b,v,t,autProduct,mult,good ",[i,e,cl,w,b,v,t,s,mu,good],"\n");
      if good=0 then continue; fi;
      cnt[4]:=cnt[4]+1;
      Add(prof,[cl,w,b]);
      if s<=3^7*good then
        cnt[5]:=cnt[5]+1;
        Print("needs proof ",i," ",e,"\n");
      fi;
    od;
  od;
  Print("counts ",cnt," profiles ",Collected(prof),"\nDONE\n");
end;;
P3Odd();
QUIT;
