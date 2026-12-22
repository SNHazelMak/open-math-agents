# Verifier: §5 central-quotient search with weakened filters.
# Dropped: multiplier-exponent filter, Z(I)-fit filter, exp W>=4, b[1]<=e,
# m=7 => exp W >= e.  Kept only: |I|=2^m, m in 4..7, m+n>=9,
# v + log|Hom(W,Z)| <= 8 (Adney-Yen + Hom(W,Z) <= Hom(U,Z)),
# Second run (cover2): t is bounded below via U' = W with top factor raised to exp Z, by (1).`n# raw filter |Aut I||Aut Z| < 256|Hom(K,Z)|, then exact R via (3).
SizeScreen([240,100]);;
Pairs:=function(I,Z,inv)
  local ep,C,K,gens,values,rows,imgs,chi,r,q,k;
  ep:=EpimorphismSchurCover(I);
  C:=Source(ep); K:=Kernel(ep);
  if Size(K)<>Product(inv) or not IsSubgroup(Centre(C),K)
      or not IsSubgroup(DerivedSubgroup(C),K) then return fail; fi;
  if Size(K)=1 then return 0; fi;
  gens:=IndependentGeneratorsOfAbelianGroup(K);
  values:=List(gens,x->Filtered(AsList(Z),y->Order(x) mod Order(y)=0));
  rows:=List(Filtered(AsList(Centre(I)),x->Order(x)=2),
             x->List(GeneratorsOfGroup(C),y->Comm(PreImagesRepresentative(ep,x),y)));
  q:=0;
  for imgs in Cartesian(values) do
    chi:=GroupHomomorphismByImagesNC(K,Z,gens,imgs);
    if ForAll(rows,r->ForAny(r,k->not IsOne(Image(chi,k)))) then q:=q+1; fi;
  od;
  return q;
end;;
Zlist:=[[4],[8],[16],[32],[64],[4,2],[8,2],[4,4],[16,2],[8,4],[4,2,2]];;
stats:=[0,0,0];;
for m in [5..7] do
  for i in [1..NrSmallGroups(2^m)] do
    I:=SmallGroup(2^m,i);
    if IsAbelian(I) then continue; fi;
    w:=AbelianInvariants(I);
    v:=LogInt(Index(I,Centre(I)),2);
    mul:=fail; ar:=fail;
    for z in Zlist do
      n:=LogInt(Product(z),2);
      if m+n<9 then continue; fi;
      uu:=Reversed(SortedList(w)); uu[1]:=Maximum(uu[1],z[1]);  # (1): exp U >= exp Z, U maps onto W
      t:=Product(uu,x->Product(z,y->Gcd(x,y)));
      if 2^v*t>256 then continue; fi;
      stats[1]:=stats[1]+1;
      if mul=fail then mul:=AbelianInvariantsMultiplier(I); fi;
      if ar=fail then ar:=Size(AutomorphismGroup(I)); fi;
      ZgrpV1:=AbelianGroup(z);
      s:=ar*Size(AutomorphismGroup(ZgrpV1));
      raw:=Product(mul,x->Product(z,y->Gcd(x,y)));
      if s>=256*raw then continue; fi;
      stats[2]:=stats[2]+1;
      good:=Pairs(I,ZgrpV1,mul);
      if good=fail or good*256>=s then
        stats[3]:=stats[3]+1;
        Print("SURVIVOR ",[2^m,i,z,good,s,v,Reversed(SortedList(w)),mul],"\n");
      fi;
    od;
  od;
  Print("m=",m," stats ",stats,"\n");
od;
Print("DONE\n");
QUIT;
