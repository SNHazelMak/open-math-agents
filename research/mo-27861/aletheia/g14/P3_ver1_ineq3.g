# Verifier: direct test of inequality (3) of §5 on actual groups:
# |Aut I||Aut Z| <= |Aut P| * R(I,Z),  I=P/Z(P), Z=Z(P), R = number of good maps K->Z.
SizeScreen([200,100]);;
Pairs:=function(I,Z,inv)
  local ep,C,K,gens,values,rows,imgs,chi,r,q,k;
  ep:=EpimorphismSchurCover(I);
  C:=Source(ep); K:=Kernel(ep);
  if Size(K)<>Product(inv) or not IsSubgroup(Centre(C),K)
      or not IsSubgroup(DerivedSubgroup(C),K) then return fail; fi;
  rows:=List(Filtered(AsList(Centre(I)),x->Order(x)=2),
             x->List(GeneratorsOfGroup(C),y->Comm(PreImagesRepresentative(ep,x),y)));
  if Size(K)=1 then
    if ForAll(rows,r->ForAny(r,k->not IsOne(k))) then return 1; else return 0; fi;
  fi;
  gens:=IndependentGeneratorsOfAbelianGroup(K);
  values:=List(gens,x->Filtered(AsList(Z),y->Order(x) mod Order(y)=0));
  q:=0;
  for imgs in Cartesian(values) do
    chi:=GroupHomomorphismByImagesNC(K,Z,gens,imgs);
    if ForAll(rows,r->ForAny(r,k->not IsOne(Image(chi,k)))) then q:=q+1; fi;
  od;
  return q;
end;;
cnt:=[0,0];;
CheckP:=function(P)
  local Zc,I,Zg,R,lhs,rhs;
  if IsAbelian(P) then return; fi;
  Zc:=Centre(P); I:=P/Zc;
  Zg:=AbelianGroup(AbelianInvariants(Zc));
  if Size(Zg)^Length(AbelianInvariantsMultiplier(I))>4096 then cnt[2]:=cnt[2]+1; return; fi;
  R:=Pairs(I,Zg,AbelianInvariantsMultiplier(I));
  if R=fail then Print("COVER FAIL ",IdGroup(P),"\n"); return; fi;
  lhs:=Size(AutomorphismGroup(I))*Size(AutomorphismGroup(Zg));
  rhs:=Size(AutomorphismGroup(P))*R;
  cnt[1]:=cnt[1]+1;
  if lhs>rhs then Print("INEQ3 FAIL ",IdGroup(P)," ",[lhs,rhs,R],"\n"); fi;
end;;
for k in [3..6] do for i in [1..NrSmallGroups(2^k)] do CheckP(SmallGroup(2^k,i)); od; Print("order ",2^k," ",cnt,"\n"); od;
Read("P3_ver1_list.g");
for x in CensusList do CheckP(SmallGroup(x[1],x[2])); od;
Print("census list ",cnt,"\n");
for i in [1,51..2301] do CheckP(SmallGroup(128,i)); od;
Print("order 128 sample ",cnt,"\n");
Print("DONE\n");
QUIT;
