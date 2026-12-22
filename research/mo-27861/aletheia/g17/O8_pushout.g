# O8_pushout: for a pair (I,Z) build the pushout extensions P_chi = (C x Z)/{(k,chi(k)^-1)}
# of a Schur cover C -> I along good chi : K -> Z, and report |Z(P_chi)|, Id(P/Z(P)), |Aut P_chi|.
# Usage: set PAIRS := [[p,m,i,z],...]; then Read this file.
LoadPackage("autpgrp");;
SizeScreen([240,100]);;
PushoutReport:=function(p,m,i,z,maxchi)
  local I,ep,C,iso,Cp,K,Kp,gens,Zg,zgen,values,rows,imgs,chi,D,emb1,emb2,Ngens,N,P,hom,
        cnt,res,A,good,k,x,cz;
  I:=SmallGroup(p^m,i);
  ep:=EpimorphismSchurCover(I);
  C:=Source(ep);
  iso:=IsomorphismPcGroup(C);
  Cp:=Image(iso);
  K:=Image(iso,Kernel(ep));
  Zg:=AbelianGroup(IsPcGroup,z);
  rows:=List(Filtered(AsList(Centre(I)),x->Order(x)=p),
             x->List(GeneratorsOfGroup(C),y->Image(iso,Comm(PreImagesRepresentative(ep,x),y))));
  gens:=IndependentGeneratorsOfAbelianGroup(K);
  values:=List(gens,x->Filtered(AsList(Zg),y->Order(x) mod Order(y)=0));
  D:=DirectProduct(Cp,Zg);
  emb1:=Embedding(D,1); emb2:=Embedding(D,2);
  cnt:=0; res:=[];
  for imgs in Cartesian(values) do
    chi:=GroupHomomorphismByImagesNC(K,Zg,gens,imgs);
    good:=ForAll(rows,r->ForAny(r,k->not IsOne(Image(chi,k))));
    if not good then continue; fi;
    cnt:=cnt+1;
    if cnt>maxchi then continue; fi;
    Ngens:=List(gens,k->Image(emb1,k)*Image(emb2,Image(chi,k))^-1);
    N:=NormalClosure(D,Subgroup(D,Ngens));
    hom:=NaturalHomomorphismByNormalSubgroup(D,N);
    P:=Image(hom);
    cz:=Centre(P);
    A:=AutomorphismGroup(P);
    x:=[Size(P),AbelianInvariants(cz),IdGroup(P/cz),Size(A),IsPGroup(A)];
    Print("PUSHOUT ",[p^m,i,z],"chi#",cnt," ",x,"\n");
    AddSet(res,x);
  od;
  Print("PUSHOUTSUMMARY ",[p^m,i,z]," good-chi ",cnt," distinct ",res,"\n");
  return res;
end;;
for pr in PAIRS do PushoutReport(pr[1],pr[2],pr[3],pr[4],pr[5]); od;
QUIT_GAP(0);
