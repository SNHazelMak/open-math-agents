SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Om:=B->Subgroup(B,Filtered(AsList(B),x->x^2=One(B)));;
Pow:=function(B,k) return Subgroup(B,List(GeneratorsOfGroup(B),x->x^k)); end;;
PL7run:=function(ORDERS) local n,i,M,ZM,B,U,S,H,Ecap,Ds,cnt; cnt:=rec(inst:=0,omU:=0,omBig:=0,elemImg:=0,beta:=0,Tin:=0);;
for n in ORDERS do
 for i in [1..NumberSmallGroups(n)] do
  M:=SmallGroup(n,i);
  if IsAbelian(M) then continue; fi;
  ZM:=Centre(M);
  if Exponent(ZM)>2 then continue; fi;
  for B in NormalSubgroups(M) do
   if Size(B)<16 or not IsAbelian(B) then continue; fi;
   U:=Intersection(B,ZM);
   if U<>ZM then continue; fi;
   S:=ClosureGroup(U,ClosureGroup(Pow(B,2),CommutatorSubgroup(B,M)));
   if Index(S,U)<4 or IsCyclic(S/U) then continue; fi;
   H:=Centralizer(M,B);
   if ForAny(RightTransversal(M,H),g->not g in H and Index(B,Centralizer(B,g))<4) then continue; fi;
   Ecap:=Subgroup(B,Filtered(AsList(B),x->IsSubgroup(U,Group(List(GeneratorsOfGroup(M),g->Comm(x,g))))));
   # nEcapd normal D with M/D=C2^2, M=BD, [B:T]=4, E+T<>B, S<=T
   Ds:=Filtered(NormalSubgroups(M),D->Index(M,D)=4 and IsElementaryAbelian(M/D) and Index(B,Intersection(B,D))=4 and IsSubgroup(D,S) and IsSubgroup(D,U));
   Ds:=Filtered(Ds,D->ClosureGroup(Ecap,Intersection(B,D))<>B);
   if Ds=[] then continue; fi;
   cnt.inst:=cnt.inst+1;
   if Om(S)=U then cnt.omU:=cnt.omU+1;
     if IsSubgroup(ClosureGroup(Pow(S,2),U),Pow(B,2)) then cnt.beta:=cnt.beta+1; Print("BETA-FAIL ",[n,i],"\n"); fi;
   else cnt.omBig:=cnt.omBig+1; fi;
   if IsSubgroup(H,FrattiniSubgroup(M)) then cnt.elemImg:=cnt.elemImg+1; fi;
   Print([n,i,Size(B),Size(U),AbelianInvariants(S/U),Om(S)=U,IsSubgroup(H,FrattiniSubgroup(M)),Size(M/H)],"\n");
  od;
 od;
od;
Print("RESULT ",cnt,"\n"); end;;


