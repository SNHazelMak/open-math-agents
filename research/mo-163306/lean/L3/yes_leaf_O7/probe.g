SizeScreen([4000,24]);;
Candidate:=fail;;
Read("evolve/evaluate.g");;
Read("cosci/c1/test1/coho.g");;
Read("cosci/c1/test1/linear.g");;
O7Study:=function()
 local P,a,M,N,phi,e,S,T,B,i,j,c,tr,v,m,n,Ms,Ns;
 Read("cosci/c1/test1/cand_stem.g");
 P:=Candidate();a:=Pcgs(P);
 Ms:=[1,2,4,5,6,7,8,10,11,12]; Ns:=[3,4,6,5,9,8,7,11,10,12];
 M:=Subgroup(P,a{Ms});N:=Subgroup(P,a{Ns});
 phi:=GroupHomomorphismByImages(M,N,a{Ms},a{Ns});
 e:=H4Univ(P);
 S:=H4Restrict(e,M,IdentityMapping(M));T:=H4Restrict(e,M,phi);
 m:=H4Stem(e,M); n:=H4Stem(e,N);
 B:=NullspaceMat(S-T);
 Print("H2=",e.h," fixed iso dim ",Length(B)," stem ",List(m,v->Positions(v,Z(2)))," ",List(n,v->Positions(v,Z(2))),"\n");
 c:=Pcgs(e.E);
 for i in [1..12] do
  for j in [1..i] do
   if i=j then tr:=c[i]^2; else tr:=Comm(c[i],c[j]);fi;
   v:=ExponentsOfPcElement(c,tr){[13..Length(c)]}*Z(2);
   if not IsZero(v) then Print(i," ",j," ",Positions(v,Z(2))," ",Positions(B*v,Z(2)),"\n");fi;
  od;
 od;
 Print("basis ",List(B,v->Positions(v,Z(2))),"\n");
end;;
