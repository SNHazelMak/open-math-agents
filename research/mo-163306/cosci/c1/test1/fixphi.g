SizeScreen([4000,24]);;
Read("cosci/c1/test1/cand_cross.g");;
Read("cosci/c1/test1/coho.g");;
Read("cosci/c1/test1/linear.g");;
H4Match:=function()
 local P,a,M,N,phi,e,S,T,W,B,sol,m,n,st,ok,i,j,bs,A;
 P:=Candidate();a:=Pcgs(P);
 M:=Subgroup(P,a{[1,2,4,5,6,7,8,10,11]});N:=Subgroup(P,a{[3..11]});
 phi:=GroupHomomorphismByImages(M,N,a{[1,2,4,5,6,7,8,10,11]},a{[3,4,6,5,9,8,7,11,10]});
 e:=H4Univ(P);
 S:=H4Restrict(e,M,IdentityMapping(M));T:=H4Restrict(e,M,phi);
 m:=H4Stem(e,M); n:=H4Stem(e,N);
 B:=NullspaceMat(S-T);
 st:=Filtered(AsList(VectorSpace(GF(2),B)),v->not IsZero(m*v) and not IsZero(n*v));
 Print("H2=",e.h," fixed iso dim ",Length(B)," stem solutions ",Length(st),"\n");
 Print("stem images ",Collected(List(st,v->List(n*v,IntFFE))),"\n");
 if st<>[] then
  bs:=List(st,v->Sum([1..e.h],k->2^(k-1)*IntFFE(v[k])));
  Print("smallest stem tail masks ",Set(bs){[1..Minimum(16,Length(bs))]},"\n");
  for i in [1..Length(n)] do
   j:=PositionProperty(st,v->not IsZero((n*v)[i]));
   if j<>fail then Print("tail ",i," ",bs[j]," support ",Positions(st[j]*e.tail,One(GF(2))),"\n");fi;
  od;
 fi;
end;;
H4Match();QUIT;
