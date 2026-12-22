SizeScreen([4000,24]);;
ReviewJoint:=function()
  local Y,U,A,Q,q,a,delta,R,T,n,m,k,s,all,ok,fix,d,e,b,c,y,z,u,v,els,gens,poss;
  Y:=AbelianGroup(IsPcGroup,[8,2,2,2]);
  gens:=IndependentGeneratorsOfAbelianGroup(Y);
  d:=First(gens,y->Order(y)=8); els:=Filtered(gens,y->Order(y)=2);
  e:=els[1]; b:=els[2]; c:=els[3]; U:=Subgroup(Y,[d,e]);
  q:=NaturalHomomorphismByNormalSubgroup(Y,U);
  Q:=Image(q); n:=0; m:=0; k:=0; s:=0; all:=[]; ok:=[];
  # Every subgroup U of type C8 x C2 is conjugate: its order-8 generator
  # splits and the complementary line extends to a basis of the C2^3 factor.
  els:=Filtered(Elements(U),y->Order(y)<=2);
  poss:=Cartesian(Filtered(Elements(U),y->Order(y)=8),[e,e*d^4],els,els);
  for v in poss do
    a:=GroupHomomorphismByImages(Y,Y,[d,e,b,c],[v[1],v[2],b*v[3],c*v[4]]);
    if not IsBijective(a) then Error("not automorphism"); fi;
    if 4 mod Order(a)<>0 then continue; fi;
    delta:=y->y^-1*Image(a,y);
    T:=Subgroup(Y,List(GeneratorsOfGroup(Y),delta));
    if not IsSubgroup(U,T) then continue; fi;
    n:=n+1;
    R:=Subgroup(Y,List(GeneratorsOfGroup(U),delta));
    if Size(R)<>4 then continue; fi;
    m:=m+1;
    if Index(ClosureGroup(R,FrattiniSubgroup(Y)),FrattiniSubgroup(Y))<>2
       or Index(ClosureGroup(T,FrattiniSubgroup(Y)),FrattiniSubgroup(Y))<>2 then continue; fi;
    k:=k+1;
    if not IsCyclic(U/R) then continue; fi;
    s:=s+1; Add(all,[AbelianInvariants(R),Size(T)]);
    # t^4H is fixed, nonzero in U/R, and is a norm of an exterior lift.
    fix:=Set(Elements(Y),y->y*Image(a,Image(a,y)));
    if not ForAny(fix,z->z in U and not z in R and Image(a,z)=z) then continue; fi;
    Add(ok,[AbelianInvariants(R),Size(T)]);
    if not IsElementaryAbelian(R) or R<>T then Error("joint bound"); fi;
  od;
  Print("C8 U=",AbelianInvariants(U)," quotient=",AbelianInvariants(Q),
    " tau=",n," image4=",m," ranks=",k," common cyclic quotient=",s,
    " before norm=",Collected(all)," after norm=",Collected(ok),"\n");
end;;
ReviewJoint();
QUIT;
