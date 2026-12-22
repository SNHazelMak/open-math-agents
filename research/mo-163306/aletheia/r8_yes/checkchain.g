SizeScreen([4000,24]);; LoadPackage("smallgrp");; LoadPackage("io");;
Read("chain.g");;
Read("verify.g");;
CheckChain8:=function(m,k)
  local p,P,D,M,N,H,K,R,rm,rn,m2,n2,T,tm,tn;
  p:=Chain8(m,k); P:=p[1]; M:=p[2]; N:=p[3]; D:=p[4]; H:=DerivedSubgroup(D);
  R:=X->ClosureGroup(CommutatorSubgroup(DerivedSubgroup(X),X),FrattiniSubgroup(DerivedSubgroup(X)));
  K:=R(D); rm:=R(M); rn:=R(N);
  m2:=FrattiniSubgroup(DerivedSubgroup(M)); n2:=FrattiniSubgroup(DerivedSubgroup(N));
  T:=function(X)
    local f,E;
    f:=NaturalHomomorphismByNormalSubgroup(X,DerivedSubgroup(X));
    E:=PreImage(f,Omega(Image(f),2,1));
    return ClosureGroup(CommutatorSubgroup(DerivedSubgroup(X),E),FrattiniSubgroup(DerivedSubgroup(X)));
  end;
  tm:=T(M); tn:=T(N);
  if AbelianInvariants(D)<>[2,2,2,2,2] or not IsTrivial(K)
    or Intersection(DerivedSubgroup(M),DerivedSubgroup(N))<>H
    or Size(DerivedSubgroup(P))<>16*Size(H)
    or not IsSubgroup(H,rm) or IsSubgroup(H,rn)
    or Size(rm)<>(k/2)^2 or Size(rn)<>m
    or Size(m2)<>(k/2)^2 or Size(n2)<>m/2 or tm<>rm or Size(tn)<>m/2
    or AbelianInvariants(N)<>[2,2,2,4] or AbelianInvariants(M)<>AbelianInvariants(N)
    then Error("chain mismatch"); fi;
  Print("CHAIN ",m," ",k," H ",Size(H)," R ",Size(rm)," ",Size(rn)," squares ",Size(m2)," ",Size(n2)," T ",Size(tm)," ",Size(tn),"\n");
  Audit8(p);
end;;
CheckChain8(M8,K8);
Print("ALLDONE\n");
QUIT;
