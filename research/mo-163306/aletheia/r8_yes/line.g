SizeScreen([4000,24]);; LoadPackage("smallgrp");; LoadPackage("io");;
Read("chain.g");;
Line8:=function(m,k)
  local p,M,N,D,E,L,R,eM,eN,lM,lN,rM,rN;
  p:=Chain8(m,k); M:=p[2]; N:=p[3]; D:=p[4];
  E:=function(X)
    local f;
    f:=NaturalHomomorphismByNormalSubgroup(X,DerivedSubgroup(X));
    return PreImage(f,Omega(Image(f),2,1));
  end;
  L:=function(X,Y)
    local U;
    U:=DerivedSubgroup(Y);
    return ClosureGroup(CommutatorSubgroup(U,X),FrattiniSubgroup(U));
  end;
  eM:=E(M); eN:=E(N);
  rM:=L(M,M); rN:=L(N,N); lM:=L(M,eM); lN:=L(N,eN);
  if not ForAll([eM,eN],X->IsSubgroup(X,D) and Size(X)=2*Size(D))
    or Size(lM)<>(k/2)^2 or Size(lN)<>1 or Size(rM)<>(k/2)^2 or Size(rN)<>m
    then Error("characteristic subgroups"); fi;
  Print("LINE ",m," ",k," R ",Size(rM)," ",Size(rN)," L ",Size(lM)," ",Size(lN),"\n");
end;;
Line8(M8,K8);
Print("ALLDONE\n");
QUIT;
