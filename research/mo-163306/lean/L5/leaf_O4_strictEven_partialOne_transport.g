SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
PartialOneTransport:=function()
  local i,n,P,pairs,N,M,D,K,F,X,Y,B,C,I,E,A,U,V,T,W,w,c,b,h,Z,m,d,
    J,L,alpha,s,r,k,H,q,proj,Omega,test,count,power,lines,nu,cos,flat;
  count:=rec();
  test:=function(tag,cond)
    if not cond then Error(tag," ",[n,i]); fi;
    if not IsBound(count.(tag)) then count.(tag):=0; fi;
    count.(tag):=count.(tag)+1;
  end;
  Omega:=function(G,m) return Subgroup(G,Filtered(Elements(G),x->x^m=One(G))); end;
  nu:=G->Number(Elements(G),x->x^2=One(G));
  for n in [16,32] do
    for i in [1..NumberSmallGroups(n)] do
      P:=SmallGroup(n,i);
      F:=Filtered(NormalSubgroups(P),H->Index(P,H)=4);
      for N in Filtered(F,H->IsElementaryAbelian(P/H)) do
        lines:=Filtered(MaximalSubgroups(P),G->IsSubset(G,N));
        cos:=List(lines,G->nu(G)-nu(N));
        test("count",Sum(cos)=nu(P)-nu(N));
        for M in Filtered(F,H->IsCyclic(P/H) and Size(ClosureGroup(N,H))=n) do
          D:=Intersection(M,N);
          K:=Filtered(Elements(P),x->x^2 in M);
          test("even",ForAll(Elements(Omega(P,2)),x->x in K));
          if nu(M)=nu(N) and Sum(cos)=0 then
            test("noOutside",Omega(M,2)=Omega(D,2) and Omega(N,2)=Omega(D,2));
          fi;
        od;
      od;
      F:=Filtered(NormalSubgroups(P),IsAbelian);
      for B in F do
        for C in F do
          if B=C or AbelianInvariants(B)<>AbelianInvariants(C) then continue; fi;
          I:=Intersection(B,C);
          if Index(B,I)<>4 or not IsElementaryAbelian(B/I) or not IsElementaryAbelian(C/I) then continue; fi;
          for w in Filtered(Elements(C),x->Order(x)=2 and not x in I) do
            for m in [2,4,8] do
              if Exponent(C)<=m then continue; fi;
              power:=G->Subgroup(G,List(GeneratorsOfGroup(G),x->x^m));
              if power(B)=power(C) then continue; fi;
              E:=Omega(C,m); A:=Omega(I,m);
              test("torsion",E=ClosureGroup(A,w) and Index(Omega(B,m),A)=2 and
                Index(power(B),power(I))=2 and Index(power(C),power(I))=2);
            od;
          od;
        od;
      od;
    od;
  od;
  # A nonabelian ambient group is not needed to exercise the power cut:
  # two distinct primitive squares with a common elementary intersection.
  P:=AbelianGroup([4,4,2,2]); n:=Size(P); i:=0;
  h:=GeneratorsOfGroup(P);
  I:=Subgroup(P,[h[1]^2,h[2]^2]); B:=ClosureGroup(I,Subgroup(P,[h[1],h[3]]));
  C:=ClosureGroup(I,Subgroup(P,[h[2],h[4]])); w:=h[4];
  test("powerControl",Intersection(B,C)=I and
    Omega(C,2)=ClosureGroup(I,w) and Index(Omega(B,2),I)=2 and
    FrattiniSubgroup(B)<>FrattiniSubgroup(C));
  # Test the inclusion used in stable-action descent with cyclic and noncyclic S.
  for n in [16,32] do
    for i in [1..NumberSmallGroups(n)] do
      P:=SmallGroup(n,i);
      if IsAbelian(P) then continue; fi;
      for C in Filtered(NormalSubgroups(P),IsAbelian) do
        for w in Filtered(Elements(Intersection(C,Centre(P))),x->Order(x)=2) do
          for I in Filtered(MaximalSubgroups(C),H->not w in H and IsNormal(P,H)) do
            for H in [P,DerivedSubgroup(P),Centralizer(P,Omega(C,2))] do
              J:=CommutatorSubgroup(C,H);
              test("centralExtension",J=CommutatorSubgroup(I,H));
              test("fixedKernel",Centralizer(H,Omega(C,2))=Centralizer(H,Omega(I,2)));
              if Size(J)>1 then test("movingExtension",IsSubset(I,J)); fi;
            od;
          od;
        od;
      od;
    od;
  od;
  return count;
end;;
Print("Transport: ",PartialOneTransport(),"\n");
QUIT;
