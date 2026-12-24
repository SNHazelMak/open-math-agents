SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
L9Half:=function()
  local G,n,i,A,sub,X,Y,pairs,K,half,maximal,h,k,x,y,E,F,idx,started,counts;
  started:=Runtime(); counts:=[0,0,0,0,0];
  for n in [8,16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-started>70000 then break; fi;
      G:=SmallGroup(n,i);
      if IsAbelian(G) then continue; fi;
      sub:=AllSubgroups(G);
      for A in Filtered(NormalSubgroups(G),x->IsAbelian(x) and Size(x)>=4) do
        pairs:=Filtered(sub,x->IsSubset(x,A) and x<>A);
        idx:=x->Index(A,Centralizer(A,x));
        if ForAll(pairs,x->idx(x)>=2*Index(x,A)) then
          counts[1]:=counts[1]+1;
          half:=Filtered(pairs,x->idx(x)=2*Index(x,A));
          maximal:=Filtered(half,x->not ForAny(half,y->x<>y and IsSubset(y,x)));
          for X in Filtered(maximal,x->IsNormal(G,x)) do
            for Y in Difference(maximal,[X]) do
              counts[2]:=counts[2]+1;
              E:=Centralizer(A,X); F:=Centralizer(A,Y);
              if Intersection(X,Y)<>A or ClosureGroup(E,F)<>A or
                  not IsTrivial(CommutatorSubgroup(CommutatorSubgroup(A,Y),X)) then
                Error("distinct maximal halves");
              fi;
            od;
          od;
        fi;
        if not ForAll(pairs,x->idx(x)>=Index(x,A)) then continue; fi;
        half:=Filtered(pairs,x->idx(x)=Index(x,A)); Add(half,A);
        h:=Maximum(List(half,Size));
        for K in Filtered(MaximalSubgroups(G),x->IsSubset(x,A)) do
          if Index(Centralizer(A,K),Centralizer(A,G))<>2 then continue; fi;
          k:=Maximum(List(Filtered(half,x->IsSubset(K,x)),Size));
          if not h in [k,2*k] then Error("tight ratio"); fi;
          counts[3]:=counts[3]+1;
          if h>k then counts[4]:=counts[4]+1; fi;
          for X in Filtered(half,x->not IsSubset(K,x)) do
            if not Intersection(K,X) in half then Error("even restriction"); fi;
            counts[5]:=counts[5]+1;
          od;
        od;
      od;
    od;
  od;
  Print("half [strict,pairs,tight tests,odd,restrictions]=",counts,"\n");
end;;

L9Frattini:=function()
  local n,i,G,subs,M,N,D,B,J,H,F,E,counts,started;
  counts:=[0,0,0,0]; started:=Runtime();
  for n in [16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-started>50000 then break; fi;
      G:=SmallGroup(n,i);
      subs:=NormalSubgroups(G);
      for M in Filtered(subs,x->Index(G,x)=4 and IsCyclic(G/x)) do
        for N in Filtered(subs,x->Index(G,x)=4 and IsElementaryAbelian(G/x)) do
          if IdGroup(M)<>IdGroup(N) then continue; fi;
          D:=Intersection(M,N);
          if Index(N,D)<>4 then continue; fi;
          counts[1]:=counts[1]+1;
          for B in Filtered(subs,x->IsSubset(M,x) and IsAbelian(x) and ClosureGroup(x,D)=M) do
            J:=ClosureGroup(FrattiniSubgroup(B),CommutatorSubgroup(B,M));
            if J=TrivialSubgroup(G) then Error("zero kernel"); fi;
            counts[2]:=counts[2]+1;
            for H in Filtered(subs,x->IsSubset(D,x) and IsSubset(x,J)) do
              F:=ClosureGroup(H,FrattiniSubgroup(M)); E:=ClosureGroup(H,FrattiniSubgroup(N));
              if not IsSubset(E,F) or F=E then Error("Frattini gap"); fi;
              counts[3]:=counts[3]+1;
              if H<>J then counts[4]:=counts[4]+1; fi;
            od;
          od;
        od;
      od;
    od;
  od;
  Print("Frattini [pairs,supplements,tests,larger]=",counts,"\n");
end;;
L9HalvesModel:=function()
  local V,E,I,M,N,p,G,A,X,Y,Z,k,t,v,tests;
  tests:=0;
  for k in [6..8] do
    V:=GF(2)^k; E:=Elements(V); I:=IdentityMat(k,GF(2));
    p:=f->PermList(List(E,x->Position(E,f(x))));
    A:=Group(List(BasisVectors(Basis(V)),v->p(x->x+v)));
    M:=MutableCopyMat(I); M[1]:=I[1]+I[5]; M[2]:=I[2]+I[6];
    X:=ClosureGroup(A,p(x->x*M));
    for t in [5..k-1] do
      N:=MutableCopyMat(I); N[3]:=I[3]+I[t]; N[4]:=I[4]+I[t+1];
      Y:=ClosureGroup(A,p(x->x*N)); G:=ClosureGroup(X,Y);
      Z:=ClosureGroup(A,p(x->x*M*N));
      if Index(A,Centralizer(A,X))<>4 or Index(A,Centralizer(A,Y))<>4 or
         Index(A,Centralizer(A,Z))<4 or Index(A,Centralizer(A,G))<>16 or
         ClosureGroup(Centralizer(A,X),Centralizer(A,Y))<>A or
         not IsTrivial(CommutatorSubgroup(CommutatorSubgroup(A,Y),X)) then
        Error("independent halves");
      fi;
      tests:=tests+1;
    od;
  od;
  Print("independent maximal half pairs=",tests,"\n");
end;;
L9HalvesModel();;
L9Half();;
L9Frattini();;
QUIT;
