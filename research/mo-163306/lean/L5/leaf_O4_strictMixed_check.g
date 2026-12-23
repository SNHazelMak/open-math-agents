SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
RunMixed := function()
  local F,K,Q,L4,counts,n,i,P,ab,N,B,D,E,G,R,b,V,J,nn,gamma,
        A,bb,ss,live;
  F := FrattiniSubgroup;
  K := X -> F(F(X));
  Q := X -> CommutatorSubgroup(F(X),X);
  L4 := X -> CommutatorSubgroup(CommutatorSubgroup(DerivedSubgroup(X),X),X);
  counts := [0,0,0,0,0,0,0];
  for n in [32,64,128] do
    for i in [1..NumberSmallGroups(n)] do
      if (n=64 and i mod 67<>1) or (n=128 and i mod 569<>1) then continue; fi;
      P := SmallGroup(n,i);
      if IsAbelian(P) then continue; fi;
      nn := NormalSubgroups(P);
      ab := Filtered(nn, X->Size(X)>1 and IsAbelian(X));
      for N in Filtered(nn,X->Index(P,X)=4 and IsSubgroup(X,F(P))) do
        for B in ab do
          if Size(ClosureGroup(N,B))<>n then continue; fi;
          counts[1] := counts[1]+1;
          D := CommutatorSubgroup(B,P);
          R := ClosureGroup(F(D),CommutatorSubgroup(D,P));
          if Q(P)<>ClosureGroup(Q(N),R) then Error("Q"); fi;
          if Size(R)=2 then
            counts[2] := counts[2]+1;
            if not IsSubgroup(R,CommutatorSubgroup(B,F(P))) then Error("scalar"); fi;
          fi;
          V := RightTransversal(B,Intersection(B,N));
          A := K(N);
          gamma := L4(N);
          live := 0;
          for b in V do
            if b in N then continue; fi;
            G := ClosureGroup(N,b);
            E := Subgroup(B,Concatenation([b^2],List(AsList(N),x->Comm(b,x))));
            if F(G)<>ClosureGroup(F(N),E) then Error("Frattini"); fi;
            if K(G)<>ClosureGroup(ClosureGroup(K(N),F(E)),CommutatorSubgroup(E,F(N))) then Error("K"); fi;
            A := ClosureGroup(A,K(G));
            bb := NormalClosure(G,Subgroup(G,[b]));
            ss := CommutatorSubgroup(CommutatorSubgroup(CommutatorSubgroup(bb,N),N),N);
            if L4(G)<>ClosureGroup(L4(N),ss) then Error("gamma4"); fi;
            if Size(ss)>1 then counts[3]:=counts[3]+1; fi;
            gamma := ClosureGroup(gamma,L4(G));
            if K(G)<>K(N) then live:=live+1; fi;
          od;
          if A<>K(P) or gamma<>L4(P) then Error("assembly"); fi;
          if live<>0 then counts[4]:=counts[4]+1; fi;
        od;
      od;
      for N in MaximalSubgroupClassReps(P) do
        for B in ab do
          if IsSubgroup(N,B) then continue; fi;
          D := CommutatorSubgroup(B,N);
          if IsSubgroup(Centre(P),D) and IsElementaryAbelian(D) then
            if not IsSubgroup(Centralizer(P,B),F(N)) then Error("binary central"); fi;
            counts[5]:=counts[5]+1;
          fi;
          R:=ClosureGroup(F(D),CommutatorSubgroup(D,N));
          if Size(R)<>2 then continue; fi;
          counts[6]:=counts[6]+1;
          for J in [N,Centre(N),F(N)] do
            if not IsSubgroup(R,CommutatorSubgroup(B,F(J))) then Error("square action"); fi;
            if not IsSubgroup(Centralizer(P,B),F(J)) then counts[7]:=counts[7]+1; fi;
          od;
        od;
      od;
    od;
    Print("through ",n," [planes, scalar, active4, activeK, central, rank1, movedPhi]=",counts,"\n");
  od;
end;;
RunMixed();

# Enumerate rank-two injective-doubling actions on E=F2^2.
PencilsMixed := function()
  local v,rk,add,act,sq,com,i,j,pairs,swaps,T,k,types;
  v := [0..3];
  add := function(x,y) return ((x+y) mod 2)+2*((QuoInt(x,2)+QuoInt(y,2)) mod 2); end;
  act := function(a,b) return add((b mod 2)*(a mod 4),QuoInt(b,2)*QuoInt(a,4)); end;
  T := x -> act(13,x);
  rk := f->Length(Set(v,f));
  sq := a->rk(x->add(act(a,x),act(a,act(a,x))));
  com := function(a,b) return rk(x->add(act(a,act(b,x)),act(b,act(a,x)))); end;
  types := [0,0]; pairs:=0; swaps:=0;
  for i in [1..15] do
    for j in [i+1..15] do
      k := add(i mod 4,j mod 4)+4*add(QuoInt(i,4),QuoInt(j,4));
      if j>=k or 2 in [sq(i),sq(j),sq(k),com(i,j)] then continue; fi;
      if ForAny([1..3],x->act(i,x)=0 and act(j,x)=0) then continue; fi;
      if not 9 in [i,j,k] then Error("identity missing"); fi;
      if sq(i)=4 or sq(j)=4 or sq(k)=4 then types[2]:=types[2]+1;
      else types[1]:=types[1]+1; fi;
    od;
  od;
  # rho=p, mu_h=p, mu_g=q. Columns lambda_i modulo d are coded by i.
  for i in [1..15] do
    for j in [1..15] do
      if act(i,1)<>2 or act(j,1)<>1 then continue; fi;
      if act(i,3)<>0 or act(j,2)<>act(i,1) then continue; fi;
      pairs:=pairs+1;
      if ForAll(v,x->T(act(i,T(x)))=add(act(i,x),act(j,x))) then swaps:=swaps+1; fi;
    od;
  od;
  Print("full doubling [split, field]=",types,"; transvection [before,after]=",[pairs,swaps],"\n");
  # The conjugate pair exists; the proof uses a weak lift, not its absence.
  if swaps<>1 then Error("transvection control"); fi;
end;;
PencilsMixed();
QUIT;
