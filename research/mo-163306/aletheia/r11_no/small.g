SizeScreen([3000,24]);;
LoadPackage("smallgrp");;
R11:=function(Y)
  local F;
  F:=DerivedSubgroup(Y);
  return ClosureGroup(FrattiniSubgroup(F),CommutatorSubgroup(F,Y));
end;;
Even11:=function(Y)
  local F;
  F:=DerivedSubgroup(Y);
  return Subgroup(Y,Filtered(Elements(Y),z->z^2 in F));
end;;
Check11:=function(n,startid,endId,budget)
  local i,P,N,F,G,K,T,D,H,J,M,X,L,t,g,m,d,a,b,
        ns,ms,els,qs,ct,start,iv,w,u,f,MX;
  start:=Runtime(); ct:=List([1..10],j->0);
  for i in [startid..endId] do
    if Runtime()-start>budget then break; fi;
    P:=SmallGroup(n,i); els:=Elements(P); iv:=Filtered(els,a->Order(a)=2);
    X:=DerivedSubgroup(P); K:=R11(P); MX:=MaximalSubgroups(P);
    ct[1]:=ct[1]+1;
    if IsAbelian(X) and IsElementaryAbelian(K) and IsSubgroup(Centre(P),K) then
      ct[2]:=ct[2]+1;
      for a in GeneratorsOfGroup(P) do for b in els do
        f:=Comm(a,b);
        if Comm(a^2,b)<>f^2*Comm(f,a) or Comm(a,b^2)<>f^2*Comm(f,b)
          or not Comm(a^2,b) in K or Comm(a^4,b)<>One(P) then Error("class 3 powers"); fi;
      od; od;
    fi;
    for N in MX do
      g:=First(iv,a->not a in N); if g=fail then continue; fi;
      ct[3]:=ct[3]+1;
      F:=DerivedSubgroup(N);
      if K<>ClosureGroup(FrattiniSubgroup(X),CommutatorSubgroup(X,N)) then Error("split R"); fi;
      for a in GeneratorsOfGroup(N) do
        if Comm(a,g)^g<>Comm(a,g)^-1 then Error("inversion"); fi;
      od;
      if Number(AbelianInvariants(N),a->a=4)=1 and Maximum(AbelianInvariants(N))=4
        and Number(AbelianInvariants(P),a->a=4)=1 then
        if Even11(P)<>ClosureGroup(Even11(N),g) then Error("intrinsic even"); fi;
        ct[4]:=ct[4]+1;
      fi;
    od;
    if Length(MX)<7 or not ForAny(AbelianInvariants(P),a->a>=4) then continue; fi;
    qs:=Set(Concatenation(List(MX,MaximalSubgroups)));
    ns:=Filtered(qs,a->IsSubgroup(a,X) and IsElementaryAbelian(P/a));
    ms:=Filtered(qs,a->IsSubgroup(a,X) and IsCyclic(P/a));
    for N in ns do
      if Runtime()-start>budget then break; fi;
      F:=DerivedSubgroup(N);
      for M in ms do
        D:=Intersection(M,N);
        if Index(N,D)<>4 then continue; fi;
        H:=DerivedSubgroup(M); J:=Intersection(H,F); T:=ClosureGroup(H,F);
        t:=First(GeneratorsOfGroup(N),a->not a^2 in D);
        ct[5]:=ct[5]+1;
        if ClosureGroup(H,List(GeneratorsOfGroup(D),a->Comm(a,t)))<>T
          or ClosureGroup(H,List(GeneratorsOfGroup(M),a->Comm(a,t)))<>X
          or not IsSubgroup(J,DerivedSubgroup(D)) then Error("two images"); fi;
        if not IsElementaryAbelian(D/F) or Exponent(N/F)<>4 then continue; fi;
        ct[6]:=ct[6]+1;
        if IsElementaryAbelian(F/J) and IsSubgroup(J,CommutatorSubgroup(F,N)) then
          for d in GeneratorsOfGroup(D) do
            if not Comm(d,t^2) in J then Error("double action"); fi;
          od;
          ct[7]:=ct[7]+1;
        fi;
        for g in iv do
          if g in N then continue; fi;
          m:=g; if not g in M then m:=g*t^-2; fi;
          if not m in M or not m^2 in F then Error("shifted lift"); fi;
          ct[8]:=ct[8]+1;
          G:=ClosureGroup(N,g);
          if Number(AbelianInvariants(G),a->a=4)=1 then
            L:=ClosureGroup(ClosureGroup(D,t^2),g);
            if L<>Even11(G) then Error("line even"); fi;
            ct[9]:=ct[9]+1;
            if IsElementaryAbelian(F) and IsElementaryAbelian(H) and IsSubgroup(Centre(P),J)
              and IsSubgroup(J,CommutatorSubgroup(F,P)) and IsSubgroup(J,CommutatorSubgroup(H,P)) then
              u:=CommutatorSubgroup(CommutatorSubgroup(D,Subgroup(P,[m])),D);
              w:=CommutatorSubgroup(Subgroup(P,[Comm(t^2,g)]),D);
              if ClosureGroup(u,w)<>CommutatorSubgroup(DerivedSubgroup(L),L) then Error("line triples"); fi;
              ct[10]:=ct[10]+1;
            fi;
          fi;
        od;
      od;
    od;
  od;
  Print("n=",n," first=",startid," counters=",ct," ms=",Runtime()-start,"\n");
end;;
Check11(16,1,14,5000);
Check11(32,1,51,12000);
Check11(64,1,267,60000);
Check11(128,2120,2328,45000);
Print("DONE small\n");
QUIT;
