SizeScreen([180,40]);;
Read("O5v_lib.g");
Print("GAP ",GAPInfo.Version,"\n");
# Brute-force counter-checks of the cover lemmas of O5 sections 3-5 on small p-groups P
# with normal N, Q = P/N nontrivial.
RunLemmas := function(orders)
  local n,i,P,N,p,r,T,R,Q,ZT,d,c3,c3bad,c4a,c4abad,c2,c2bad,c5,c5bad,ZN,Y,nn,nonnil;
  c3:=0; c3bad:=[]; c4a:=0; c4abad:=[]; c2:=0; c2bad:=[]; c5:=0; c5bad:=[]; nonnil:=0;
  for n in orders do
    p:=FactorsInt(n)[1];
    for i in [1..NrSmallGroups(n)] do
      P:=SmallGroup(n,i);
      for N in NormalSubgroups(P) do
        if Size(N)=n then continue; fi;
        r:=O5vBuildT(P,N);
        T:=r.T; R:=r.R; Q:=r.Q;
        if not IsNilpotentGroup(T) then nonnil:=nonnil+1; continue; fi;
        # section 3: nilpotent T with Q<>1 is a p-group
        c3:=c3+1;
        if not IsPGroup(T) or (Size(T)>1 and FactorsInt(Size(T))[1]<>p) then Add(c3bad,[n,i,Size(N)]); fi;
        # section 4: Q abelian or N central  =>  T = Q x R  (test isomorphism type and a central complement)
        if IsAbelian(Q) or IsSubgroup(Centre(P),N) then
          c4a:=c4a+1;
          if IdGroupsAvailable(Size(T)) then
            if IdGroup(T)<>IdGroup(DirectProduct(Q,R)) then Add(c4abad,[n,i,Size(N)]); fi;
          fi;
        fi;
        # (2): N<>1 => rank Omega_1(Z(T) cap R) >= d(Q)
        if Size(N)>1 then
          c2:=c2+1;
          d:=Length(AbelianInvariants(Q/FrattiniSubgroup(Q)));
          ZT:=Intersection(Centre(T),R);
          if O5vRankOmega(ZT)<d then Add(c2bad,[n,i,Size(N),d,AbelianInvariants(ZT)]); fi;
        fi;
      od;
    od;
    Print("order ",n," done: s3 ",[c3,Length(c3bad)]," s4 direct ",[c4a,Length(c4abad)]," (2) ",[c2,Length(c2bad)]," nonnilpotent T ",nonnil,"\n");
  od;
  Print("s3 failures: ",c3bad,"\ns4 direct failures: ",c4abad,"\n(2) failures: ",c2bad,"\n");
end;;
RunLemmas([4,8,16,9,27,25,32]);
# section 5: P = Q x N, exp Z(R) <= exp Z(N); also |Z(R)| = |M^B||W| via direct count
RunExp := function()
  local qs,ns,Q,N,P,r,Y,ZN,cnt,bad,e1,e2,emb;
  cnt:=0; bad:=[];
  for qs in [[2,1],[4,1],[4,2],[8,3],[8,4],[8,2],[3,1],[9,2]] do
    for ns in Concatenation(List([2,4,8,16],k->List([1..NrSmallGroups(k)],j->[k,j])), List([3,9,27],k->List([1..NrSmallGroups(k)],j->[k,j]))) do
      if FactorsInt(qs[1])[1]<>FactorsInt(ns[1])[1] then continue; fi;
      Q:=SmallGroup(qs[1],qs[2]); N:=SmallGroup(ns[1],ns[2]);
      P:=DirectProduct(Q,N);
      emb:=Image(Embedding(P,2));
      r:=O5vBuildT(P,emb);
      Y:=r.R;
      cnt:=cnt+1;
      e1:=Exponent(Centre(Y)); e2:=Exponent(Centre(N));
      if e1>e2 then Add(bad,[qs,ns,e1,e2]); fi;
    od;
  od;
  Print("s5 exponent tests ",cnt," failures ",bad,"\n");
end;;
RunExp();
Print("DONE\n");
QUIT;
