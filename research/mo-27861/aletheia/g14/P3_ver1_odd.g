# Verifier: odd-prime (b,1) fact of §3, exhaustively, and a Ban-Zhang-Yu spot check at 5^6.
SizeScreen([200,100]);;
Fact:=function(p,kmax)
  local k,i,P,D,F,G3,U,y,x,c,yy,kk,a,Z,ok,b,cnt,aa,gens;
  cnt:=[0,0,0];
  for k in [3..kmax] do
    for i in [1..NrSmallGroups(p^k)] do
      P:=SmallGroup(p^k,i);
      if IsAbelian(P) or RankPGroup(P)<>2 then continue; fi;
      U:=Reversed(SortedList(AbelianInvariants(P)));
      if U[2]<>p then continue; fi;
      cnt[1]:=cnt[1]+1;
      b:=LogInt(U[1],p);
      D:=DerivedSubgroup(P); F:=FrattiniSubgroup(P);
      G3:=LowerCentralSeries(P)[3];
      Z:=Centre(P);
      x:=First(AsList(P),g->Order(Image(NaturalHomomorphismByNormalSubgroup(P,D),g))=U[1]);   # long generator
      for y in AsList(P) do
        if y in F or not y^p in D then continue; fi;
        if Size(ClosureGroup(Group(x),y))<>Size(P) then continue; fi;
        if y^p in G3 then continue; fi;
        cnt[2]:=cnt[2]+1;
        if Group(y^p)<>D then Print("FACT FAIL ",[p^k,i],"\n"); continue; fi;
        kk:=LogInt(Order(y),p);
        if b<kk-1 then Print("b>=k-1 FAIL ",[p^k,i],"\n"); fi;
        if Group(x^(p^(kk-1)),y^(p^(kk-1)))<>Z then Print("Z FAIL ",[p^k,i],"\n"); fi;
        if Size(Z)>p then
          cnt[3]:=cnt[3]+1;
          if b<kk then Print("b>=k FAIL ",[p^k,i],"\n"); fi;
          aa:=GroupHomomorphismByImages(P,P,[x,y],[x*y,y]);
          if aa=fail or not IsBijective(aa) then Print("SHIFT FAIL ",[p^k,i],"\n"); fi;
        fi;
      od;
    od;
  od;
  Print("p=",p," groups ",cnt[1]," (x,y) pairs with y^p notin gamma3 ",cnt[2]," with |Z|>p ",cnt[3],"\n");
end;;
Fact(3,6);
Fact(5,5);
Fact(7,4);
BZY:=function(p)
  local i,P,Z,A,s,c,n;
  n:=p^6; c:=[0,0];
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    Z:=Centre(P);
    if Size(Z)<>p then continue; fi;
    c[1]:=c[1]+1;
    s:=Size(AutomorphismGroup(P));
    if s mod n<>0 then Print("BZY divisibility FAIL ",[n,i],"\n"); fi;
    if s=p^LogInt(s,p) and s<=n then Print("BZY needed-form FAIL ",[n,i],"\n"); fi;
    if s mod (p*n)<>0 and s mod (2*n)<>0 then c[2]:=c[2]+1; Print("note: neither p|G| nor 2|G| divides |Aut| ",[n,i,s],"\n"); fi;
  od;
  Print("BZY p=",p," inputs ",c[1]," exceptions to p|G| or 2|G| ",c[2],"\n");
end;;
BZY(5);
Print("DONE\n");
QUIT;
