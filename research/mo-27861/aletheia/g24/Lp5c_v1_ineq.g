Read("Lp5c_v1_lib.g");;
# Counter-check of (1) and (3) on all small nonabelian p-groups with S=Omega1(Z) <= Phi
# and a_p(Aut P) <= a_p(P) (p-rank of the full automorphism group via a Sylow subgroup).
for n in [8,16,32,64,27,81,243,625] do
  p:=SmallestRootInt(n); neq:=0; nviol:=0;
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    if not IsAbelian(P) then
      F:=FrattiniSubgroup(P); S:=Omega(Centre(P),p,1);
      if IsSubgroup(F,S) then
        a:=VRank(P);
        A:=AutomorphismGroup(P);
        Syl:=Image(IsomorphismPcGroup(SylowSubgroup(Image(IsomorphismPermGroup(A)),p)));
        aA:=VRank(Syl);
        if aA<a then Print("DROP ",[n,i],"\n"); fi;
        if aA<=a then
          neq:=neq+1;
          d:=RankPGroup(P); r:=LogInt(Size(S),p);
          e:=r-LogInt(Size(Intersection(S,DerivedSubgroup(P))),p);
          Print("EQ ",[n,i]," a=",a," d=",d," r=",r," e=",e," class=",NilpotencyClassOfGroup(P)," pAut=",IsPGroup(A),"\n");
          if a<p^(d-1)-p+1 or LogInt(n,p)<d+p^(d-1)-p then nviol:=nviol+1; Print("VIOLATION (1) ",[n,i],"\n"); fi;
          if e>0 and LogInt(n,p)<d+e*(1+(d-1)*p^d) then nviol:=nviol+1; Print("VIOLATION (3) ",[n,i],"\n"); fi;
          if a<d*r then Print("VIOLATION a>=dr ",[n,i],"\n"); fi;
        fi;
      fi;
    fi;
  od;
  Print("INEQ ",n," equality cases=",neq," violations=",nviol,"\n");
od;
Print("DONE\n");
