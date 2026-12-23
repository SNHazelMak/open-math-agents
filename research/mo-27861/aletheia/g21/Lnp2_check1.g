Read("../screenlib.g");;
ScreenSelfTest();
SizeScreen([180,100]);;

# Smaller raw census: a kernel counts once, independently of relabelling.
LnpScan:=function(p,k,lo,hi)
  local n,counts,i,P,H,K,D,c,j;
  n:=p^k;
  counts:=List([3,4],j->[0,0,0,0]);
  for i in [lo..Minimum(hi,NrSmallGroups(n))] do
    P:=SmallGroup(n,i);
    D:=DerivedSubgroup(P);
    if Size(D)=1 then continue; fi;
    H:=CommutatorSubgroup(P,D);
    for K in NormalSubgroups(P) do
      if not Index(P,K) in [p^3,p^4] or IsSubgroup(K,D) then continue; fi;
      j:=LogInt(Index(P,K),p)-2; c:=counts[j];
      if IsSubgroup(K,H) then
        c[1]:=c[1]+1;
        if Size(K)>1 and not IsSubgroup(Centre(P),K) then
          c[2]:=c[2]+1;
        fi;
      else
        c[3]:=c[3]+1;
        if Size(K)>=p^9 then c[4]:=c[4]+1; fi;
      fi;
    od;
  od;
  Print("FINAL ",[p,k,lo,Minimum(hi,NrSmallGroups(n))]," ",counts,"\n");
  if ForAny(counts,v->v[4]<>0) then Error("uncovered class-three input"); fi;
end;;
Print("[class two, of these noncentral kernel, class three, class three passing N3]\n");
for LnpK in [3..7] do LnpScan(2,LnpK,1,infinity); od;
for LnpK in [3..6] do LnpScan(3,LnpK,1,infinity); od;
Print("Lnp2 CHECK1 PASS\n");
QUIT_GAP(0);
