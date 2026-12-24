SizeScreen([4000,24]);
cdim := function(G, n)
  return RankMat(Concatenation(List(GeneratorsOfGroup(G), g -> TransposedMat(g - IdentityMat(n, GF(2))))));
end;
ok := function(Q, n)
  local S, lg;
  lg := Log(Size(Q),2);
  if cdim(Q,n) <> lg+1 then return false; fi;
  for S in List(ConjugacyClassesSubgroups(Q), Representative) do
    if Size(S) > 1 and cdim(S,n) < Log(Size(S),2)+1 then return false; fi;
  od;
  return true;
end;
rinv := function(G) local x, o; repeat x := PseudoRandom(G); o := Order(x); until o > 1; return x^(o/2); end;
for n in [5,6,7] do
  P := SylowSubgroup(GL(n,2),2); hits := 0; tried := 0;
  for t in [1..3000] do
    a := rinv(P); Ca := Centralizer(P,a); b := rinv(Ca);
    Cab := Centralizer(Ca,b); c := rinv(Cab);
    Q := Group(a,b,c);
    if Size(Q)=8 and IsElementaryAbelian(Q) then tried := tried+1;
      if ok(Q,n) then hits := hits+1; if hits=1 then Print("hit n=",n," ",a," ",b," ",c,"\n"); fi; fi; fi;
  od;
  Print("n=",n," elementary rank3 tried=",tried," hits=",hits,"\n");
od;
QUIT;
