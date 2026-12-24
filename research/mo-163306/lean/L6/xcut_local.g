SizeScreen([4000,24]);
codim := function(G, n)
  local gens, M;
  gens := GeneratorsOfGroup(G);
  if Length(gens)=0 then return 0; fi;
  M := Concatenation(List(gens, g -> TransposedMat(g - IdentityMat(n, GF(2)))));
  # fixed space of column action: kernel of stacked (g-1); codim = rank
  return RankMat(TransposedMat(Concatenation(List(gens, g-> g - IdentityMat(n,GF(2))))));
end;
cdim := function(G, n)
  local gens;
  gens := GeneratorsOfGroup(G);
  if Length(gens)=0 then return 0; fi;
  return RankMat(Concatenation(List(gens, g -> TransposedMat(g - IdentityMat(n, GF(2))))));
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
found := rec();
for n in [4..7] do
  U := Group(List([1..n-1], i -> IdentityMat(n,GF(2)) + MutableCopyMat(List([1..n], r -> List([1..n], c -> 0*Z(2))))));
  gl := GL(n,2); P := SylowSubgroup(gl,2);
  for k in [2,3] do
    for t in [1..4000] do
      gens := List([1..k], i -> PseudoRandom(P));
      Q := Group(gens);
      if Size(Q) in [4,8,16] then
        id := IdGroup(Q);
        key := Concatenation(String(id),"_n",String(n));
        if not IsBound(found.(key)) and ok(Q,n) then
          found.(key) := gens;
          Print("FOUND Q=",id," exp=",Exponent(Q)," n=",n,"\n");
        fi;
      fi;
    od;
  od;
od;
Print("done\n");
QUIT;
