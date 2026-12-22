CAND := CallFuncList(function()
  local P, S, f, T, M, t, D, e, d;
  P := PGammaL(2,8);
  S := DerivedSubgroup(P);
  f := First(AsList(P),g -> not g in S and Order(g) = 3);
  T := Image(IsomorphismPermGroup(SmallGroup(27,4)));
  M := First(MaximalSubgroups(T),IsCyclic);
  t := First(AsList(T),g -> not g in M);
  D := DirectProduct(P,T);
  e := Embedding(D,1);
  d := Embedding(D,2);
  return Group(Concatenation(GeneratorsOfGroup(Image(e,S)),
    GeneratorsOfGroup(Image(d,M)),[Image(e,f)*Image(d,t)]));
end, []);
