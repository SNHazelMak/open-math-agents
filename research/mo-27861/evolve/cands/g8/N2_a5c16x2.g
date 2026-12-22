N2_str := function(P, r, m, extra)
  # S = P', f outer of order r; returns (S : C_m) x C_extra, C_m acting through <f>
  local S, f, D, e1, e2, gens;
  S := DerivedSubgroup(P);
  f := First(AsList(P), x -> not x in S and Order(x) = r);
  D := DirectProduct(ClosureGroup(S, f), CyclicGroup(IsPermGroup, m), CyclicGroup(IsPermGroup, Maximum(extra,1)));
  e1 := Embedding(D,1); e2 := Embedding(D,2);
  gens := Concatenation(List(GeneratorsOfGroup(S), x->Image(e1,x)),
     [Image(e1,f)*MinimalGeneratingSet(Image(e2))[1]]);
  if extra > 1 then Append(gens, GeneratorsOfGroup(Image(Embedding(D,3)))); fi;
  return Group(gens);
end;
CAND := N2_str(SymmetricGroup(5), 2, 16, 2);

