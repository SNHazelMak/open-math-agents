Stretch := function(P, k, extra)
  # P = S:<f> with f outer of order r; build S:C_{r*k}, plus C_extra direct
  local S, f, D, e1, e2, H, gens;
  S := DerivedSubgroup(P);
  f := First(GeneratorsOfGroup(P), x -> not x in S);
  D := DirectProduct(P, CyclicGroup(IsPermGroup, Order(f)*k), CyclicGroup(IsPermGroup, Maximum(extra,1)));
  e1 := Embedding(D,1); e2 := Embedding(D,2);
  gens := Concatenation(List(GeneratorsOfGroup(S), x->Image(e1,x)),
     [Image(e1,f)*MinimalGeneratingSet(Image(e2))[1]]);
  if extra > 1 then Append(gens, GeneratorsOfGroup(Image(Embedding(D,3)))); fi;
  return Group(gens);
end;
Info2 := function(name, G)
  local A, B, i, X, s;
  s := Concatenation(name, ": ");
  X := G;
  for i in [1..3] do
    if Size(X) > 400000 then break; fi;
    Append(s, Concatenation(String(Size(X)), "/Z", String(AbelianInvariants(Centre(X))), " "));
    A := AutomorphismGroup(X);
    X := Image(IsomorphismPermGroup(A));
    X := Image(SmallerDegreePermutationRepresentation(X));
  od;
  Append(s, String(Size(X)));
  Print(s, "\n");
end;
Info2("A5:C8", Stretch(SymmetricGroup(5), 4, 1));
Info2("A5:C8xC3", Stretch(SymmetricGroup(5), 4, 3));
Info2("PGL27str4", Stretch(PGL(2,7), 2, 1));
Info2("PGL27str4xC3", Stretch(PGL(2,7), 2, 3));
Info2("PGaL28:C27", Stretch(PGammaL(2,8), 9, 1));
Info2("PGaL28:C9xC4", Stretch(PGammaL(2,8), 3, 4));
Info2("GL25", GL(2,5));
Info2("GL27", GL(2,7));
Info2("SL25oC8", Image(IsomorphismPermGroup(Group(Concatenation(GeneratorsOfGroup(SL(2,41)){[1,2]}, [])))));
