iso := function(G)  # isoclinic partner via G XX C4
  local z, H, C, D, e1, e2, c, N, nat, gens, t;
  z := First(GeneratorsOfGroup(Centre(G)), XX->Order(XX)=2);
  if z = fail then z := First(Elements(Centre(G)), XX->Order(XX)=2); fi;
  H := DerivedSubgroup(G);
  if Index(G,H) <> 2 then H := First(MaximalNormalSubgroups(G), M->Index(G,M)=2); fi;
  C := CyclicGroup(IsPermGroup, 4); c := C.1;
  D := DirectProduct(G, C); e1 := Embedding(D,1); e2 := Embedding(D,2);
  N := Subgroup(D, [Image(e1,z)*Image(e2,c^2)]);
  nat := NaturalHomomorphismByNormalSubgroup(D, N);
  t := First(GeneratorsOfGroup(G), XX -> not XX in H);
  gens := List(GeneratorsOfGroup(H), h -> Image(nat, Image(e1,h)));
  Add(gens, Image(nat, Image(e1,t)*Image(e2,c)));
  return Group(gens);
end;
cov := function(XX) local e, G; e := EpimorphismSchurCover(XX); G := Image(IsomorphismPermGroup(Source(e))); return Image(SmallerDegreePermutationRepresentation(G)); end;
CAND := iso(cov(PGL(2,9)));

