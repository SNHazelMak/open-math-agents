SizeScreen([4000, 24]);;
RunShape := function(ords)
  local A, gens, n, sigimgs, sig, V, vg, t1, t2, hom, L, invs, c4inv, C4, c, t, hom4, M;
  cs := List(ords, o -> CyclicGroup(IsPcGroup, o));
  A := DirectProduct(cs);
  gens := List([1..Length(ords)], i -> Image(Embedding(A, i), GeneratorsOfGroup(cs[i])[1]));
  n := Length(gens);
  sigimgs := [gens[2], gens[3], gens[1]];
  if n > 3 then Append(sigimgs, gens{[4..n]}); fi;
  sig := GroupHomomorphismByImages(A, A, gens, sigimgs);
  Print("ords ", ords, " sigmaOk ", sig <> fail, "\n");
  if sig = fail then return; fi;
  V := ElementaryAbelianGroup(4);
  vg := MinimalGeneratingSet(V);
  invs := [];
  for t1 in Cartesian(List(ords, o -> [0, 1])) do
    for t2 in Cartesian(List(ords, o -> [0, 1])) do
      hom := GroupHomomorphismByImagesNC(A, V, gens,
               List([1..n], i -> vg[1]^t1[i] * vg[2]^t2[i]));
      if Size(Image(hom)) = 4 then
        L := Kernel(hom);
        if Image(sig, L) = L then
          nat := NaturalHomomorphismByNormalSubgroup(A, L);
          ind := GroupHomomorphismByImages(Image(nat), Image(nat),
                   List(gens, x -> Image(nat, x)),
                   List(gens, x -> Image(nat, Image(sig, x))));
          AddSet(invs, [AbelianInvariants(L), Order(ind)]);
        fi;
      fi;
    od;
  od;
  Print("  invariant V4-kernels ", invs, "\n");
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
  c4inv := [];
  for t in Cartesian(List(ords, function(o) return [0..Minimum(o-1, 3)]; end)) do
    if ForAny(t, x -> x mod 2 = 1) and ForAll([1..n], i -> Order(c^(t[i] mod 4)) = 1 or ords[i] mod Order(c^(t[i] mod 4)) = 0) then
      hom4 := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c^(x mod 4)));
      if Size(Image(hom4)) = 4 then
        M := Kernel(hom4);
        if Image(sig, M) = M then AddSet(c4inv, AbelianInvariants(M)); fi;
      fi;
    fi;
  od;
  Print("  invariant C4-kernels ", c4inv, "\n");
end;;
RunShape([4, 4, 4]);
RunShape([4, 4, 4, 2]);
RunShape([4, 4, 4, 4]);
RunShape([8, 8, 8, 2]);
RunShape([4, 4, 2, 2]);
QUIT;
