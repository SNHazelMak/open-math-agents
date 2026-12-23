SizeScreen([4000, 24]);;
# Does any good V4-kernel in a matching abelianization admit an order-3 auto cycling its three overgroups?
C4 := CyclicGroup(IsPcGroup, 4);;
c := MinimalGeneratingSet(C4)[1];;
Check := function(sh)
  local A, gens, ords, t, hom, L, Aut, a, quot, lines, imgs, ok, ngood;
  A := AbelianGroup(sh);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  ngood := 0;
  for t in Cartesian(List(ords, o -> [0, 1])) do
    # functionals to (Z/2)^2 are harder; enumerate index-4 subgroups via pairs of maximals
  od;
  # all subgroups of index 4 with quotient C2^2, up to the automorphism group, test order-3 stabilizer
  Aut := AutomorphismGroup(A);
  Print(sh, " |Aut| ", Size(Aut), "\n");
  # build V4-kernels as kernels of surjections to C2^2
  V := ElementaryAbelianGroup(4);
  vg := MinimalGeneratingSet(V);
  seen := [];
  for t1 in Cartesian(List(ords, o -> [0, 1])) do
    for t2 in Cartesian(List(ords, o -> [0, 1])) do
      hom := GroupHomomorphismByImagesNC(A, V, gens,
               List([1..Length(gens)], i -> vg[1]^t1[i] * vg[2]^t2[i]));
      if Size(Image(hom)) = 4 then
        L := Kernel(hom);
        if not ForAny(seen, s -> ForAny(Aut, a -> Image(a, L) = s)) then
          Add(seen, L);
          # order-3 elements of stabilizer that act nontrivially on A/L
          ok := false;
          for a in Aut do
            if Order(a) = 3 and Image(a, L) = L then
              # induced action on A/L
              if not IsOne(GroupHomomorphismByImages(A/L, A/L,
                   GeneratorsOfGroup(A/L),
                   List(GeneratorsOfGroup(A/L), x -> Image(NaturalHomomorphismByNormalSubgroup(A, L),
                        Image(a, PreImagesRepresentative(NaturalHomomorphismByNormalSubgroup(A, L), x)))))) then
                ok := true;
                break;
              fi;
            fi;
          od;
          if ok then ngood := ngood + 1; Print("  good orbit rep ab ", AbelianInvariants(L), "\n"); fi;
        fi;
      fi;
    od;
  od;
  Print("  cycled-good ", ngood, " orbit reps checked ", Length(seen), "\n");
end;;
Check([4, 4, 2, 2]);
Check([4, 4, 4, 2]);
QUIT;
