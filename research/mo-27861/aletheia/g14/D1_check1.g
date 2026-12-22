# D1_check1.g -- verify D1(a): Aut(K x N) = K x F_A(N), A = K^ab, for complete K, nilpotent N,
# where F_A(N) = Hom(A, Z(N)) x| Aut(N) (postcomposition), and the centre formula
# Z(F_A(N)) = M^B x W_m (M = Hom(A,Z N), B = Aut N, W_m = {b in Z(B) : b fixes Z(N)[m]}, m = exp A).
SizeScreen([200,40]);;
# Hom(A, Z) for A = (+) C_{n_j}  is  (+) Z[n_j]; B acts diagonally by restriction.
FA := function(N, inv)
  local Z, Bfull, iso, Bp, parts, D, emb, gens, mkaut, auts, hom, Y, j, g;
  Z := Centre(N);
  Bfull := AutomorphismGroup(N);
  iso := IsomorphismPermGroup(Bfull); Bp := Image(iso);
  parts := List(inv, n -> Subgroup(Z, Filtered(AsList(Z), z -> IsOne(z^n))));
  if Size(Bp) = 1 then Bp := Group(()); fi;
  if ForAll(parts, P -> Size(P) = 1) then return [Bp, rec(M := 1, B := Bp)]; fi;
  parts := Filtered(parts, P -> Size(P) > 1);
  D := DirectProduct(parts);
  gens := []; 
  for j in [1..Length(parts)] do
    for g in GeneratorsOfGroup(parts[j]) do Add(gens, [j, g]); od;
  od;
  mkaut := function(a)
    return GroupHomomorphismByImages(D, D,
      List(gens, x -> Image(Embedding(D, x[1]), x[2])),
      List(gens, x -> Image(Embedding(D, x[1]), Image(a, x[2]))));
  end;
  auts := List(GeneratorsOfGroup(Bp), b -> mkaut(PreImagesRepresentative(iso, b)));
  if Length(auts) = 0 then return [D, rec()]; fi;
  hom := GroupHomomorphismByImages(Bp, Group(auts), GeneratorsOfGroup(Bp), auts);
  Y := SemidirectProduct(Bp, hom, D);
  return [Y, rec(M := D, B := Bp, parts := parts, iso := iso, Z := Z)];
end;;
SameGroup := function(G, H)
  if Size(G) <> Size(H) then return false; fi;
  if Size(G) <= 2000 and not Size(G) in [512, 1024, 1536] then
    return IdGroup(G) = IdGroup(H);
  fi;
  return IsomorphismGroups(G, H) <> fail;
end;;
Hol := q -> Image(IsomorphismPermGroup(Group(List(GeneratorsOfGroup(
          Group(PermList(Concatenation([2..q],[1])),
                PermList(List([0..q-1], x -> (x*PrimitiveRootMod(q)) mod q + 1)))), x -> x))));;
Ks := [ ["S3", SymmetricGroup(3)], ["S4", SymmetricGroup(4)], ["F20", Hol(5)],
        ["F42", Hol(7)], ["S3xS4", DirectProduct(SymmetricGroup(3), SymmetricGroup(4))] ];;
Ns := [ ["C2", CyclicGroup(IsPermGroup,2)], ["C4", CyclicGroup(IsPermGroup,4)],
        ["C2^2", SmallGroup(4,2)], ["D8", SmallGroup(8,3)], ["Q8", SmallGroup(8,4)],
        ["C2xC4", SmallGroup(8,2)], ["C3", SmallGroup(3,1)], ["C6", SmallGroup(6,2)],
        ["C4xC4", SmallGroup(16,2)], ["C2xD8", SmallGroup(16,11)], ["C12", SmallGroup(12,2)] ];;
ok := true;; ntests := 0;;
for k in Ks do
  K := k[2];
  if Size(Centre(K)) <> 1 or Size(AutomorphismGroup(K)) <> Size(K) then Print("K not complete ", k[1], "\n"); ok := false; fi;
  inv := AbelianInvariants(K);
  for nn in Ns do
    N := nn[2];
    lhsSize := Size(K) * Size(N);
    F := FA(N, inv)[1];
    rhs := DirectProduct(K, F);
    if Size(rhs) > 3000 then continue; fi;
    G := DirectProduct(K, N);
    AG := Image(IsomorphismPermGroup(AutomorphismGroup(G)));
    res := SameGroup(AG, rhs);
    ntests := ntests + 1;
    Print(k[1], " x ", nn[1], "  A=", inv, "  |Aut|=", Size(AG), "  |K x F_A(N)|=", Size(rhs), "  iso=", res, "\n");
    if not res then ok := false; fi;
  od;
od;
Print("formula tests ", ntests, " all ok: ", ok, "\n");
# centre formula on F_A(N) for several A and 2-groups N of order <= 16
ok2 := true;; nc := 0;;
for inv in [[2], [4], [2,4], [2,2], [8]] do
  m := Lcm(inv);
  for n in [4, 8, 16] do
    for i in [1..NrSmallGroups(n)] do
      N := SmallGroup(n, i);
      r := FA(N, inv);
      if not IsBound(r[2].parts) then continue; fi;
      Y := r[1]; R := r[2];
      Zm := Filtered(AsList(R.Z), z -> IsOne(z^m));
      Wm := Filtered(AsList(Centre(R.B)), b -> ForAll(Zm, z -> Image(PreImagesRepresentative(R.iso, b), z) = z));
      MB := Filtered(AsList(R.M), u -> ForAll(GeneratorsOfGroup(R.B), b ->
              Image(Embedding(Y,2), u)^Image(Embedding(Y,1), b) = Image(Embedding(Y,2), u)));
      nc := nc + 1;
      if Size(Centre(Y)) <> Length(MB) * Length(Wm) or
         Exponent(Centre(Y)) <> Maximum(Concatenation(List(MB, Order), List(Wm, Order))) then
        ok2 := false; Print("centre formula FAIL ", [inv, n, i], "\n");
      fi;
    od;
  od;
od;
Print("centre formula tests ", nc, " all ok: ", ok2, "\n");
if ok and ok2 then Print("CHECK1 PASS\n"); else Print("CHECK1 FAIL\n"); fi;
QUIT;
