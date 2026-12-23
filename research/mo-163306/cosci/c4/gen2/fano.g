SizeScreen([4000,24]);;
# Fano bookkeeping of elementary abelian subgroups (k = 1, 2) by their image in K/D.
# (i)  M ~ N forces  sum_{0 != S <= M/D} f_k(S) = f_k(<t^2 D>)
# (ii) G_v ~ G_w forces g_k(v) = f_k(<v>) + f_k(<t^2 v>) + f_k(<t^2, v>) independent of v.
dir := Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("cosci/c4/gen2/fano.g")]}, "aletheia/");;
Read(Concatenation(dir, "r8_yes/cand_256_53064.g"));;
Fano := function(name, mk)
  local P, M, N, D, hom, Q, invs, cls, c, img, f1, f2, a, b, i, j, S, key, t, K, t2, V, lines, keyOf, res, gk, E, n1, n2;
  P := mk[1]; M := mk[2]; N := mk[3]; D := Intersection(M, N);
  hom := NaturalHomomorphismByNormalSubgroup(P, D); Q := Image(hom);
  K := ClosureGroup(M, FrattiniSubgroup(P));
  t := First(GeneratorsOfGroup(N), x -> not x in K);
  if t = fail then t := First(AsList(N), x -> not x in K); fi;
  t2 := Image(hom, t^2);
  invs := [];
  for c in ConjugacyClasses(P) do
    if Order(Representative(c)) = 2 then Append(invs, AsList(c)); fi;
  od;
  img := List(invs, x -> Image(hom, x));
  keyOf := L -> AsSortedList(Subgroup(Q, L));
  f1 := rec(); f2 := rec();

  for i in [1..Length(invs)] do
    key := String(keyOf([img[i]]));
    if IsBound(f1.(key)) then f1.(key) := f1.(key) + 1; else f1.(key) := 1; fi;
  od;
  n2 := 0;
  for i in [1..Length(invs)] do
    a := invs[i];
    for j in [i+1..Length(invs)] do
      b := invs[j];
      if a*b = b*a then
        n2 := n2 + 1;
        key := String(keyOf([img[i], img[j]]));
        if IsBound(f2.(key)) then f2.(key) := f2.(key) + 1; else f2.(key) := 1; fi;
      fi;
    od;
  od;
  # each Klein four counted 3 times (3 unordered pairs of distinct involutions)
  V := Image(hom, M);
  lines := Filtered(AsList(V), x -> x <> One(Q));
  E := function(f, L) local k; k := String(keyOf(L)); if IsBound(f.(k)) then return f.(k); else return 0; fi; end;
  Print(name, " |P|=", Size(P), " #inv=", Length(invs), " #V4=", n2/3, "\n");
  for gk in [[1, f1, 1], [2, f2, 3]] do
    Print("  k=", gk[1], " f(D)=", E(gk[2], [])/gk[3],
      " (i) lhs=", (Sum(lines, v -> E(gk[2], [v])) + E(gk[2], lines))/gk[3], " rhs f(<t2>)=", E(gk[2], [t2])/gk[3],
      " (ii) g(v)=", List(lines, v -> (E(gk[2], [v]) + E(gk[2], [t2*v]) + E(gk[2], [t2, v]))/gk[3]),
      " f(<v>)=", List(lines, v -> E(gk[2], [v])/gk[3]), " f(<t2v>)=", List(lines, v -> E(gk[2], [t2*v])/gk[3]),
      " f(<t2,v>)=", List(lines, v -> E(gk[2], [t2, v])/gk[3]), " f(V)=", E(gk[2], lines)/gk[3], " f(K/D)=", E(gk[2], Concatenation(lines, [t2]))/gk[3], "\n");
  od;
end;;
Fano("cand_256_53064", Marking8());
Read(Concatenation(dir, "r8_yes/cand_128_1621.g"));;
Fano("cand_128_1621", Marking8());
QUIT;
