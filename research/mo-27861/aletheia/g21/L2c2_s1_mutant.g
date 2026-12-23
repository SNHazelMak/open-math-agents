Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

Need := function(ok, reason)
  if ok <> true then ScreenFail(reason); fi;
end;

BuildH := function(d, k)
  local f, names, a, xs, rels, i, j, F, iso, H;
  names := Concatenation(["a"], List([1..k], i -> Concatenation("x", String(i))));
  f := FreeGroup(names);
  a := f.1;
  xs := List([1..k], i -> f.(i + 1));
  rels := [a^(2^d)];
  Append(rels, List(xs, x -> x^2));
  for i in [1..k] do
    for j in [i + 1..k] do Add(rels, Comm(xs[i], xs[j])); od;
  od;
  for i in [1..k] do
    if i < k then
      Add(rels, a^-1 * xs[i] * a * (xs[i] * xs[i+1])^-1);
    else
      Add(rels, a^-1 * xs[i] * a * xs[i]^-1);
    fi;
  od;
  F := f/rels;
  iso := IsomorphismPcGroup(F);
  H := Image(iso);
  return [H, List([1..k], i -> Image(iso, F.(i + 1)))];
end;

LamAt := function(P, n)
  local L, i;
  Need(IsInt(n) and n >= 1, "bad lambda index");
  L := P;
  for i in [1..n-1] do
    L := ClosureGroup(Agemo(L, 2), CommutatorSubgroup(L, P));
  od;
  return L;
end;

PowerOfTwoLog := function(q, reason)
  local e;
  Need(q >= 1 and IsInt(q), Concatenation(reason, " nonintegral"));
  e := LogInt(q, 2);
  Need(2^e = q, Concatenation(reason, " not power of two"));
  return e;
end;

CheckAutConclusion := function(P, A, mutant)
  local preserve, lose;
  Need(IsPGroup(A) and PrimePGroup(A) = 2, "automorphism group is not a 2-group");
  Need(Size(A) >= Size(P), "automorphism order is too small");
  preserve := Exponent(Center(P)) = Exponent(Center(A));
  lose := not preserve;
  if not mutant and preserve then
    Need(Size(A) > Size(P), "preserved centre exponent did not give strict growth");
  elif mutant and lose then
    Need(Size(A) > Size(P), "changed centre exponent did not give strict growth");
  fi;
end;

CheckHMember := function(d, k, order, number, mutant)
  local info, H, Elem, P, L, Q, iso, A;
  info := BuildH(d, k);
  H := info[1];
  Elem := Subgroup(H, info[2]);
  Need(Size(H) = 2^(d+k), "wrong H order");
  Need(Size(Elem) = 2^k and IsElementaryAbelian(Elem), "H normal factor is wrong");
  P := SmallGroup(order, number);
  L := LamAt(P, d+1);
  Need(Size(L) = 1, "base H lambda is not trivial");
  Q := P/L;
  iso := IsomorphismGroups(Q, H);
  Need(iso <> fail, "base group quotient is not H");
  A := AutSucc(P);
  CheckAutConclusion(P, A, mutant);
end;

CommutatorFormRank := function(P, kernel, xH, nat, iso)
  local lifts, z, rows, i, j, row;
  lifts := List(xH, h -> PreImagesRepresentative(nat,
                         PreImagesRepresentative(iso, h)));
  z := One(P);
  if GeneratorsOfGroup(kernel) <> [] then z := GeneratorsOfGroup(kernel)[1]; fi;
  Need(Size(kernel) = 2 and Order(z) = 2, "noncyclic extension kernel");
  rows := [];
  for i in [1..Length(lifts)] do
    row := [];
    for j in [1..Length(lifts)] do
      if Comm(lifts[i], lifts[j]) = One(P) then Add(row, 0);
      else
        Need(Comm(lifts[i], lifts[j]) = z, "commutator escaped the kernel");
        Add(row, 1);
      fi;
    od;
    Add(rows, row);
  od;
  return RankMat(Matrix(GF(2), List(rows, r -> List(r, v -> v * One(GF(2))))));
end;

CheckChild := function(d, k, order, number, expectedTie, mutant)
  local info, H, Elem, P, L, nat, Q, iso, N, rank, m, predicted, A, actual, B, g2;
  Need(d > k and k >= 2, "invalid child parameters");
  info := BuildH(d, k);
  H := info[1];
  Elem := Subgroup(H, info[2]);
  P := SmallGroup(order, number);
  L := LamAt(P, d+1);
  Need(Size(L) = 2 and IsCyclic(L), "child kernel is not C2");
  nat := NaturalHomomorphismByNormalSubgroup(P, L);
  Q := Image(nat);
  iso := IsomorphismGroups(Q, H);
  Need(iso <> fail, "child quotient is not H");
  N := PreImage(nat, PreImage(iso, Elem));
  Need(Size(N) = 2^(k+1), "lifted elementary normal subgroup has wrong order");
  Need(Size(N/L) = 2^k, "lift does not lie over H's elementary factor");
  rank := CommutatorFormRank(P, L, info[2], nat, iso);
  Need(rank mod 2 = 0, "commutator form has odd rank");
  m := rank/2;
  predicted := k-1-Maximum(0, m-2);
  if 2*m = k then predicted := predicted-1; fi;
  A := AutSucc(P);
  CheckAutConclusion(P, A, mutant);
  actual := PowerOfTwoLog(Size(A)/Size(P), "first automorphism gain");
  Need(actual = predicted, "gain formula disagrees with direct automorphism order");
  Need((actual = 0) = expectedTie, "tie classification disagrees");
  if actual = 0 then
    Need(Exponent(Center(A)) < Exponent(Center(P)), "tie did not lose centre exponent");
    B := AutSucc(A);
    Need(IsPGroup(B) and PrimePGroup(B) = 2, "tie successor is not a 2-group");
    g2 := PowerOfTwoLog(Size(B)/Size(A), "second automorphism gain");
    Need(g2 = 6, "tie's next gain is not six");
    Need(g2 > actual, "consecutive non-increasing automorphism edges");
  fi;
end;

mutant := true;

CheckHMember(3, 2, 32, 5, mutant);
CheckHMember(4, 2, 64, 29, mutant);
CheckHMember(4, 3, 128, 46, mutant);

CheckChild(3, 2, 64, 29, false, mutant);
CheckChild(3, 2, 64, 30, false, mutant);
CheckChild(3, 2, 64, 31, true, mutant);
CheckChild(4, 2, 128, 131, false, mutant);
CheckChild(4, 2, 128, 132, false, mutant);
CheckChild(4, 2, 128, 133, true, mutant);
CheckChild(5, 2, 256, 500, false, mutant);
CheckChild(5, 2, 256, 501, false, mutant);
CheckChild(5, 2, 256, 502, true, mutant);
CheckChild(4, 3, 256, 322, false, mutant);
CheckChild(4, 3, 256, 323, false, mutant);
CheckChild(4, 3, 256, 324, false, mutant);
CheckChild(4, 3, 256, 325, false, mutant);

ScreenFail("mutant unexpectedly survived");


