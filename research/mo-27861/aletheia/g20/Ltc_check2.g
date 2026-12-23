Read("../screenlib.g");
ScreenSelfTest();

PredAutSize := function(exps)
  local r, logsize, j, i;
  r := Length(exps);
  logsize := Sum(exps, a -> a - 1);
  if r > 1 then
    for j in [2..r] do
      logsize := logsize + 2 * (j - 1) * exps[j];
    od;
  fi;
  return 2^logsize;
end;

BuildFA := function(P, B, inv)
  local iso, H, parts, M, labels, gens, i, f, acts, mu, Y, pc;
  iso := IsomorphismPermGroup(B);
  H := Image(iso);
  parts := List(inv, m -> Omega(Centre(P), 2, LogInt(m, 2)));
  M := DirectProduct(parts);
  labels := [];
  for i in [1..Length(parts)] do
    Append(labels, List(GeneratorsOfGroup(parts[i]), z -> [i, z]));
  od;
  gens := List(labels, p -> Image(Embedding(M, p[1]), p[2]));
  f := a -> GroupHomomorphismByImages(M, M, gens,
      List(labels, p -> Image(Embedding(M, p[1]), Image(a, p[2]))));
  acts := List(GeneratorsOfGroup(H),
      h -> f(PreImagesRepresentative(iso, h)));
  mu := GroupHomomorphismByImages(H, Group(acts),
      GeneratorsOfGroup(H), acts);
  if mu = fail then Error("bad action"); fi;
  Y := SemidirectProduct(H, mu, M);
  pc := IsomorphismPcGroup(Y);
  if pc = fail then Error("binary action produced non-pc group"); fi;
  return Image(pc);
end;

types := 0;
distinct := 0;
for n in [2,4,8,16,32,64,128,256] do
  for i in [1..NrSmallGroups(n)] do
    P := SmallGroup(n, i);
    if not IsAbelian(P) then continue; fi;
    exps := Reversed(List(AbelianInvariants(P), x -> LogInt(x, 2)));
    B := AutomorphismGroup(P);
    types := types + 1;
    if Length(Set(exps)) = Length(exps) then
      predicted := PredAutSize(exps);
      if predicted <> Size(B) then
        Error("abelian Aut formula ", IdGroup(P), exps,
              " actual=", Size(B), " predicted=", predicted);
      fi;
      distinct := distinct + 1;
      if ForAny(Factors(Size(B)), p -> p > 2) then
        Error("nonbinary Aut for distinct exponents ", IdGroup(P));
      fi;
    else
      if not ForAny(Factors(Size(B)), p -> p > 2) then
        Error("binary Aut for repeated exponents ", IdGroup(P));
      fi;
    fi;
  od;
od;

for a in [1,2,3] do
  P := CyclicGroup(IsPcGroup, 2);
  Y := BuildFA(P, AutomorphismGroup(P), [2^a]);
  if IsomorphismGroups(Y, P) = fail then
    Error("C2 not fixed for cyclic twist ", 2^a);
  fi;
od;

V := CyclicGroup(IsPcGroup, 2);
Y := BuildFA(V, AutomorphismGroup(V), [2,2]);
if IsomorphismGroups(Y, ElementaryAbelianGroup(4)) = fail then
  Error("C2 under C2 x C2 twist is not V4");
fi;
if not ForAny(Factors(Size(AutomorphismGroup(Y))), p -> p > 2) then
  Error("V4 does not leave the binary class");
fi;

for m in [2..8] do
  P := CyclicGroup(IsPcGroup, 2^m);
  Y := BuildFA(P, AutomorphismGroup(P), [2]);
  expected := Concatenation([2,2], [2^(m-2)]);
  expected := SortedList(Filtered(expected, x -> x > 1));
  if AbelianInvariants(Y) <> expected then
    Error("bad C2 cyclic successor ", m,
          " actual=", AbelianInvariants(Y), " expected=", expected);
  fi;
  if not ForAny(Factors(Size(AutomorphismGroup(Y))), p -> p > 2) then
    Error("cyclic seed did not leave binary class ", m);
  fi;
od;

Print("Ltc CHECK2 PASS abelian types=", types,
      " distinct exponent types=", distinct,
      " fixed C2 twists=3 cyclic exits=7\n");
QUIT;
