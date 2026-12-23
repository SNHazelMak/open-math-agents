Read("../screenlib.g");
ScreenSelfTest();

Is2Power := n -> n > 1 and Set(Factors(n)) = [2] or n = 1;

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
  if mu = fail then Error("bad postcomposition action ", inv); fi;
  Y := SemidirectProduct(H, mu, M);
  pc := IsomorphismPcGroup(Y);
  if pc = fail then Error("non-2-group successor ", inv); fi;
  return Image(pc);
end;

HomSize := function(inv, Z)
  return Product(inv, m -> Size(Omega(Z, 2, LogInt(m, 2))));
end;

Twists := [[2], [4], [2,2], [8]];
checked := 0;
nonincrease := 0;
bad := [];

for n in [2,4,8,16,32,64,128,256] do
  for P in List([1..NrSmallGroups(n)], i -> SmallGroup(n, i)) do
    if not IsAbelian(P) then continue; fi;
    B := AutomorphismGroup(P);
    for inv in Twists do
      fsize := HomSize(inv, Centre(P)) * Size(B);
      if not Is2Power(Size(B)) then continue; fi;
      checked := checked + 1;
      if fsize <= n then
        nonincrease := nonincrease + 1;
        Print("NONINCREASING ", IdGroup(P), " A=", inv,
              " Z=", AbelianInvariants(P), " Aut=", Size(B),
              " Hom=", HomSize(inv, Centre(P)), " F=", fsize, "\n");
        if not IsCyclic(P) then
          Add(bad, [IdGroup(P), inv, "noncyclic nonincreasing"]);
        fi;
        Y := BuildFA(P, B, inv);
        if IsCyclic(P) then
          if inv = [2] then
            if n = 2 then
              if IsomorphismGroups(Y, P) = fail then
                Add(bad, [IdGroup(P), inv, "not fixed"]);
              fi;
            elif not ForAny(Factors(Size(AutomorphismGroup(Y))), p -> p > 2) then
              Add(bad, [IdGroup(P), inv, "successor Aut stayed binary"]);
            fi;
          elif inv in [[4], [8]] and n = 2 then
            if IsomorphismGroups(Y, P) = fail then
              Add(bad, [IdGroup(P), inv, "not fixed"]);
            fi;
          elif fsize < n or fsize > n then
            Add(bad, [IdGroup(P), inv, "unexpected cyclic order"]);
          fi;
        fi;
      fi;
    od;
  od;
od;

if bad <> [] then Error("Ltc abelian check failure ", bad); fi;
Print("Ltc CHECK1 PASS checked=", checked,
      " nonincreasing=", nonincrease, "\n");
QUIT;
