# r10_no/modules.g : module-level screen for Y = N/N' at |P| = 4096.
# Data: Y abelian of order 64, Zd = D/F of index 4 with Y/Zd cyclic (= N/D ~ C4),
# V = <sx,sy> ~ C2^2 of automorphisms acting trivially on Y/Zd, faithful on Y/2Y.
# Necessary: the three coinvariant groups Y/(s-1)Y are isomorphic
# (G_v^ab = Y_s x C2 when g_v is an exterior involution), equal ranks of s-1 on Y/2Y,
# combined image of dimension >= 2 (Theorem 2), S = sum (s-1)Eg != 0 (Lemma 3).
SizeScreen([4000,24]);
start := Runtime();
Coinv := function(Y, s)
  local imgs;
  imgs := List(GeneratorsOfGroup(Y), y -> y^-1 * Image(s, y));
  return AbelianInvariants(Y / NormalClosure(Y, Subgroup(Y, imgs)));
end;
RankMod2 := function(Y, s, sub)
  # dim of image of (s-1) on sub mod 2Y, as subgroup of Y/PhiY(Y)
  local Ph, imgs;
  Ph := FrattiniSubgroup(Y);
  imgs := List(GeneratorsOfGroup(sub), y -> y^-1 * Image(s, y));
  return LogInt(Size(ClosureGroup(Ph, imgs)) / Size(Ph), 2);
end;
results := [];
for inv in [[4,2,2,2,2],[4,4,2,2],[8,2,2,2]] do
  Y := AbelianGroup(IsPcGroup, inv);
  A := AutomorphismGroup(Y);
  nice := NiceMonomorphism(A);
  AP := NiceObject(A);
  # index-4 subgroups with cyclic quotient, up to Aut
  subs := Filtered(NormalSubgroups(Y), Zd -> Index(Y, Zd) = 4 and IsCyclic(Y / Zd));
  orbreps := [];
  for Zd in subs do
    if ForAll(orbreps, r -> RepresentativeAction(A, r, Zd, function(U, a) return Image(a, U); end) = fail) then
      Add(orbreps, Zd);
    fi;
  od;
  Print("Y=", inv, " |Aut|=", Size(A), " Zd-orbits=", Length(orbreps), "\n");
  for Zd in orbreps do
    # automorphisms stabilising Zd and trivial on Y/Zd
    nat := NaturalHomomorphismByNormalSubgroup(Y, Zd);
    y0 := First(Elements(Y), y -> Order(Image(nat, y)) = 4);
    S0 := Stabilizer(AP, Zd, function(U, p) return Image(PreImagesRepresentative(nice, p), U); end);
    S0 := SubgroupProperty(S0, p -> Image(nat, Image(PreImagesRepresentative(nice, p), y0)) = Image(nat, y0));
    cls := Filtered(ConjugacyClassesSubgroups(S0), c -> Size(Representative(c)) = 4 and
                    IsElementaryAbelian(Representative(c)));
    PhiY := FrattiniSubgroup(Y);
    Eg := ClosureGroup(PhiY, Zd);
    cnt := [0, 0, 0, 0];
    for c in cls do
      Vp := Representative(c);
      invs := List(Filtered(Elements(Vp), p -> p <> One(Vp)), p -> PreImagesRepresentative(nice, p));
      cnt[1] := cnt[1] + 1;
      ranks := List(invs, s -> RankMod2(Y, s, Y));
      if 0 in ranks then continue; fi;          # faithful on Y/2Y
      cnt[2] := cnt[2] + 1;
      if Length(Set(ranks)) > 1 then continue; fi;
      L := ClosureGroup(PhiY, Concatenation(List(invs, s -> List(GeneratorsOfGroup(Y), y -> y^-1*Image(s,y)))));
      Sg := ClosureGroup(PhiY, Concatenation(List(invs, s -> List(GeneratorsOfGroup(Eg), y -> y^-1*Image(s,y)))));
      if Size(L)/Size(PhiY) < 4 or Size(Sg) = Size(PhiY) then continue; fi;
      cnt[3] := cnt[3] + 1;
      co := List(invs, s -> Coinv(Y, s));
      if Length(Set(co)) = 1 then
        cnt[4] := cnt[4] + 1;
        Add(results, rec(inv := inv, Zinv := AbelianInvariants(Zd), ranks := ranks, coinv := co[1],
                         dimL := LogInt(Size(L)/Size(PhiY), 2), dimS := LogInt(Size(Sg)/Size(PhiY), 2)));
      fi;
    od;
    Print("  Zd=", AbelianInvariants(Zd), " |S0|=", Size(S0), " V-classes, faithful, rank/L/S guards, coinv-equal: ", cnt, "\n");
  od;
od;
Print("survivors:\n");
for r in results do Print(r, "\n"); od;
Print("CPU ms ", Runtime() - start, "\nDONE modules.g\n");
QUIT;
