# r10_no/modules3.g : refined module screen. Adds the coupled filters of draft_2 Lemma 7:
#  Q := HF/F satisfies  Sum_v (s_v-1)Z <= Q <= Z,  Q*Phi(Y) = S*Phi(Y),  |Q| = |H/J| = |(tau-1)(D/H)|;
#  Xb := X/F satisfies  Q + Sum_v (s_v-1)Y <= Xb <= Z,  Xb*Phi(Y) = L*Phi(Y),  |Xb| = |X/H| = |(tau-1)(M/H)|.
SizeScreen([4000,24]);
start := Runtime();
Coinv := function(Y, s)
  local imgs;
  imgs := List(GeneratorsOfGroup(Y), y -> y^-1 * Image(s, y));
  return AbelianInvariants(Y / NormalClosure(Y, Subgroup(Y, imgs)));
end;
RankMod2 := function(Y, s, sub)
  local Ph, imgs;
  Ph := FrattiniSubgroup(Y);
  imgs := List(GeneratorsOfGroup(sub), y -> y^-1 * Image(s, y));
  return LogInt(Size(ClosureGroup(Ph, imgs)) / Size(Ph), 2);
end;
Img := function(Y, s, sub) return Subgroup(Y, List(GeneratorsOfGroup(sub), y -> y^-1*Image(s,y))); end;
rows := [];
for inv in [[4,2,2,2,2],[4,4,2,2],[8,2,2,2]] do
  Y := AbelianGroup(IsPcGroup, inv);
  A := AutomorphismGroup(Y); nice := NiceMonomorphism(A); AP := NiceObject(A);
  PhiY := FrattiniSubgroup(Y);
  subs := Filtered(NormalSubgroups(Y), Zd -> Index(Y, Zd) = 4 and IsCyclic(Y / Zd));
  orbreps := [];
  for Zd in subs do
    if ForAll(orbreps, r -> RepresentativeAction(A, r, Zd, function(U, a) return Image(a, U); end) = fail) then Add(orbreps, Zd); fi;
  od;
  for Zd in orbreps do
    nat := NaturalHomomorphismByNormalSubgroup(Y, Zd);
    y0 := First(Elements(Y), y -> Order(Image(nat, y)) = 4);
    S0 := Stabilizer(AP, Zd, function(U, p) return Image(PreImagesRepresentative(nice, p), U); end);
    S0 := SubgroupProperty(S0, p -> Image(nat, Image(PreImagesRepresentative(nice, p), y0)) = Image(nat, y0));
    cls := Filtered(ConjugacyClassesSubgroups(S0), c -> Size(Representative(c)) = 4 and IsElementaryAbelian(Representative(c)));
    Eg := ClosureGroup(PhiY, Zd);
    subZ := List(ConjugacyClassesSubgroups(Zd), Representative);   # Zd abelian: classes are singletons
    for c in cls do
      invs := List(Filtered(Elements(Representative(c)), p -> p <> One(AP)), p -> PreImagesRepresentative(nice, p));
      ranks := List(invs, s -> RankMod2(Y, s, Y));
      if 0 in ranks or Length(Set(ranks)) > 1 then continue; fi;
      L := ClosureGroup(PhiY, Concatenation(List(invs, s -> GeneratorsOfGroup(Img(Y,s,Y)))));
      Sg := ClosureGroup(PhiY, Concatenation(List(invs, s -> GeneratorsOfGroup(Img(Y,s,Eg)))));
      if Size(L)/Size(PhiY) < 4 or Size(Sg) = Size(PhiY) then continue; fi;
      co := List(invs, s -> Coinv(Y, s));
      if Length(Set(co)) > 1 then continue; fi;
      SigY := Subgroup(Y, Concatenation(List(invs, s -> GeneratorsOfGroup(Img(Y,s,Y)))));
      SigZ := Subgroup(Y, Concatenation(List(invs, s -> GeneratorsOfGroup(Img(Y,s,Zd)))));
      Qs := Filtered(subZ, Q -> IsSubgroup(Q, SigZ) and ClosureGroup(PhiY, Q) = Sg);
      Xs := Filtered(subZ, X -> IsSubgroup(X, SigY) and ClosureGroup(PhiY, X) = L);
      pairs := Set(Concatenation(List(Qs, Q -> List(Filtered(Xs, X -> IsSubgroup(X, Q)), X -> [Size(Q), Size(X)]))));
      Add(rows, rec(inv := inv, Zinv := AbelianInvariants(Zd), r := ranks[1], dimL := LogInt(Size(L)/Size(PhiY),2),
        dimS := LogInt(Size(Sg)/Size(PhiY),2), coinv := co[1], SigY := Size(SigY), SigZ := AbelianInvariants(SigZ),
        Qorders := Set(List(Qs, Size)), pairs := pairs));
    od;
  od;
od;
Print("N-side rows: ", Length(rows), "\n");
Mside := rec();
for inv in [[4,2,2,2,2],[4,4,2,2],[8,2,2,2]] do
  Y := AbelianGroup(IsPcGroup, inv);
  A := AutomorphismGroup(Y); nice := NiceMonomorphism(A); AP := NiceObject(A);
  subs := Filtered(NormalSubgroups(Y), z -> Index(Y, z) = 4 and IsElementaryAbelian(Y / z));
  orbreps := [];
  for z in subs do
    if ForAll(orbreps, r -> RepresentativeAction(A, r, z, function(U, a) return Image(a, U); end) = fail) then Add(orbreps, z); fi;
  od;
  ach := [];
  for ZM in orbreps do
    nat := NaturalHomomorphismByNormalSubgroup(Y, ZM);
    St := Stabilizer(AP, ZM, function(U, p) return Image(PreImagesRepresentative(nice, p), U); end);
    St := SubgroupProperty(St, p -> ForAll(GeneratorsOfGroup(Y), y -> Image(nat, Image(PreImagesRepresentative(nice, p), y)) = Image(nat, y)));
    for c in ConjugacyClasses(St) do
      p := Representative(c);
      if 4 mod Order(p) <> 0 then continue; fi;
      tau := PreImagesRepresentative(nice, p);
      AddSet(ach, [RankMod2(Y, tau, Y), RankMod2(Y, tau, ZM), Size(Img(Y,tau,ZM)), Size(Img(Y,tau,Y)), AbelianInvariants(ZM)]);
    od;
  od;
  Mside.(String(inv)) := ach;
od;
for r in rows do
  r.Mok := Filtered(Mside.(String(r.inv)), a -> a[1] = r.dimL - 1 and a[2] = r.dimS - 1 and [a[3], a[4]] in r.pairs);
  Print(r.inv, " Z=", r.Zinv, " r=", r.r, " dimL=", r.dimL, " dimS=", r.dimS, " coinv=", r.coinv, " |SigY|=", r.SigY,
        " SigZ=", r.SigZ, " |Q| in ", r.Qorders, " (|Q|,|X/F|) in ", r.pairs, "\n    M-compatible [rk,rkD,|dU|,|dY|,D/H]: ", r.Mok, "\n");
od;
Print("surviving rows: ", Number(rows, r -> r.Mok <> []), " of ", Length(rows), "\nCPU ms ", Runtime() - start, "\nDONE modules3.g\n");
QUIT;
