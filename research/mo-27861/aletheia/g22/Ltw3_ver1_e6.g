IDX := 4;; ORDS := [4,8,16];; MAXKP := 1200;; MAXY2 := 2^12;;
Read("Ltw3_ver1_lib.g");
# Direct construction of F_A(X) = Hom(A,Z(X)) x| Aut(X), cross-validated against Succ (via Aut(K x X)).
FDirect := function(inv, X)
  local B, iso, H, Z, parts, M, emb, gens, f, acts, mu, Y;
  B := AutomorphismGroup(X); iso := IsomorphismPermGroup(B); H := Image(iso);
  Z := Centre(X);
  parts := List(inv, m -> Subgroup(Z, Filtered(AsList(Z), z -> z^m = One(Z))));
  parts := Filtered(parts, p -> Size(p) > 1);
  if Length(parts) = 0 then return H; fi;
  M := DirectProduct(parts);
  gens := Concatenation(List([1..Length(parts)], i -> List(GeneratorsOfGroup(parts[i]), z -> [i,z])));
  f := a -> GroupHomomorphismByImages(M, M, List(gens, p -> Image(Embedding(M,p[1]),p[2])),
                                     List(gens, p -> Image(Embedding(M,p[1]),Image(a,p[2]))));
  acts := List(GeneratorsOfGroup(H), h -> f(PreImagesRepresentative(iso,h)));
  mu := GroupHomomorphismByImages(H, Group(acts, IdentityMapping(M)), GeneratorsOfGroup(H), acts);
  Y := SemidirectProduct(H, mu, M);
  Y := Image(IsomorphismPermGroup(Y));
  if IsSolvableGroup(Y) then Y := Image(IsomorphismPcGroup(Y)); fi;
  if Size(Y) <> HomOrder(inv, Z)*Size(B) then Print("FAIL FDirect order\n"); QUIT_GAP(1); fi;
  return Y;
end;;
KI := KS[IDX];; K := KI[2];; inv := KI[3];;
if not CheckComplete(K) then Print("FAIL K not complete\n"); QUIT_GAP(1); fi;
Print("K=",KI[1]," ab=",AbelianInvariants(K),"\n");
nweak := 0;; nstrict := 0;; non2 := 0;; skipped := 0;; agree := 0;; ties := [];; minGap := infinity;;
for ord in ORDS do
  for i in [1..NrSmallGroups(ord)] do
    P := SmallGroup(ord,i);
    if not IsPGroup(AutomorphismGroup(P)) then continue; fi;
    Print("# ",IdGroup(P),"\n"); Yd := FDirect(inv, P);
    if Size(Yd)*Size(K) <= MAXKP then
      Y := Succ(K, inv, P);
      if IdGroup(Y) <> IdGroup(Yd) then Print("FAIL FDirect vs Aut(KxP)\n"); QUIT_GAP(1); fi;
      agree := agree+1;
    fi;
    Y := Yd;
    a := Rank2(P); b := Rank2(Y);
    nweak := nweak+1;
    if b < a then Print("FAIL weak growth P=",IdGroup(P),"\n"); QUIT_GAP(1); fi;
    if b = a then Add(ties, IdGroup(P)); fi;
    if not IsAbelian(P) and IsPGroup(Y) and not IsAbelian(Y) then
      if Size(AutomorphismGroup(Y))*HomOrder(inv,Centre(Y)) > MAXY2 then skipped := skipped+1; continue; fi;
      Y2 := FDirect(inv, Y);
      c := Rank2(Y2);
      nstrict := nstrict+1;
      if not IsPGroup(Y2) then non2 := non2+1; fi;
      minGap := Minimum(minGap, c-b);
      Print("  P=",IdGroup(P)," |Y|=",Size(Y)," |Y2|=",Size(Y2)," 2grp=",IsPGroup(Y2)," ranks ",a,",",b,",",c,"\n");
      if c < b+1 then Print("FAIL strict P=",IdGroup(P),"\n"); QUIT_GAP(1); fi;
    fi;
  od;
  Print("through ",ord," weak=",nweak," agree=",agree," strict=",nstrict," non2=",non2," minGap=",minGap," skipped=",skipped," ties=",ties,"\n");
od;
Print("DONE OK\n");



