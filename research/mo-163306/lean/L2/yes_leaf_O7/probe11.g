# Diagnose kernel torsion and try the nonsplit square relation.
SizeScreen([8000, 24]);
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;

Cheap := function(G)
  return [Size(G), AbelianInvariants(G), Size(Centre(G)),
          Size(DerivedSubgroup(G)), AbelianInvariants(DerivedSubgroup(G)),
          NilpotencyClassOfGroup(G), Exponent(G),
          List(LowerCentralSeries(G), Size),
          List(DerivedSeries(G), Size)];
end;

DiagBest := function(name, P)
  local ab, Ms, invM, tt, maxsub, tr, c2, invN, mN, j, best, bj, btr;
  if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  ab := AbelianInvariants(P);
  Print(name, " |P|=", Size(P), " d=", Length(ab), " ab=", ab,
        " class=", NilpotencyClassOfGroup(P), " |P'|=", Size(DerivedSubgroup(P)), "\n");
  Ms := EvKernelsToC4(P);
  tt := EvTriples(P);
  maxsub := tt[1];
  best := -1; bj := 0; btr := fail;
  for tr in tt[2] do
    c2 := Filtered([1..Length(Ms)], j -> Size(ClosureGroup(Ms[j], tr[1])) = Size(P));
    if c2 = [] or IsAbelian(tr[1]) then continue; fi;
    if Size(DerivedSubgroup(tr[1])) < 16 then continue; fi;
    if NilpotencyClassOfGroup(tr[1]) <= 2 then continue; fi;
    if Index(tr[1], DerivedSubgroup(tr[1])) < 32 then continue; fi;
    if Length(AbelianInvariants(tr[1])) < 4 then continue; fi;
    if Length(ab) > Length(AbelianInvariants(tr[1])) then continue; fi;
    invN := Cheap(tr[1]);
    for j in c2 do
      mN := Number([1..Length(invN)], i -> invN[i] = Cheap(Ms[j])[i]) / Length(invN);
      if mN > best then best := mN; bj := j; btr := tr; fi;
    od;
  od;
  Print("  best cheap-match ", best, "\n");
  if btr = fail then return; fi;
  Print("  N ", Cheap(btr[1]), "\n");
  Print("  M ", Cheap(Ms[bj]), "\n");
  Print("  G ", List(btr[2], i -> Cheap(maxsub[i])), "\n");
end;

Read("cand_1.g");
DiagBest("cand1", Candidate());

# nonsplit: x^2 = [a,t], class-3 commutators named as relators
F := FreeGroup("t","x","y","a","b","w","z1","z2");
t:=F.1; x:=F.2; y:=F.3; a:=F.4; b:=F.5; w:=F.6; z1:=F.7; z2:=F.8;
r := [t^4, y^2, a^2, b^2, w^2, z1^2, z2^2,
      x^2 / Comm(a,t),
      Comm(x,y), Comm(t,x), Comm(t,y), Comm(a,b),
      Comm(a,y), Comm(b,x), Comm(b,y),
      Comm(w,t), Comm(w,a), Comm(w,b),
      Comm(w,x)/z1, Comm(w,y)/z2,
      Comm(Comm(a,x), y)/z1,
      Comm(Comm(b,t), a)/z2];
for z in [z1, z2] do
  for g in GeneratorsOfGroup(F) do Add(r, Comm(z, g)); od;
od;
G := F/r;
Print("nonsplit class-5 quotient\n");
hom := EpimorphismPGroup(G, 2, 5);
P := Image(hom);
imgs := List(GeneratorsOfGroup(G), g -> Image(hom, g));
Print("|P|=", Size(P), " class=", NilpotencyClassOfGroup(P),
      " d=", RankPGroup(P), " ab=", AbelianInvariants(P),
      " exp=", Exponent(P), " orders=", List(imgs, Order), "\n");
Print("x2=[a,t] ", imgs[2]^2 = Comm(imgs[4], imgs[1]),
      " [w,x] ", Order(Comm(imgs[6], imgs[2])),
      " [[a,x],y] ", Order(Comm(Comm(imgs[4], imgs[2]), imgs[3])),
      " [[b,t],a] ", Order(Comm(Comm(imgs[5], imgs[1]), imgs[4])), "\n");
if Size(P) >= 256 and Size(P) <= 65536 then
  Dgens := imgs{[4,5,6,7,8]};
  D := Subgroup(P, Dgens);
  N := ClosureGroup(D, [imgs[1]]);
  M := ClosureGroup(D, [imgs[2], imgs[3]]);
  Print("|D|=", Size(D), " |N|=", Size(N), " |M|=", Size(M),
        " MN=P ", Size(ClosureGroup(M, N)) = Size(P), "\n");
  if Size(N) > 1 and Index(P, N) < 64 then
    Print("P/N ", AbelianInvariants(P/N), " P/M ", AbelianInvariants(P/M), "\n");
    Print("N ", Cheap(N), "\nM ", Cheap(M), "\n");
  fi;
fi;
QUIT;
