dir := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/";
out := Concatenation(dir, "O3_ver1_lemmas.out");
PrintTo(out, "GAP ", GAPInfo.Version, " lemma tests\n");
nT1 := 0; bad1 := 0; nT2 := 0; bad2 := 0; nT3 := 0; bad3 := 0;
Analyse := function(G, tag)
  local z, p, A, phi, PA, PInn, C, gz, cz, rkV, za, M, gens, ag, x, a, Q, rM, fixZ, r;
  z := Centre(G); p := Size(z);
  if not IsPrimeInt(p) or IsCyclic(G) then return; fi;
  A := AutomorphismGroup(G);
  phi := IsomorphismPermGroup(A); PA := Image(phi);
  PInn := Image(phi, InnerAutomorphismsAutomorphismGroup(A));
  C := Centralizer(PA, PInn);
  gz := MinimalGeneratingSet(z)[1];
  cz := Number(AsList(C), c -> Image(PreImagesRepresentative(phi, c), gz) = gz);
  rkV := Number(AbelianInvariants(FactorGroup(G, ClosureGroup(DerivedSubgroup(G), z))), x -> x mod p = 0);
  nT1 := nT1 + 1;
  if cz <> p^rkV then bad1 := bad1 + 1; AppendTo(out, "BAD_T1 ", tag, " ", cz, " ", p^rkV, "\n"); fi;
  za := Size(Centre(PA));
  if IsPrimeInt(za) then
    nT2 := nT2 + 1;
    if not (za = p or (p - 1) mod za = 0) then bad2 := bad2 + 1; AppendTo(out, "BAD_T2 ", tag, " p=", p, " r=", za, "\n"); fi;
  fi;
  fixZ := ForAll(GeneratorsOfGroup(A), a -> Image(a, gz) = gz);
  if fixZ then
    gens := ShallowCopy(GeneratorsOfGroup(G));
    M := ClosureGroup(DerivedSubgroup(G), z);
    for a in GeneratorsOfGroup(A) do
      for x in gens do M := ClosureGroup(M, Image(a, x) * x^-1); od;
    od;
    M := NormalClosure(G, M);
    rM := Number(AbelianInvariants(FactorGroup(G, M)), x -> x mod p = 0);
    nT3 := nT3 + 1;
    # Z(Aut) = Out-fixed part of Aut_{c,Z} = Hom(G/M, C_p)
    if za <> p^rM then bad3 := bad3 + 1; AppendTo(out, "BAD_T3 ", tag, " |ZAut|=", za, " pred=", p^rM, "\n"); fi;
  fi;
end;
for n in [1..150] do
  if n in [64, 128] then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    Analyse(SmallGroup(n, i), [n, i]);
  od;
  AppendTo(out, "order ", n, " T1 ", nT1, "/", bad1, " T2 ", nT2, "/", bad2, " T3 ", nT3, "/", bad3, "\n");
od;
# fixed points with nontrivial centre
for id in [[8,3],[12,4],[40,12],[48,48],[84,7],[108,26],[220,7],[240,189],[312,45],[432,533]] do
  G := SmallGroup(id[1], id[2]); A := AutomorphismGroup(G);
  AppendTo(out, "FIX ", id, " |Z|=", Size(Centre(G)), " |Out|=", Size(A)*Size(Centre(G))/Size(G),
    " Zdirect=", Length(Filtered(NormalSubgroups(G), N -> Size(Intersection(N, Centre(G)))=1 and Size(N)*Size(Centre(G))=Size(G))) > 0, "\n");
od;
# Section 3 formula and p=2 complete case
for pr in [[SymmetricGroup(3),2],[SymmetricGroup(3),3],[AlternatingGroup(4),2],[AlternatingGroup(4),3],[DihedralGroup(10),2],[DihedralGroup(10),5],[SymmetricGroup(4),2],[SymmetricGroup(4),3],[AlternatingGroup(5),2],[SmallGroup(42,1),2],[SmallGroup(42,1),3],[SmallGroup(42,1),7],[SmallGroup(20,3),2],[SmallGroup(20,3),5]] do
  H := pr[1]; p := pr[2]; K := DirectProduct(H, CyclicGroup(p));
  hom := p^Number(AbelianInvariants(H), x -> x mod p = 0);
  AppendTo(out, "SEC3 ", IdGroup(H), " p=", p, " |AutK|=", Size(AutomorphismGroup(K)), " pred=", Size(AutomorphismGroup(H))*hom*(p-1), "\n");
od;
for H in [SymmetricGroup(4), SymmetricGroup(5), SymmetricGroup(6), SmallGroup(42,1)] do
  K := DirectProduct(H, CyclicGroup(2)); A := Image(IsomorphismPermGroup(AutomorphismGroup(K)));
  AppendTo(out, "COMPLETEx2 ", Size(H), " |Out H|=", Size(AutomorphismGroup(H))/Size(H), " AutK~K=", IsomorphismGroups(A, K) <> fail, "\n");
od;
AppendTo(out, "DONE T1 ", nT1, "/", bad1, " T2 ", nT2, "/", bad2, " T3 ", nT3, "/", bad3, "\n");
QUIT;
