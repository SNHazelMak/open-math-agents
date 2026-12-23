# U2 check 4: group-level fibre products G = K x_Q P, K in {(72,40),(72,41)}, |P| in {16,32}.
# Verifies: H(G) = 1 x N, G/H = K, G/gamma_oo(G) = P; the subgroup B of Aut(G) inducing inner
# automorphisms on G/H(G) has order |K||R(P)| and B/gamma_oo(B) iso T_Q(P) (the transfer
# Aut-on-cycle = K x_Q T_Q(P)); and, group-level Lemma A1, the centre of Q_B = B/(H(B)gamma_oo(B))
# lifts to a central subgroup of P_B = B/gamma_oo(B) mapped isomorphically.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g19/U2_lib.g");

Hyper := G -> UpperCentralSeries(G)[1];  # GAP lists the upper central series top-down
Resid := G -> Last(LowerCentralSeries(G));

U2Fibre := function(K, rho, P, pi)
  local D, e1, e2, gens;
  D := DirectProduct(K, P); e1 := Embedding(D,1); e2 := Embedding(D,2);
  gens := List(GeneratorsOfGroup(K), k -> Image(e1,k) * Image(e2, PreImagesRepresentative(pi, Image(rho,k))));
  Append(gens, List(GeneratorsOfGroup(Kernel(pi)), n -> Image(e2, n)));
  return Subgroup(D, gens);
end;

U2GroupTest := function(Kid, orders)
  local K, rho, Q, AutQ, Inn, n, cov, c, G, H, KH, AG, AK, InnK, hom, B, isoB, Bp, PB, QB,
        homPB, piB, dat, tq, okH, okT, okLift, ok1, cnt, fails, skipped;
  K := SmallGroup(Kid[1], Kid[2]);
  rho := NaturalHomomorphismByNormalSubgroup(K, Resid(K));
  Q := Image(rho);
  Q := Image(IsomorphismPcGroup(Q));
  rho := CompositionMapping(IsomorphismGroups(Image(NaturalHomomorphismByNormalSubgroup(K, Resid(K))), Q),
                            NaturalHomomorphismByNormalSubgroup(K, Resid(K)));
  AutQ := AutomorphismGroup(Q); Inn := U2Inn(Q, AutQ);
  Print("K = ", Kid, " Q = ", IdGroup(Q), "\n");
  for n in orders do
    cov := U2Covers(Q, n);
    cnt := 0; fails := 0; skipped := 0;
    for c in cov do
      G := U2Fibre(K, rho, c[2], c[4]);
      H := Hyper(G);
      ok1 := Size(G) = Size(K) * Size(c[3]) and Size(H) = Size(c[3])
             and IdGroup(G/H) = IdGroup(K) and IdGroup(G/Resid(G)) = IdGroup(c[2]);
      AG := AutomorphismGroup(G);
      hom := NaturalHomomorphismByNormalSubgroup(G, H);
      KH := Image(hom);
      # induced action on K = G/H, test innerness generator-wise via a homomorphism
      AK := AutomorphismGroup(KH);
      InnK := Subgroup(AK, List(GeneratorsOfGroup(KH), g -> InnerAutomorphism(KH, g)));
      B := PreImage(GroupHomomorphismByImages(AG, AK, GeneratorsOfGroup(AG),
              List(GeneratorsOfGroup(AG), a -> GroupHomomorphismByImages(KH, KH, GeneratorsOfGroup(KH),
                   List(GeneratorsOfGroup(KH), g -> Image(hom, Image(a, PreImagesRepresentative(hom, g))))))), InnK);
      isoB := IsomorphismPermGroup(B); Bp := Image(isoB);
      dat := U2Data(c[2], c[4], Q, AutQ);
      tq := U2TQ(c[2], c[4], Q, AutQ, dat);
      homPB := NaturalHomomorphismByNormalSubgroup(Bp, Resid(Bp));
      PB := Image(homPB);
      if not IsNilpotentGroup(tq.T) then cnt := cnt + 1; skipped := skipped + 1; continue; fi;
      okT := Size(Bp) = Size(K) * Size(dat.R) and Size(PB) = Size(tq.T)
             and (not IdGroupsAvailable(Size(PB)) or IdGroup(PB) = IdGroup(tq.T));
      piB := NaturalHomomorphismByNormalSubgroup(PB, Image(homPB, Hyper(Bp)));
      QB := Image(piB);
      okLift := IdGroup(QB) = IdGroup(Q) and U2CentralLift(PB, piB, QB);
      cnt := cnt + 1;
      if not (ok1 and okT and okLift) then fails := fails + 1;
        Print("FAIL ", n, " ", c[1], " ", [ok1, okT, okLift], "\n"); fi;
    od;
    Print("K = ", Kid, " |P| = ", n, " covers tested ", cnt, " (T non-nilpotent, skipped: ", skipped, ") failures ", fails, "\n");
  od;
end;

U2GroupTest([72,40], [16,32]);
U2GroupTest([72,41], [16,32]);
Print("DONE\n");
QUIT_GAP(0);

