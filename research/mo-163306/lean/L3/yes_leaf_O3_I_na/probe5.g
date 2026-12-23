# Probe 5: lift the abelianization-matched sigma family past order 4096.
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;
F := FreeGroup("a", "b", "u");; fa := F.1;; fb := F.2;; fu := F.3;;
Cm := function(x, y) return x^-1 * y^-1 * x * y; end;;

Try := function(name, rels, wu, cls)
  local G, ep, Q, qa, qb, qu, phi, nu, M, N, s, all, r, i, Gs;
  all := [];
  for r in rels do
    s := r;
    for i in [1..3] do
      Add(all, s);
      s := MappedWord(s, [fa, fb, fu], [fb, (fa * fb)^-1, fu * wu]);
    od;
  od;
  G := F / all;
  ep := EpimorphismPGroup(G, 2, cls);
  Q := Image(ep);
  Print(name, " cls", cls, " |P|=", Size(Q));
  if Size(Q) < 32 or Size(Q) > 2^20 then Print(" skip\n"); return; fi;
  qa := Image(ep, G.1); qb := Image(ep, G.2); qu := Image(ep, G.3);
  phi := GroupHomomorphismByImages(Q, C4, [qa, qb, qu], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(Q, V4, [qa, qb, qu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then
    Print(" badq\n"); return;
  fi;
  M := Kernel(phi); N := Kernel(nu);
  Gs := List([qa, qb, qa * qb], x -> ClosureGroup(N, x));
  Print(" Mab ", AbelianInvariants(M), " Nab ", AbelianInvariants(N),
        " |M'| ", Size(DerivedSubgroup(M)), " |N'| ", Size(DerivedSubgroup(N)),
        " Z ", [Size(Centre(M)), Size(Centre(N)), Size(Centre(Q))],
        " exp ", [Exponent(M), Exponent(N)],
        " cl ", [NilpotencyClassOfGroup(M), NilpotencyClassOfGroup(N)],
        " |D| ", Size(Intersection(M, N)),
        " Gz ", List(Gs, g -> Size(Centre(g))),
        " Gab ", List(Gs, AbelianInvariants), "\n");
  if AbelianInvariants(M) = AbelianInvariants(N) and Size(Q) >= 8192
     and Size(Centre(M)) = Size(Centre(N)) then
    Print("  SAVECODE ", CodePcGroup(Q), "\n");
  fi;
end;;

base := [Cm(fa^2, fb), Cm(fa, fu)^2, fa^8, fu^4 * fa^2 * fb^2, Cm(fa, fb)^4, fu^16, fa^2 * fu^-4];;
Print("=== lifts ===\n");
Try("full", base, fa^2, 5);
Try("dropComm4", Filtered(base, r -> r <> Cm(fa, fb)^4), fa^2, 4);
Try("dropFuProd", Filtered(base, r -> r <> fu^4 * fa^2 * fb^2), fa^2, 4);
Try("dropCm2", Filtered(base, r -> r <> Cm(fa^2, fb)), fa^2, 4);
Try("dropCufu", Filtered(base, r -> r <> Cm(fa, fu)^2), fa^2, 4);
Try("onlyPower", [fa^8, fu^16, fa^2 * fu^-4, Cm(fa, fb)^2], fa^2, 4);
Try("onlyPower5", [fa^8, fu^16, fa^2 * fu^-4, Cm(fa, fb)^2], fa^2, 5);
Print("DONE\n");
QUIT;
