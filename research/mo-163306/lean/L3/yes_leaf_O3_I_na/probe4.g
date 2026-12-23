# Probe 4: which relators equalise M^ab and N^ab in the sigma family.
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;
F := FreeGroup("a", "b", "u");; fa := F.1;; fb := F.2;; fu := F.3;;
Cm := function(x, y) return x^-1 * y^-1 * x * y; end;;

Try := function(name, rels, wu, cls)
  local G, ep, Q, qa, qb, qu, phi, nu, M, N, s, all, r, i;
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
  if Size(Q) < 16 then Print(name, " tiny ", Size(Q), "\n"); return; fi;
  qa := Image(ep, G.1); qb := Image(ep, G.2); qu := Image(ep, G.3);
  phi := GroupHomomorphismByImages(Q, C4, [qa, qb, qu], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(Q, V4, [qa, qb, qu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then
    Print(name, " badq |Q|=", Size(Q), "\n"); return;
  fi;
  M := Kernel(phi); N := Kernel(nu);
  Print(name, " |P|=", Size(Q), " dP ", Length(AbelianInvariants(Q)),
        " Mab ", AbelianInvariants(M), " Nab ", AbelianInvariants(N),
        " |M'| ", Size(DerivedSubgroup(M)), " |N'| ", Size(DerivedSubgroup(N)),
        " |ZM| ", Size(Centre(M)), " |ZN| ", Size(Centre(N)),
        " |ZP| ", Size(Centre(Q)), " expM ", Exponent(M), " expN ", Exponent(N),
        " clM ", NilpotencyClassOfGroup(M), " clN ", NilpotencyClassOfGroup(N), "\n");
end;;

base := [Cm(fa^2, fb), Cm(fa, fu)^2, fa^8, fu^4 * fa^2 * fb^2, Cm(fa, fb)^4, fu^16];;
Print("=== relator variants cls 4 ===\n");
Try("a2=u4", Concatenation(base, [fa^2 * fu^-4]), fa^2, 4);
Try("a2=1", Concatenation(base, [fa^2]), fa^0, 4);
Try("a4=u4", Concatenation(base, [fa^4 * fu^-4]), fa^2, 4);
Try("comm=u2", Concatenation(base, [Cm(fa, fb) * fu^-2]), fa^2, 4);
Try("a2=comm", Concatenation(base, [fa^2 * Cm(fa, fu)^-1]), fa^2, 4);
Try("u2=a4", Concatenation(base, [fu^2 * fa^-4]), fa^2, 4);
Try("a2=u4c3", [fa^8, fu^16, fa^2 * fu^-4, Cm(fa, fb)^2, Cm(fa, fu)^2], fa^2, 4);
Try("kill4", [fa^4, fu^4, Cm(fa, fb)^2, Cm(fa, fu)^2, Cm(fa^2, fb)], fa^0, 5);
Try("diag", [fa^8, fu^8, fa^2 * fb^2 * fu^-2, Cm(fa, fb)^2, Cm(fa, fu)^4, Cm(fa^2, fu)], fa^2, 4);
Print("DONE\n");
QUIT;
