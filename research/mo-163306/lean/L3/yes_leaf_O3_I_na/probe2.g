# Probe 2: symmetric family variants and a transport-shaped pc family.
# Compact report only.

LoadPackage("smallgrp");;

C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;

Cheap := function(G)
  return [Size(G), AbelianInvariants(G), Size(Centre(G)), Size(DerivedSubgroup(G)),
          NilpotencyClassOfGroup(G), Exponent(G), RankPGroup(G)];
end;

F := FreeGroup("a", "b", "u");; fa := F.1;; fb := F.2;; fu := F.3;;
Comm2 := function(x, y) return x^-1 * y^-1 * x * y; end;;
Sg := function(w, wu)
  return MappedWord(w, [fa, fb, fu], [fb, (fa * fb)^-1, fu * wu]);
end;;
Orb3 := function(w, wu) return [w, Sg(w, wu), Sg(Sg(w, wu), wu)]; end;;

TestSym := function(rels, wu, cls, name)
  local G, ep, Q, qa, qb, qu, phi, nu, M, N, sQ, gens, i, Gs, g;
  G := F / Concatenation(List(rels, r -> Orb3(r, wu)));
  ep := EpimorphismPGroup(G, 2, cls);
  Q := Image(ep);
  if Size(Q) = 1 then Print(name, " trivial\n"); return; fi;
  qa := Image(ep, G.1); qb := Image(ep, G.2); qu := Image(ep, G.3);
  phi := GroupHomomorphismByImages(Q, C4, [qa, qb, qu], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(Q, V4, [qa, qb, qu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then
    Print(name, " |Q|=", Size(Q), " bad quotients\n"); return;
  fi;
  M := Kernel(phi); N := Kernel(nu);
  sQ := GroupHomomorphismByImages(Q, Q, [qa, qb, qu],
    [qb, (qa * qb)^-1, qu * MappedWord(wu, [fa, fb, fu], [qa, qb, qu])]);
  Gs := [];
  if sQ <> fail and IsBijective(sQ) then
    # the three index-2 overgroups of N are N<qa>, N<qb>, N<qa*qb>
    Gs := List([qa, qb, qa * qb], x -> ClosureGroup(N, x));
  fi;
  Print(name, " |P|=", Size(Q), " P", Cheap(Q), "\n");
  Print("  M", Cheap(M), "\n");
  Print("  N", Cheap(N), "\n");
  if Gs <> [] then
    Print("  G", List(Gs, Cheap), "\n");
    Print("  Zratio M/P ", Size(Centre(M)) / Size(Centre(Q)),
          " N/P ", Size(Centre(N)) / Size(Centre(Q)),
          " G/P ", List(Gs, X -> Size(Centre(X)) / Size(Centre(Q))), "\n");
  fi;
end;;

# cand_3 relators: positions 23,5,2,19,9,4 and wu = a^2 (WUL[2] if unfiltered)
base := [Comm2(fa^2, fb), Comm2(fa, fu)^2, fa^8, fu^4 * fa^2 * fb^2, Comm2(fa, fb)^4, fu^16];;
Print("=== symmetric variants ===\n");
TestSym(base, fa^2, 4, "base4");
TestSym(base, fa^2, 5, "base5");
TestSym(Concatenation(base, [fa^4]), fa^2, 5, "a4");
TestSym(Concatenation(base, [fa^4, Comm2(fa, fu)]), fa^2, 5, "a4comm");
TestSym(Concatenation(base, [fu^4]), fa^0, 5, "u4id");
TestSym([fa^4, fu^4, Comm2(fa, fb)^2, Comm2(fa, fu)^2, Comm2(fa^2, fu)], fa^0, 6, "tight");
TestSym([fa^8, fu^8, Comm2(fa, fb)^2, Comm2(fa, fu)^4, (fa * fu)^4], fa^2, 5, "alt");
TestSym([fa^4, fb^4, fu^8, Comm2(fa, fb)^2, Comm2(fa, fu)^2, Comm2(fa^2, fb), fu^2 * fa^2 * fb^2], fa^0, 6, "swaptry");

Print("=== transport-shaped p-quotients ===\n");
# t,a,b outside; x,y,z inside D. Force P/<x,y,z,powers,comms> = C4 x C2^2.
Ft := FreeGroup("t", "a", "b", "x", "y", "z");;
t := Ft.1;; a := Ft.2;; b := Ft.3;; x := Ft.4;; y := Ft.5;; z := Ft.6;;
# A family of relation sets. Each should make t^4, a^2, b^2, [a,b] land in <x,y,z>.
families := [
  ["heis", [t^4, a^2, b^2, Comm2(a, b) * x^-1, Comm2(t, a) * y^-1, Comm2(t, b) * z^-1,
            Comm2(x, y), Comm2(x, z), Comm2(y, z), x^2, y^2, z^2,
            Comm2(t, x), Comm2(t, y) * x^-1, Comm2(t, z),
            Comm2(a, x), Comm2(a, y), Comm2(a, z) * x^-1,
            Comm2(b, x), Comm2(b, y) * x^-1, Comm2(b, z)]],
  ["jord", [t^8, a^2, b^2, x^4, y^4, z^2,
            Comm2(a, b) * z^-1,
            Comm2(t, x) * y^-1, Comm2(t, y) * z^-1, Comm2(t, z),
            Comm2(a, x) * z^-1, Comm2(a, y), Comm2(a, z),
            Comm2(b, x), Comm2(b, y) * z^-1, Comm2(b, z),
            Comm2(x, y) * z^-1, Comm2(x, z), Comm2(y, z),
            t^4 * x^-2]],
  ["c3mod", [t^4, a^4, b^4, x^2, y^2, z^2,
            Comm2(a, b) * x^-1, a^2 * y^-1, b^2 * z^-1,
            Comm2(t, a) * y^-1, Comm2(t, b) * z^-1,
            Comm2(t, x) * y^-1, Comm2(t, y) * x^-1, Comm2(t, z),
            Comm2(a, x), Comm2(a, y) * z^-1, Comm2(a, z),
            Comm2(b, x) * z^-1, Comm2(b, y), Comm2(b, z) * y^-1,
            Comm2(x, y), Comm2(x, z), Comm2(y, z)]]
];;

TestFam := function(name, rels, cls)
  local G, ep, Q, gt, ga, gb, gx, gy, gz, D0, M, N, gensD;
  G := Ft / rels;
  ep := EpimorphismPGroup(G, 2, cls);
  Q := Image(ep);
  gt := Image(ep, G.1); ga := Image(ep, G.2); gb := Image(ep, G.3);
  gx := Image(ep, G.4); gy := Image(ep, G.5); gz := Image(ep, G.6);
  D0 := NormalClosure(Q, Subgroup(Q, [gx, gy, gz, gt^4, ga^2, gb^2, Comm2(ga, gb)]));
  # better D: kernel of the map to C4 x C2^2 if it exists
  Print(name, " cls", cls, " |Q|=", Size(Q), " ", Cheap(Q), " |D0|=", Size(D0), "\n");
end;;

for fam in families do
  TestFam(fam[1], fam[2], 4);
  TestFam(fam[1], fam[2], 5);
od;
Print("DONE\n");
QUIT;
