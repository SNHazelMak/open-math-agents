SizeScreen([4000, 24]);;
F := FreeGroup("a", "b", "c");;
a := F.1;; b := F.2;; c := F.3;;
sg := function(w) return [w, MappedWord(w, [a,b,c], [b,c,a]), MappedWord(w, [a,b,c], [c,a,b])]; end;
Build := function(pow, cls)
  local rels, G, epi, P, iso, Q, gens, phi, s, N, hab, A, gensA, ords, C4, c4, hom, M, dimq;
  rels := Concatenation(sg(a^pow), sg(Comm(a,b)^2), sg(Comm(Comm(a,b),c)^2));
  G := F / rels;
  epi := EpimorphismPGroup(G, 2, cls);
  P := Image(epi);
  iso := NaturalHomomorphismByNormalSubgroup(P, LowerCentralSeries(P)[cls]);
  # if class already < cls, gamma_cls may be 1
  Q := Image(iso);
  gens := List(GeneratorsOfGroup(G), x -> Image(iso, Image(epi, x)));
  dimq := function(H)
    local ab, om;
    ab := H / DerivedSubgroup(H);
    om := Omega(ab, 2, 1);
    return [AbelianInvariants(H), Size(ab) / Size(om)];
  end;
  phi := FrattiniSubgroup(Q);
  s := gens[1] * gens[2] * gens[3];
  N := ClosureGroup(phi, s);
  hab := NaturalHomomorphismByNormalSubgroup(Q, DerivedSubgroup(Q));
  A := Image(hab);
  gensA := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gensA, Order);
  C4 := CyclicGroup(IsPcGroup, 4); c4 := MinimalGeneratingSet(C4)[1];
  hom := GroupHomomorphismByImagesNC(A, C4, gensA, List(ords, function(o)
    if o mod 4 = 0 then return c4; else return One(C4); fi; end));
  M := PreImage(hab, Kernel(hom));
  Print("pow ", pow, " cls ", cls, " |Q| ", Size(Q), " expPhi ", Exponent(phi),
        " Nab ", dimq(N), " Mab ", dimq(M), " |N| ", Size(N), " |M| ", Size(M), "\n");
end;
Build(4, 4);
Build(8, 4);
QUIT;
