# d=3, P^ab aimed at C4^3, sigma cycling t1->t2->t3->t1.
# pc: t1,t2,t3, z1,z2,z3, c12,c23,c31, w1,w2,w3, u
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;

O4C3 := function(deep)
  local g, c;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[4]);
  SetPower(c, 2, g[5]);
  SetPower(c, 3, g[6]);
  # [t2,t1]=c12, [t3,t1]=c31, [t3,t2]=c23
  SetConjugate(c, 2, 1, g[2] * g[7]);
  SetConjugate(c, 3, 1, g[3] * g[9]);
  SetConjugate(c, 3, 2, g[3] * g[8]);
  if deep then
    # cycle class-3: c12^t3=c12*w1, c23^t1=c23*w2, c31^t2=c31*w3
    SetConjugate(c, 7, 3, g[7] * g[10]);
    SetConjugate(c, 8, 1, g[8] * g[11]);
    SetConjugate(c, 9, 2, g[9] * g[12]);
    # and a commutator inside the derived group
    SetConjugate(c, 8, 7, g[8] * g[13]);
  fi;
  return GroupByRws(c);
end;

O4Cheap := function(G)
  return [Size(G), AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          NilpotencyClassOfGroup(G), Exponent(G), Length(AbelianInvariants(G)),
          Size(FrattiniSubgroup(G)), Size(Omega(G, 2, 1))];
end;

O4Run := function(deep)
  local P, g, phi, V, pc, s, N, sigma, imgs, hom, Gs, hab, A, gens, ords, C4, c, tuples, t, seen, M, best, sc, k;
  P := O4C3(deep);
  Print("deep ", deep, " consistent ", IsInternallyConsistent(Pcgs(P)),
        " |P| ", Size(P), " ab ", AbelianInvariants(P), " class ", NilpotencyClassOfGroup(P),
        " |P'| ", Size(DerivedSubgroup(P)), " d ", Length(AbelianInvariants(P)), "\n");
  if not IsInternallyConsistent(Pcgs(P)) then return; fi;
  g := Pcgs(P);
  # N = preimage of diagonal <t1 t2 t3>
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi);
  Print("  P/Phi ", AbelianInvariants(V), " images ", List(g{[1..3]}, x -> ExponentsOfPcElement(Pcgs(V), Image(phi, x))), "\n");
  s := g[1] * g[2] * g[3];
  N := ClosureGroup(FrattiniSubgroup(P), s);
  Print("  |N| ", Size(N), " normal ", IsNormal(P, N), " P/N ", AbelianInvariants(P / N), "\n");
  if Size(N) * 4 <> Size(P) then return; fi;
  # try sigma
  imgs := [g[2], g[3], g[1], g[5], g[6], g[4], g[8], g[9], g[7], g[11], g[12], g[10], g[13]];
  hom := GroupHomomorphismByImages(P, P, g, imgs);
  Print("  sigma ", hom <> fail, "\n");
  if hom <> fail then
    Gs := List([g[1], g[2], g[1] * g[2]], x -> ClosureGroup(N, x));
    Print("  Geq ", O4Cheap(Gs[1]) = O4Cheap(Gs[2]) and O4Cheap(Gs[1]) = O4Cheap(Gs[3]),
          " ", O4Cheap(Gs[1]), "\n");
  fi;
  Print("  Ncheap ", O4Cheap(N), "\n");
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  Print("  ab gens orders ", ords, "\n");
  if not ForAny(ords, o -> o mod 4 = 0) then return; fi;
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
  tuples := Cartesian(List(ords, function(o)
    if o mod 4 = 0 then return [0, 1, 2, 3]; else return [0, 2]; fi; end));
  seen := []; best := -1;
  for t in tuples do
    if ForAny(t, x -> x mod 2 = 1) and not t in seen then
      Add(seen, List(t, x -> (4 - x) mod 4));
      k := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c ^ x));
      if k <> fail and Size(Image(k)) = 4 then
        M := PreImage(hab, Kernel(k));
        if Size(ClosureGroup(M, N)) = Size(P) then
          sc := Number([1..Length(O4Cheap(N))], i -> O4Cheap(M)[i] = O4Cheap(N)[i]);
          if sc > best then
            best := sc;
            Print("  Mmatch ", sc, " M ", O4Cheap(M), "\n");
          fi;
        fi;
      fi;
    fi;
  od;
  Print("  best ", best, "\n");
end;

O4Run(false);
O4Run(true);
QUIT;
