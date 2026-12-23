# Collector convention: SetConjugate(c,i,j,w) needs i>j.
# pc order: j, i, r, u, v, w, z, s. All relative order 2.
# j^2=i^2=z=[i,j], r^2=s not forced into P' (r is not inverted).
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;

O4Build := function(bits)
  local g, c, p, k;
  g := GeneratorsOfGroup(FreeGroup(8));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[7]);          # j^2 = z
  SetPower(c, 2, g[7]);          # i^2 = z
  SetPower(c, 3, g[8]);          # r^2 = s
  SetConjugate(c, 2, 1, g[2] * g[7]);  # j conjugates i to i*z = i^{-1}
  # bits: commutators of r,u,v,w by j then by i, each a mask into <z,s>=gens 7,8
  # stored as list of 8 integers in 0..3 (bit0=z, bit1=s), order:
  # [r by j, u by j, v by j, w by j, r by i, u by i, v by i, w by i]
  for k in [1..4] do
    if bits[k] mod 2 = 1 then SetConjugate(c, 2 + k, 1, g[2 + k] * g[7]); fi;
    if QuoInt(bits[k], 2) mod 2 = 1 then
      if bits[k] mod 2 = 1 then
        SetConjugate(c, 2 + k, 1, g[2 + k] * g[7] * g[8]);
      else
        SetConjugate(c, 2 + k, 1, g[2 + k] * g[8]);
      fi;
    fi;
    if bits[4 + k] mod 2 = 1 then SetConjugate(c, 2 + k, 2, g[2 + k] * g[7]); fi;
    if QuoInt(bits[4 + k], 2) mod 2 = 1 then
      if bits[4 + k] mod 2 = 1 then
        SetConjugate(c, 2 + k, 2, g[2 + k] * g[7] * g[8]);
      else
        SetConjugate(c, 2 + k, 2, g[2 + k] * g[8]);
      fi;
    fi;
  od;
  p := GroupByRws(c);
  return p;
end;

O4Cheap := function(G)
  return [Size(G), AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          NilpotencyClassOfGroup(G), Exponent(G), Size(FrattiniSubgroup(G))];
end;

O4Test := function(bits)
  local P, g, N, Gs, hab, A, gens, ords, C4, c, tuples, t, hom, seen, M, best, sc, ij;
  P := O4Build(bits);
  if not IsInternallyConsistent(Pcgs(P)) then
    Print("inconsistent ", bits, "\n");
    return;
  fi;
  g := Pcgs(P);
  N := Subgroup(P, g{[3..8]});
  if not IsNormal(P, N) then Print("N not normal ", bits, "\n"); return; fi;
  Print("bits ", bits, " |P| ", Size(P), " abP ", AbelianInvariants(P),
        " class ", NilpotencyClassOfGroup(P), " |P'| ", Size(DerivedSubgroup(P)),
        " |N| ", Size(N), " Nab ", AbelianInvariants(N),
        " |N'| ", Size(DerivedSubgroup(N)), "\n");
  Gs := List([g[2], g[1], g[1] * g[2]], x -> ClosureGroup(N, x));
  Print("  Gcheap ", List(Gs, O4Cheap), "\n");
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  if not ForAny(ords, o -> o mod 4 = 0) then Print("  no C4\n"); return; fi;
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
  tuples := Cartesian(List(ords, function(o)
    if o mod 4 = 0 then return [0, 1, 2, 3]; else return [0, 2]; fi; end));
  seen := []; best := -1;
  for t in tuples do
    if ForAny(t, x -> x mod 2 = 1) and not t in seen then
      Add(seen, List(t, x -> (4 - x) mod 4));
      hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c ^ x));
      if hom <> fail and Size(Image(hom)) = 4 then
        M := PreImage(hab, Kernel(hom));
        sc := Number([1..7], i -> O4Cheap(M)[i] = O4Cheap(N)[i]);
        if sc > best then best := sc;
          Print("  best ", sc, "/7 M ", O4Cheap(M), "\n");
        fi;
      fi;
    fi;
  od;
end;

# a few hand actions: r moved by j/i into <z,s>, module partly moved
O4Test([1,0,0,0, 2,0,0,0]);
O4Test([1,1,0,0, 2,0,1,0]);
O4Test([0,1,1,0, 0,1,0,1]);
O4Test([1,1,1,0, 1,0,1,1]);
QUIT;
