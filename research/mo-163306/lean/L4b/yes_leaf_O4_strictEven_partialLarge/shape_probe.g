# Shape probe for O4.strictEven.partialLarge. Prints diagnostics, does not score.
SizeScreen([2000, 16]);;

# sigma on free group <t,x,y,s>: x->y->(xy)^-1, t and s fixed.
F := FreeGroup("t", "x", "y", "s");
t := F.1; x := F.2; y := F.3; s := F.4;
sigma := GroupHomomorphismByImages(F, F, [t, x, y, s], [t, y, (x * y)^-1, s]);
close := function(r)
  return [r, Image(sigma, r), Image(sigma, Image(sigma, r))];
end;

Report := function(name, P)
  local ab, phi, V, d;
  if P = fail then
    Print(name, " FAIL\n");
    return;
  fi;
  ab := AbelianInvariants(P);
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi);
  d := Length(Pcgs(V));
  Print(name, " |P|=", Size(P), " d=", d, " cl=", NilpotencyClassOfGroup(P),
        " exp=", Exponent(P), " ab=", ab,
        " |P'|=", Size(DerivedSubgroup(P)),
        " |Z|=", Size(Centre(P)), "\n");
end;

TryPQ := function(name, rels, class)
  local R, r, G, epi, P;
  R := [];
  for r in rels do Append(R, close(r)); od;
  G := F / R;
  epi := EpimorphismPGroup(G, 2, class);
  if epi = fail then
    Print(name, " pq fail\n");
    return fail;
  fi;
  P := Image(epi);
  Report(name, P);
  return P;
end;

# Reduce by a central series step, keeping a 2-group. One random central involution.
Shrink := function(P, target)
  local z, g, Q;
  Q := P;
  while Size(Q) > target and Size(Centre(Q)) > 1 do
    z := First(GeneratorsOfGroup(Centre(Q)), g -> Order(g) > 1);
    if z = fail then break; fi;
    Q := Q / Subgroup(Q, [z]);
  od;
  return Q;
end;

Print("PROBE pq\n");
TryPQ("split4", [x^2, t^4, s^2, Comm(x, y)], 4);
TryPQ("split5", [x^2, t^4, s^2, Comm(x, y)], 5);
TryPQ("nonsplit5", [x^4, t^4, s^2, Comm(x, y)], 5);
TryPQ("nonsplit6", [x^4, t^8, s^2, Comm(x, y), Comm(x, s)], 5);
TryPQ("act5", [x^4, t^4, s^2, Comm(x, y), Comm(Comm(x, t), x)], 5);
Print("PROBE pq done\n");
QUIT;
