# G1 checks: shared routine. For a nonabelian 2-group g with |Aut g| = a:
# out = |Out g|, hom = |Hom(g/g', Z)|, homW = |Hom(g/ZP', Z cap P')|, z2z = |Z_2 : Z|.
HomOrder := function(A, B)  # A,B lists of abelian invariants (prime powers)
  local r, x, y;
  r := 1;
  for x in A do for y in B do r := r * Gcd(x, y); od; od;
  return r;
end;

G1Count := rec(tot:=0, zphi:=0, v1:=0, v2:=0, v3:=0, v4:=0, e4notphi:=0, out2:=0, outlowE:=0);

G1Check := function(n, i, a)
  local g, z, d, phi, nat, z2, out, U, hom, zd, W, homW, z2z, E, dd, eu;
  g := SmallGroup(n, i);
  if IsAbelian(g) then return; fi;
  G1Count.tot := G1Count.tot + 1;
  z := Center(g); d := DerivedSubgroup(g); phi := FrattiniSubgroup(g);
  out := a * Size(z) / n;
  if not IsInt(out) then Error("nonint ", n, " ", i); fi;
  nat := NaturalHomomorphismByNormalSubgroup(g, z);
  z2 := PreImage(nat, Center(Image(nat)));
  z2z := Size(z2) / Size(z);
  E := Exponent(z);
  U := AbelianInvariants(g / d);
  hom := HomOrder(U, AbelianInvariants(z));
  zd := Intersection(z, d);
  W := AbelianInvariants(g / ClosureGroup(z, d));
  homW := HomOrder(W, AbelianInvariants(zd));
  # (V1) unconditional: |Z_2:Z| <= |Hom(P/ZP', Z cap P')|
  if z2z > homW then G1Count.v1 := G1Count.v1 + 1; Print("VIOL1 ", n, " ", i, "\n"); fi;
  if IsSubgroup(phi, z) then
    G1Count.zphi := G1Count.zphi + 1;
    # (V2) Z <= Phi  =>  |Out| * |Z_2:Z| >= |Hom(P/P',Z)|
    if out * z2z < hom then G1Count.v2 := G1Count.v2 + 1; Print("VIOL2 ", n, " ", i, "\n"); fi;
    # (V3) Z <= Phi and exp(P/P') >= exp Z  =>  |Out| * |Z_2:Z| >= |Z| * 2^(d(P)-1)
    eu := Maximum(U); dd := Length(U);
    if eu >= E and out * z2z < Size(z) * 2^(dd - 1) then
      G1Count.v3 := G1Count.v3 + 1; Print("VIOL3 ", n, " ", i, "\n"); fi;
  elif E >= 4 then
    G1Count.e4notphi := G1Count.e4notphi + 1;
    # (V4) exp Z >= 4 and Z not <= Phi  =>  |Out| >= 4
    if out < 4 then G1Count.v4 := G1Count.v4 + 1; Print("VIOL4 ", n, " ", i, "\n"); fi;
  fi;
  if out = 2 then G1Count.out2 := G1Count.out2 + 1; Print("OUT2 ", n, " ", i, " expZ=", E, "\n"); fi;
  if out < E then G1Count.outlowE := G1Count.outlowE + 1; Print("OUT<EXPZ ", n, " ", i, "\n"); fi;
end;
