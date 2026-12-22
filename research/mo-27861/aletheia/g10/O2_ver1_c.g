# O2 verifier check C: the explicit generators of Aut(M_a), the lemma's intermediate claims on class-two groups,
# and class-two groups of order 256 (strided sample with a time cap).
SizeScreen([200,30]);;
Print("GAP ", GAPInfo.Version, "\n");
for a in [2..12] do
  f := FreeGroup("x","y"); 
  G := f/[f.1^(2^(a+1)), f.2^2, f.2^-1*f.1*f.2*f.1^-(1+2^a)];
  iso := IsomorphismPcGroup(G); P := Image(iso);
  x := Image(iso, G.1); y := Image(iso, G.2); d := x^(2^a);
  s := GroupHomomorphismByImages(P, P, [x,y], [x*y, y]);
  t := GroupHomomorphismByImages(P, P, [x,y], [x, y*d]);
  bs := List(Filtered([1..2^(a+1)], IsOddInt), u -> GroupHomomorphismByImages(P,P,[x,y],[x^u,y]));
  ok := s <> fail and t <> fail and ForAll(bs, b -> b <> fail and IsBijective(b)) and IsBijective(s) and IsBijective(t);
  B := Group(Concatenation([s,t], bs));
  c := GroupHomomorphismByImages(P,P,[x,y],[x^(1+2^a),y]);
  c2 := GroupHomomorphismByImages(P,P,[x,y],[x^-1,y])*t;
  ok := ok and Size(B) = Size(P) and Size(AutomorphismGroup(P)) = Size(P)
        and ForAll(GeneratorsOfGroup(B), g -> g*c = c*g and g*c2 = c2*g) and c <> c2
        and Order(c) = 2 and Order(c2) = 2 and c <> One(B) and c2 <> One(B);
  pc := Image(IsomorphismPcGroup(B));
  Print("a=", a, " |P|=", Size(P), " gens ok=", ok, " class(Aut)=", NilpotencyClassOfGroup(pc),
        " Z(Aut)=", AbelianInvariants(Centre(pc)), "\n");
od;
# intermediate claims: exp D = exp P/Z; |Aut| >= |T| where T = kernel on P/Z equals |Hom(P/P',Z)| when no abelian direct factor
HomSize := function(W, Z)
  local w, z, r, i, j;
  w := AbelianInvariants(W); z := AbelianInvariants(Z); r := 1;
  for i in w do for j in z do r := r * Gcd(i,j); od; od;
  return r;
end;;
HasAbFactor := function(g)
  return ForAny(DirectFactorsOfGroup(g), IsAbelian) and Length(DirectFactorsOfGroup(g)) > 1;
end;;
for n in [32,64,128,81,243,729,625] do
  cnt := 0; bad := [];
  for i in [1..NrSmallGroups(n)] do
    g := SmallGroup(n,i);
    if NilpotencyClassOfGroup(g) <> 2 then continue; fi;
    Z := Centre(g); D := DerivedSubgroup(g);
    if Exponent(D) <> Exponent(g/Z) then Add(bad, [i,"exp"]); fi;
    if HasAbFactor(g) then continue; fi;
    cnt := cnt + 1;
    A := AutomorphismGroup(g);
    if Size(A) > 30000 then continue; fi;
    hom := NaturalHomomorphismByNormalSubgroup(g, Z);
    TT := Size(Filtered(AsList(A), a -> ForAll(GeneratorsOfGroup(g), x -> x^-1*Image(a,x) in Z)));
    if TT <> HomSize(g/D, Z) then Add(bad, [i,"T",TT,HomSize(g/D,Z)]); fi;
    if cnt > 60 then break; fi;
  od;
  Print("n=", n, " no-ab-factor class2 tested=", cnt, " bad=", bad, "\n");
od;
Print("DONE\n");
QUIT;

