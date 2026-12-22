# D1_check_next.g -- second-step filter for the 11 order-128 survivors of D1_check_member.g.
# Any member N of order 128 of a twisted 2-orbit has exp Z(N) = 4 > m = exp A, so A = C2 (A has
# pairwise distinct exponents, all < 4).  Its successor is Y = F_{C2}(N) = Z(N)[2] x| Aut(N).
# Y is again a member, so it must satisfy: Aut(Y) a 2-group, Z(Y) noncyclic with exp Z(Y) = exp Z(N),
# and exp W2(Y) >= exp Z(Y).  We test these.
SizeScreen([200,40]);;
Surv := [45,46,47,54,55,62,70,107,109,841,846];;
FC2 := function(N)
  local Z, B, iso, Bp, Z2, gens, auts, hom;
  Z := Centre(N); B := AutomorphismGroup(N);
  iso := IsomorphismPermGroup(B); Bp := Image(iso);
  Z2 := Subgroup(Z, Filtered(AsList(Z), z -> IsOne(z^2)));
  gens := GeneratorsOfGroup(Z2);
  auts := List(GeneratorsOfGroup(Bp), b -> GroupHomomorphismByImages(Z2, Z2, gens,
             List(gens, g -> Image(PreImagesRepresentative(iso, b), g))));
  hom := GroupHomomorphismByImages(Bp, Group(auts), GeneratorsOfGroup(Bp), auts);
  return SemidirectProduct(Bp, hom, Z2);
end;;
killed := 0;;
for i in Surv do
  N := SmallGroup(128, i);
  Y := FC2(N);
  Y := Image(IsomorphismPcGroup(Y));
  ZY := Centre(Y);
  reasons := [];
  if IsCyclic(ZY) then Add(reasons, "Z(Y) cyclic"); fi;
  if Exponent(ZY) <> Exponent(Centre(N)) then Add(reasons, Concatenation("exp Z(Y)=", String(Exponent(ZY)))); fi;
  if reasons = [] then
    AY := AutomorphismGroup(Y);
    if not IsPGroup(AY) or (Size(AY) > 1 and PrimePGroup(AY) <> 2) then Add(reasons, "Aut(Y) not 2-group"); 
    else
      Om := Omega(ZY, 2, 1);
      W2 := Filtered(AsList(Centre(AY)), a -> ForAll(GeneratorsOfGroup(Om), z -> Image(a, z) = z));
      e := Maximum(List(W2, Order));
      if e < Exponent(ZY) then Add(reasons, Concatenation("exp W2(Y)=", String(e))); fi;
    fi;
  fi;
  Print("N=(128,", i, ") |Y|=", Size(Y), " Z(Y)=", AbelianInvariants(ZY), " -> ",
        Concatenation("killed: ", JoinStringsWithSeparator(reasons, "; ")), "\n");
  if reasons <> [] then killed := killed + 1; else Print("  SURVIVES\n"); fi;
od;
Print("killed ", killed, " of ", Length(Surv), "\nDONE\n");
QUIT;
