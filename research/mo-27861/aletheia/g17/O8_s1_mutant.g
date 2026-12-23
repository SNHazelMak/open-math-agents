Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

O8Check := function(n, id, zorder, expectedR, allowed)
  local I, Z, tag, epi, iso, D, M, omega, lifts, rows, homs, signatures,
        direct, left, right, orders, chi, good, graph, P, C, lhs, R;
  I := SmallGroup(n,id);
  Z := CyclicGroup(zorder);
  tag := Concatenation(String(IdGroup(I)), " with C", String(Size(Z)));
  epi := EpimorphismSchurCover(I);
  iso := IsomorphismPcGroup(Source(epi));
  D := Image(iso);
  M := Image(iso,Kernel(epi));
  if not IsSubgroup(Center(D),M) or not IsSubgroup(DerivedSubgroup(D),M)
     or Size(D) <> Size(I)*Size(M) then
    ScreenFail(Concatenation(tag, ": invalid stem cover"));
  fi;

  # Test injectivity on all of Omega_1, including the identity. Since these
  # commutators are central, their values on generators determine the row.
  omega := Filtered(Elements(Center(I)), b -> IsOne(b^3));
  lifts := List(omega, b -> Image(iso,PreImagesRepresentative(epi,b)));
  rows := List(lifts, b -> List(GeneratorsOfGroup(D), g -> Comm(b,g)));
  homs := AllHomomorphisms(M,Z);
  signatures := Set(homs, h -> List(GeneratorsOfGroup(M), k -> Image(h,k)));
  if Length(signatures) <> Length(homs) or
     Length(homs) <> Product(AbelianInvariants(M), a -> Gcd(a,Size(Z))) then
    ScreenFail(Concatenation(tag, ": incomplete or repeated maps"));
  fi;
  direct := DirectProduct(D,Z);
  left := Embedding(direct,1);
  right := Embedding(direct,2);
  orders := [];
  for chi in homs do
    good := Length(Set(rows, row -> List(row, k -> Image(chi,k)))) = Length(omega);
    # Form the central quotient even for rejected maps, as an independent
    # check that the good-map test detects precisely the desired center.
    graph := Subgroup(direct,List(GeneratorsOfGroup(M),
      k -> Image(left,k)*Image(right,Image(chi,k))^-1));
    P := direct/graph;
    C := Center(P);
    if Size(P) <> Size(I)*Size(Z) or good <> (Size(C)=Size(Z)) then
      ScreenFail(Concatenation(tag, ": pushout center disagrees with pairing"));
    fi;
    if good then
      if not IsCyclic(C) or IdGroup(P/C) <> IdGroup(I) then
        ScreenFail(Concatenation(tag, ": incorrect central quotient"));
      fi;
      Add(orders,Size(AutSucc(P)));
    fi;
  od;
  R := Length(orders);
  lhs := Size(AutSucc(I))*Size(AutSucc(Z));
  Print(tag, ": maps=", Length(homs), " R=", R, " lhs=", lhs,
        " Aut orders with multiplicities=", Collected(orders), "\n");
  if R=0 or ForAny(orders, a -> a*R < lhs) then
    ScreenFail(Concatenation(tag, ": counting bound"));
  fi;
  if expectedR <> fail then
    if R <> expectedR then
      ScreenFail(Concatenation(tag, ": expected R=",String(expectedR),
                               ", observed ",String(R)));
    fi;
    if lhs <> 3^8*R or ForAny(orders, a -> a=3^8 or not a in allowed) then
      ScreenFail(Concatenation(tag, ": equality or automorphism spectrum"));
    fi;
  fi;
end;;

O8Check(729,87,9,12,[3^11,3^12,1062882]);
# For id 28 inspect the pushouts and counting bound, not all extensions.
O8Check(243,28,27,fail,fail);
O8Check(243,26,27,23,[78732,354294,708588]);
ScreenPass();
