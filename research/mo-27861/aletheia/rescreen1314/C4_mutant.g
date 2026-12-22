Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

CheckC4 := function(m, thirdOrder)
  local n, q, check, F, a, b, t, H, iso, P, D, Z, A, target, B, third;
  n := 2^m;
  q := 2^(m-2);
  check := function(ok, label)
    if not ok then ScreenFail(Concatenation("m=", String(m), ": ", label)); fi;
  end;

  F := FreeGroup("a", "b", "t");
  a := F.1; b := F.2; t := F.3;
  H := F / [a^n, b^2, t^2, Comm(a,b),
            a^t / (a^(q+1)*b), b^t / (a^(2*q)*b)];
  iso := IsomorphismPcGroup(H);
  P := Image(iso);
  a := Image(iso, H.1); b := Image(iso, H.2);
  check(Size(P) = 2^(m+2), "order of P");
  check(Index(P, FrattiniSubgroup(P)) = 2^2, "generator rank of P");
  check(NilpotencyClassOfGroup(P) = 3, "class of P");
  D := DerivedSubgroup(P);
  Z := Center(P);
  check(D = Subgroup(P, [a^q*b]) and Size(D) = 4, "derived subgroup of P");
  check(Z = Subgroup(P, [a^2*b]) and Size(Z) = 2^(m-1), "centre of P");

  A := AutSucc(P);
  check(Size(A) = Size(P) and IsPGroup(A), "order of Aut P");
  target := DirectProduct(QuaternionGroup(8), CyclicGroup(q), CyclicGroup(2));
  # Compare indecomposable factors (Krull-Schmidt) to avoid a large isomorphism search.
  check(SortedList(List(DirectFactorsOfGroup(A), IdGroup)) =
        SortedList(List(DirectFactorsOfGroup(target), IdGroup)), "direct product for Aut P");
  check(NilpotencyClassOfGroup(A) = 2, "class of Aut P");
  check(Index(A, FrattiniSubgroup(A)) = 2^4, "generator rank of Aut P");
  check(Size(DerivedSubgroup(A)) = 2, "derived order of Aut P");
  check(SortedList(AbelianInvariants(Center(A))) = [2,2,q], "centre of Aut P");
  check(IsomorphismGroups(P, A) = fail, "P is isomorphic to Aut P");

  B := AutSucc(A);
  check(IsPGroup(B) and Size(B) = 1024*q and Size(B) = 64*Size(P),
        "order of Aut^2 P");
  if m = 7 then check(Size(B) = 32768, "order-512 case"); fi;
  if m = 8 then check(Size(B) = 65536, "order-1024 case"); fi;
  third := Size(AutomorphismGroup(B));
  Print("m=", m, " orders: ", [Size(P), Size(A), Size(B), third], "\n");
  check(third = thirdOrder, "order of Aut^3 P");
end;;

for m in [4..8] do
  CheckC4(m, [3*2^27, 3*2^36, 2^40, 2^41, 2^42][m-3]);
od;
ScreenPass();
