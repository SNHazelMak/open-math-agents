# Verifier library for Ltw3 (independent of the author's SplitTwist).
# F_A(X) is realised as the centraliser of Inn(K x 1) in Aut(K x X), K complete with K^ab = A.
Read("../screenlib.g");
ScreenSelfTest();

Kc2 := SymmetricGroup(3);;                       # ab C2
Kc4 := Image(IsomorphismPcGroup(Group((1,2,3,4,5),(2,3,5,4))));;   # Hol(C5), ab C4
Kc6 := Image(IsomorphismPcGroup(Group((1,2,3,4,5,6,7),(2,4,3,7,5,6))));; # Hol(C7), ab C6
Kc22 := DirectProduct(SymmetricGroup(3),SymmetricGroup(4));;   # ab C2^2
KS := [ ["C2",Kc2,[2]], ["C4",Kc4,[4]], ["C6",Kc6,[2,3]], ["C2xC2",Kc22,[2,2]] ];;

CheckComplete := function(K)
  local A;
  A := AutomorphismGroup(K);
  return Size(Centre(K))=1 and Size(A)=Size(K);
end;;

# order of Hom(A, Z(X)) for A = prod C_{m_i} (m_i the invariants; here passed as cyclic factors)
HomOrder := function(inv, Z)
  return Product(inv, m -> Number(Z, z -> z^m = One(Z)));
end;;

# Successor via Aut(K x X): returns a perm/pc group isomorphic to F_A(X)
Succ := function(K, inv, X)
  local G, A, inn, Y, iso, YY;
  G := DirectProduct(K, X);
  A := AutomorphismGroup(G);
  inn := Group(List(GeneratorsOfGroup(Image(Embedding(G,1))), g -> ConjugatorAutomorphism(G,g)));
  Y := Centralizer(A, inn);
  if Size(A) <> Size(K)*Size(Y) then Print("FAIL product order\n"); QUIT_GAP(1); fi;
  if Size(Y) <> HomOrder(inv, Centre(X))*Size(AutomorphismGroup(X)) then
    Print("FAIL formula order\n"); QUIT_GAP(1);
  fi;
  iso := IsomorphismPermGroup(Y);
  YY := Image(iso);
  if IsSolvableGroup(YY) then YY := Image(IsomorphismPcGroup(YY)); fi;
  return YY;
end;;

# exact 2-rank (dimension) : max over elementary abelian 2-subgroups
RankLattice := function(G)
  local S, m, c, H;
  S := SylowSubgroup(G,2); m := 1;
  for c in ConjugacyClassesSubgroups(S) do
    H := Representative(c);
    if IsElementaryAbelian(H) and Size(H) > m then m := Size(H); fi;
  od;
  return LogInt(m,2);
end;;

RankRec := function(G)
  local best, recur, S;
  S := SylowSubgroup(G,2);
  if Size(S)=1 then return 0; fi;
  S := Image(IsomorphismPcGroup(S));
  best := 1;
  recur := function(C)
    local Z, cl, x;
    Z := Omega(Centre(C),2,1);
    best := Maximum(best, Size(Z));
    if Size(C) <= best or IsAbelian(C) then return; fi;
    for cl in ConjugacyClasses(C) do
      x := Representative(cl);
      if Order(x)=2 and not x in Z then recur(Centralizer(C,x)); fi;
    od;
  end;
  recur(S);
  return LogInt(best,2);
end;;

Rank2 := function(G)
  local r1, r2;
  r2 := RankRec(G);
  if Size(SylowSubgroup(G,2)) <= 128 then
    r1 := RankLattice(G);
    if r1 <> r2 then Print("FAIL rank routines disagree ", r1, " ", r2, "\n"); QUIT_GAP(1); fi;
  fi;
  return r2;
end;;
