Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# MUTANT of Ltc (off by one): |F_A(P)| <= |P| for cyclic P with |P| <= 4 (not just P = C2) under A = C4 or C8
CLAIM := rec(
  small := function(Aname, P)
    if Aname = "C2" then return IsCyclic(P); fi;
    if Aname in ["C4", "C8"] then return IsCyclic(P) and Size(P) <= 4; fi;
    return false;
  end,
  fixedC2 := ["C2", "C4", "C8"],
  periodic := rec(C2 := [[2]], C4 := [[2]], C8 := [[2]], C2xC2 := [])
);
# ---------------- harness (independent construction of F_A(P)) ----------------
ALIST := [ ["C2",[2]], ["C4",[4]], ["C2xC2",[2,2]], ["C8",[8]] ];
AGROUP := function(orders)
  if Length(orders) = 1 then return CyclicGroup(IsPcGroup, orders[1]); fi;
  return DirectProduct(List(orders, a -> CyclicGroup(IsPcGroup, a)));
end;
IsTwoPower := n -> n = 1 or (n mod 2 = 0 and Set(Factors(n)) = [2]);
OmegaA := function(P, a)
  return Subgroup(P, Filtered(AsList(P), x -> IsOne(x^a)));
end;
HomSize := function(P, orders)   # P abelian
  return Product(orders, a -> Size(OmegaA(P, a)));
end;
# F_A(P) = Hom(A,Z(P)) x| Aut(P) for abelian P, built as (prod_i Omega_{a_i}(P)) x| Aut(P)
BuildF := function(P, orders)
  local k, D, embs, projs, gens, H, Aut, apply, autH, hom, F, i;
  if not IsAbelian(P) then ScreenFail("BuildF called on nonabelian P"); fi;
  k := Length(orders);
  if k = 1 then
    D := P; embs := [IdentityMapping(P)]; projs := [IdentityMapping(P)];
  else
    D := DirectProduct(List(orders, a -> P));
    embs := List([1..k], i -> Embedding(D, i));
    projs := List([1..k], i -> Projection(D, i));
  fi;
  gens := Concatenation(List([1..k], i ->
            List(GeneratorsOfGroup(OmegaA(P, orders[i])), x -> Image(embs[i], x))));
  H := Subgroup(D, gens);
  Aut := AutomorphismGroup(P);
  if Size(Aut) = 1 then
    F := H;
  else
    apply := function(alpha, h)
      return Product(List([1..k], i -> Image(embs[i], Image(alpha, Image(projs[i], h)))));
    end;
    autH := List(GeneratorsOfGroup(Aut), alpha -> GroupHomomorphismByImages(H, H,
               GeneratorsOfGroup(H), List(GeneratorsOfGroup(H), h -> apply(alpha, h))));
    if fail in autH then ScreenFail("action not a homomorphism"); fi;
    hom := GroupHomomorphismByImages(Aut, Group(autH), GeneratorsOfGroup(Aut), autH);
    if hom = fail then ScreenFail("action map not a hom"); fi;
    F := SemidirectProduct(Aut, hom, H);
  fi;
  if Size(F) <> Size(H) * Size(Aut) then ScreenFail("BuildF size mismatch"); fi;
  if IsSolvableGroup(F) then F := Image(IsomorphismPcGroup(F)); fi;
  return F;
end;
AbPartGroups := function(n)
  return List(Partitions(n), p -> AbelianGroup(IsPcGroup, List(p, e -> 2^e)));
end;

# ---- T0: hom counts cross-checked against AllHomomorphisms, abelian enumeration sanity
for n in [1..5] do
  for P in AbPartGroups(n) do
    for A in ALIST do
      if Length(AllHomomorphisms(AGROUP(A[2]), P)) <> HomSize(P, A[2]) then
        ScreenFail(Concatenation("T0 homcount ", A[1], " ", String(AbelianInvariants(P))));
      fi;
    od;
  od;
od;
for n in [1..6] do
  if Number([1..NrSmallGroups(2^n)], i -> IsAbelian(SmallGroup(2^n, i))) <> NrPartitions(n) then
    ScreenFail("T0 abelian enumeration");
  fi;
od;
Print("T0 ok\n");

# ---- T1: explicit F vs formula on small cases; abelian-ness of F_A(P)
for n in [1..4] do
  for P in AbPartGroups(n) do
    if IsTwoPower(Size(AutSucc(P))) then
      for A in ALIST do
        F := BuildF(P, A[2]);
        if Size(F) <> HomSize(P, A[2]) * Size(AutSucc(P)) then ScreenFail("T1 size"); fi;
      od;
    fi;
  od;
od;
Print("T1 ok\n");

# ---- T2: order statement over all abelian 2-groups P (1<|P|<=2^9) with Aut(P) a 2-group
for n in [1..9] do
  for p in Partitions(n) do
    if n <= 6 or Length(Set(p)) = Length(p) then
      P := AbelianGroup(IsPcGroup, List(p, e -> 2^e));
      autsz := Size(AutSucc(P));
      if IsTwoPower(autsz) then
        for A in ALIST do
          fsz := HomSize(P, A[2]) * autsz;
          obs := fsz <= Size(P);
          if obs <> CLAIM.small(A[1], P) then
            ScreenFail(Concatenation("T2 order statement at A=", A[1], " P=", String(AbelianInvariants(P)),
              " |F|=", String(fsz), " |P|=", String(Size(P))));
          fi;
          if obs and A[1] = "C2" and IsCyclic(P) and fsz <> Size(P) then
            ScreenFail("T2 equality for cyclic P under C2");
          fi;
        od;
      fi;
    fi;
  od;
od;
Print("T2 ok\n");

# ---- T3: A=C2, P=C_{2^m}, m>=2: F abelian, repeated C2 factors, Aut(F) has odd factor
for m in [2..8] do
  P := CyclicGroup(IsPcGroup, 2^m);
  F := BuildF(P, [2]);
  if not IsAbelian(F) then ScreenFail("T3 F not abelian"); fi;
  if Number(AbelianInvariants(F), x -> x = 2) < 2 then ScreenFail("T3 no repeated C2"); fi;
  if IsTwoPower(Size(AutSucc(F))) then ScreenFail("T3 Aut(F) is a 2-group"); fi;
  if IsCyclic(F) then ScreenFail("T3 F cyclic"); fi;
od;
Print("T3 ok\n");

# ---- T4: C2 fixed exactly for the predicted A
C2 := CyclicGroup(IsPcGroup, 2);
for A in ALIST do
  F := BuildF(C2, A[2]);
  if (SafeId(F) = [2,1]) <> (A[1] in CLAIM.fixedC2) then
    ScreenFail(Concatenation("T4 fixedness of C2 at A=", A[1], " got ", String(SafeId(F))));
  fi;
od;
Print("T4 ok\n");

# ---- T5: orbit simulation from every abelian 2-group of order <= 2^6
for A in ALIST do
  cyc := [];
  for n in [1..6] do
    for P in AbPartGroups(n) do
      cur := P; keys := [AbelianInvariants(cur)];
      for step in [1..8] do
        if not (IsAbelian(cur) and IsTwoPower(Size(cur))) then break; fi;
        if Size(cur) > 2^9 then break; fi;
        if not IsTwoPower(Size(AutSucc(cur))) then break; fi;   # then F contains Aut(cur): not a 2-group
        cur := BuildF(cur, A[2]);
        if not (IsAbelian(cur) and IsTwoPower(Size(cur))) then break; fi;
        k := AbelianInvariants(cur);
        pos := Position(keys, k);
        if pos <> fail then
          for j in [pos..Length(keys)] do AddSet(cyc, keys[j]); od;
          break;
        fi;
        Add(keys, k);
      od;
    od;
  od;
  if cyc <> CLAIM.periodic.(A[1]) then
    ScreenFail(Concatenation("T5 periodic abelian orbits for A=", A[1], ": ", String(cyc)));
  fi;
od;
Print("T5 ok\n");
ScreenPass();