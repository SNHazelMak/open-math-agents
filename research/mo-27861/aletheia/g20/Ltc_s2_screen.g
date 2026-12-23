Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# CLAIM Ltc predictions
EqPred := function(A, P)
  return Size(P) = 1 or (IsCyclic(A) and IsCyclic(P) and (Size(A) = 2 or Size(P) = 2));
end;
PerPred := function(A, P)
  return Size(P) = 1 or (IsCyclic(A) and Size(P) = 2);
end;
# F_A(P) := Hom(A, Z(P)) Xcur| Aut(P), Aut(P) acting on Hom by postcomposition.
# Hom(A,Z) = prod_i Omega_{a_i}(Z) for A = prod_i C_{2^{a_i}}.

HomSizeLtc := function(A, Z)
  local n, q;
  n := 1;
  for q in AbelianInvariants(A) do
    n := n * Number(AsList(Z), z -> IsOne(z^q));
  od;
  return n;
end;

Is2PowerLtc := n -> n = 2^LogInt(n, 2);

# returns rec(size, group) with group = fail when F_A(P) is not a 2-group
FAGroupLtc := function(A, P)
  local Z, invs, Aut, hsize, Om, D, embs, iso, Q, gensD, genQ, mkAut, autsD, H, hom, F, r;
  if Size(P) = 1 then return rec(size := 1, group := TrivialGroup(IsPcGroup)); fi;
  Z := Centre(P);
  invs := AbelianInvariants(A);
  Aut := AutomorphismGroup(P);
  hsize := HomSizeLtc(A, Z);
  if not Is2PowerLtc(Size(Aut)) then
    return rec(size := hsize * Size(Aut), group := fail);
  fi;
  Om := List(invs, q -> Subgroup(P, Filtered(AsList(Z), z -> IsOne(z^q))));
  r := Length(Om);
  D := DirectProduct(Om);
  embs := List([1..r], i -> Embedding(D, i));
  if Size(D) <> hsize then ScreenFail("internal: Hom size mismatch"); fi;
  if Size(Aut) = 1 then return rec(size := hsize, group := D); fi;
  iso := IsomorphismPcGroup(Aut);
  Q := Image(iso);
  gensD := Concatenation(List([1..r], i -> List(GeneratorsOfGroup(Om[i]), g -> Image(embs[i], g))));
  mkAut := function(alpha)
    local imgs;
    imgs := Concatenation(List([1..r], i -> List(GeneratorsOfGroup(Om[i]),
                g -> Image(embs[i], Image(alpha, g)))));
    return GroupHomomorphismByImages(D, D, gensD, imgs);
  end;
  genQ := GeneratorsOfGroup(Q);
  autsD := List(genQ, q -> mkAut(PreImagesRepresentative(iso, q)));
  if fail in autsD then ScreenFail("internal: action not a hom"); fi;
  H := Group(autsD, IdentityMapping(D));
  hom := GroupHomomorphismByImages(Q, H, genQ, autsD);
  if hom = fail then ScreenFail("internal: action map not a hom"); fi;
  F := SemidirectProduct(Q, hom, D);
  if Size(F) <> Size(Q) * Size(D) then ScreenFail("internal: semidirect size"); fi;
  return rec(size := Size(F), group := F);
end;

CycLtc := l -> AbelianGroup(IsPcGroup, l);

# --- known-answer controls for the F_A construction (independent of the claim)
if IdGroup(FAGroupLtc(CycLtc([2]), CyclicGroup(2)).group) <> [2,1] then ScreenFail("KA F_C2(C2)"); fi;
if IdGroup(FAGroupLtc(CycLtc([2]), CyclicGroup(4)).group) <> [4,2] then ScreenFail("KA F_C2(C4)"); fi;
if IdGroup(FAGroupLtc(CycLtc([4]), CyclicGroup(4)).group) <> [8,3] then ScreenFail("KA F_C4(C4)=D8"); fi;
if IdGroup(FAGroupLtc(CycLtc([2]), CyclicGroup(8)).group) <> [8,5] then ScreenFail("KA F_C2(C8)"); fi;
if IdGroup(FAGroupLtc(CycLtc([4]), CyclicGroup(8)).group) <> [16,11] then ScreenFail("KA F_C4(C8)=D8xC2"); fi;
if IdGroup(FAGroupLtc(CycLtc([2,2]), CyclicGroup(2)).group) <> [4,2] then ScreenFail("KA F_C2^2(C2)"); fi;
# Hom count vs brute force
for a in [[2],[4],[2,2],[2,4]] do
  for z in [[2],[4],[8],[2,2],[2,4],[2,2,2]] do
    if HomSizeLtc(CycLtc(a), CycLtc(z)) <> Length(AllHomomorphisms(CycLtc(a), CycLtc(z))) then
      ScreenFail("KA hom count");
    fi;
  od;
od;
Print("F_A known answers OK\n");

Alist := [[2],[4],[8],[16],[2,2],[2,4],[4,4],[2,8],[2,2,2]];
Plist := Concatenation(List([0..6], k -> AllSmallGroups(2^k, IsAbelian)));
for P in Plist do
  if Size(P) > 1 and Size(AutomorphismGroup(P)) <> Size(AutSucc(P)) then ScreenFail("Aut size vs AutSucc"); fi;
od;

nEq := 0; nPer := 0; nCases := 0;
for a in Alist do
  A := CycLtc(a);
  for P in Plist do
    nCases := nCases + 1;
    res := FAGroupLtc(A, P);
    if res.size < Size(P) then
      Print("A=", a, " P=", IdGroup(P), " |F|=", res.size, "\n");
      ScreenFail("predicted |F_A(P)| >= |P| violated");
    fi;
    if (res.size = Size(P)) <> EqPred(A, P) then
      Print("A=", a, " P=", IdGroup(P), " |F|=", res.size, " pred=", EqPred(A, P), "\n");
      ScreenFail("equality characterisation mismatch");
    fi;
    if res.size = Size(P) then nEq := nEq + 1; fi;
    # orbit iteration from the abelian start
    Xcur := P; returned := false; steps := 0;
    while steps < 4 do
      steps := steps + 1;
      r := FAGroupLtc(A, Xcur);
      if r.group = fail then break; fi;
      Xcur := r.group;
      if Size(Xcur) = Size(P) and IdGroup(Xcur) = IdGroup(P) then returned := true; break; fi;
      if Size(Xcur) > 256 then break; fi;
    od;
    if returned then nPer := nPer + 1; fi;
    if returned <> PerPred(A, P) then
      Print("A=", a, " P=", IdGroup(P), " returned=", returned, " pred=", PerPred(A, P), "\n");
      ScreenFail("periodic-orbit prediction mismatch");
    fi;
  od;
od;
Print("cases=", nCases, " equalities=", nEq, " returning orbits=", nPer, "\n");
if nEq < 10 or nPer < 10 then ScreenFail("too few biting cases"); fi;
ScreenPass();