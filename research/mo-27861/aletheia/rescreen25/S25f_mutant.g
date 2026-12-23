Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# MUTANT of S25f (class bound off by one): every finite p-group P of class >= 2 has a non-inner automorphism
# acting trivially on P/Phi(P).  Equivalently |C_Aut(P)(P/Phi(P))| > |Inn(P)| = |P/Z(P)|
# (Inn(P) always acts trivially on the abelian quotient P/Phi(P)).
MINCLASS := 2;

# Returns [ |Aut|, |image of Aut in GL(P/Phi)|, |A_Phi|, |Inn| ]
PhiTrivData := function(G)
  local p, A, Phi, hom, F, pcgs, pre, one, mats, a, imgSize, sizeA, d, inn, g, m;
  p := PrimePGroup(G);
  A := AutomorphismGroup(G);
  sizeA := Size(A);
  Phi := FrattiniSubgroup(G);
  hom := NaturalHomomorphismByNormalSubgroup(G, Phi);
  F := Image(hom);
  pcgs := Pcgs(F);
  d := Length(pcgs);
  if p^d <> Size(F) or not IsElementaryAbelian(F) then ScreenFail("Frattini quotient not elementary abelian"); fi;
  pre := List(pcgs, x -> PreImagesRepresentative(hom, x));
  one := One(GF(p));
  mats := [];
  for a in GeneratorsOfGroup(A) do
    Add(mats, List(pre, x -> ExponentsOfPcElement(pcgs, Image(hom, Image(a, x))) * one));
  od;
  # sanity: inner automorphisms act trivially on P/Phi(P)
  for g in GeneratorsOfGroup(G) do
    for m in pre do
      if Image(hom, m^g) <> Image(hom, m) then ScreenFail("inner aut nontrivial on P/Phi"); fi;
    od;
  od;
  imgSize := Size(Group(mats, IdentityMat(d, GF(p))));
  if sizeA mod imgSize <> 0 then ScreenFail("image order does not divide |Aut|"); fi;
  inn := Size(G) / Size(Centre(G));
  return [sizeA, imgSize, sizeA / imgSize, inn];
end;

# Known-answer controls (hypothesis must bite): extraspecial groups have class 2 and
# C_Aut(P/Phi) = central automorphisms of order |P/Z| = |Inn|, so the conclusion FAILS.
for id in [[32,49],[32,50],[243,65],[243,66]] do
  G := SmallGroup(id[1], id[2]);
  if NilpotencyClassOfGroup(G) <> 2 or Size(Centre(G)) <> PrimePGroup(G) then ScreenFail(Concatenation("control not extraspecial ", String(id))); fi;
  r := PhiTrivData(G);
  if r[3] <> r[4] then ScreenFail(Concatenation("control extraspecial ", String(id), " gives ", String(r))); fi;
od;
# Cross-check Aut orders against the trusted AutSucc on a few groups
for id in [[64,31],[32,6],[81,7],[243,3],[128,100]] do
  G := SmallGroup(id[1], id[2]);
  if Size(AutomorphismGroup(G)) <> Size(AutSucc(G)) then ScreenFail(Concatenation("Aut order mismatch ", String(id))); fi;
od;
# Known value: P4 = SmallGroup(64,31) has Aut of order 64 (=Aut is a 2-group).
if Size(AutSucc(SmallGroup(64,31))) <> 64 then ScreenFail("P4 aut order"); fi;
Print("controls OK\n");

orders := [[2,4],[2,5],[2,6],[2,7],[3,4],[3,5],[3,6],[5,4],[5,5]];
tested := 0; minExcess := infinity;
for pe in orders do
  n := pe[1]^pe[2];
  cnt := 0;
  for i in [1..NumberSmallGroups(n)] do
    G := SmallGroup(n, i);
    if NilpotencyClassOfGroup(G) >= MINCLASS then
      r := PhiTrivData(G);
      if r[3] mod r[4] <> 0 then ScreenFail(Concatenation("Inn not subgroup of A_Phi ", String([n,i]), String(r))); fi;
      if r[3] <= r[4] then
        ScreenFail(Concatenation("no non-inner Phi-trivial aut for SmallGroup", String([n,i]), " class ", String(NilpotencyClassOfGroup(G)), " data ", String(r)));
      fi;
      minExcess := Minimum(minExcess, r[3]/r[4]);
      cnt := cnt + 1;
    fi;
  od;
  tested := tested + cnt;
  Print("order ", pe[1], "^", pe[2], ": tested ", cnt, " groups of class >= ", MINCLASS, "\n");
od;
if tested < 1 then ScreenFail("too few groups tested"); fi;
Print("total tested ", tested, ", min |A_Phi:Inn| = ", minExcess, "\n");
ScreenPass();

