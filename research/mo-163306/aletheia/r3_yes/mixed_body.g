# Mixed product search (draft_2, Section 1.3).  For (B,B0) with B/B0 ~ C2^2, the three overgroups pairwise
# isomorphic (condition (a)) and d(B) <= d(B0)+1, B' <> B0' (Lemma 5'), and for every A1 with |B||A1| <= 1024 and
# every homomorphism f = (g,h): B x A1 -> C4 that is onto and nontrivial on BOTH factors, test whether
# ker f ~ A1 x B0.  A hit gives the witness P = (B x A1) x B, M = ker f x B, N = (B x A1) x B0.
# Driver must define MXB (list of B orders), MXSTART (index into the filtered pair list), MXGUARD (seconds).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");;
if not IsBound(MxNAs) then MxNAs := [2, 4, 8, 16, 32, 64, 128, 256]; fi;
MxC4 := CyclicGroup(IsPcGroup, 4);;
MxC2 := CyclicGroup(IsPcGroup, 2);;
MxEmb := GroupHomomorphismByImages(MxC2, MxC4, [MinimalGeneratingSet(MxC2)[1]], [MinimalGeneratingSet(MxC4)[1]^2]);;
MxInv := GroupHomomorphismByImages(MxC4, MxC4, [MinimalGeneratingSet(MxC4)[1]], [MinimalGeneratingSet(MxC4)[1]^-1]);;
# all nontrivial homs X -> C4, as lists of images of GeneratorsOfGroup(X), tagged with image order
MxHoms := function(X, signs)
  local res, e, gens, d;
  gens := GeneratorsOfGroup(X); res := [];
  for e in GQuotients(X, MxC4) do
    # d = |U'| for U = preimage of 2C4 (used by the derived-order filter of Lemma 6)
    d := Size(DerivedSubgroup(PreImage(e, Subgroup(MxC4, [MinimalGeneratingSet(MxC4)[1]^2]))));
    Add(res, [4, List(gens, x -> Image(e, x)), d]);
    if signs then Add(res, [4, List(gens, x -> Image(MxInv, Image(e, x))), d]); fi;
  od;
  for e in GQuotients(X, MxC2) do Add(res, [2, List(gens, x -> Image(MxEmb, Image(e, x))), Size(DerivedSubgroup(X))]); od;
  return res;
end;;
MxInv4 := X -> [AbelianInvariants(X), Size(DerivedSubgroup(X)), Size(Centre(X)), Exponent(X),
                Collected(List(ConjugacyClasses(X), c -> [Order(Representative(c)), Size(c)]))];;
MxPairs := function(nbs)
  local Bs, nb, j, B, B0, q, ovs, ids;
  Bs := [];
  for nb in nbs do for j in [1..NrSmallGroups(nb)] do
    B := SmallGroup(nb, j);
    if IsAbelian(B) then continue; fi;
    for B0 in AmV4Kernels(B) do
      if RankPGroup(B) > (function(H) if Size(H)=1 then return 0; fi; return RankPGroup(H); end)(B0) + 1 then continue; fi;
      if Size(DerivedSubgroup(B0)) = Size(DerivedSubgroup(B)) then continue; fi;
      q := NaturalHomomorphismByNormalSubgroup(B, B0);
      ovs := List(Filtered(AllSubgroups(Image(q)), H -> Size(H) = 2), H -> PreImage(q, H));
      ids := List(ovs, IdGroup);
      if ids[1] = ids[2] and ids[1] = ids[3] then Add(Bs, [nb, j, B0]); fi;
    od;
  od; od;
  return Bs;
end;;
MxRun := function(nbs, start, guard)
  return MxRunTo(nbs, start, infinity, guard);
end;;
MxRunTo := function(nbs, start, stop, guard)
  local t0, dA1, dB0, Bs, k, x, B, B0, gB, HB, na, i, A1, gA, HA, T, invT, idT, DP, e1, e2, gensDP, g, h, f, H, stats, io;
  t0 := NanosecondsSinceEpoch();
  Bs := MxPairs(nbs);
  Print("PAIRS ", Length(Bs), " ", List(Bs, x -> [x[1], x[2], IdGroup(x[3])]), "\n");
  stats := rec(tests := 0, inv := 0, id := 0, bothonto := 0, ord := [0,0,0]);
  for k in [start..Minimum(stop, Length(Bs))] do
    x := Bs[k]; B := SmallGroup(x[1], x[2]); B0 := x[3];
    HB := MxHoms(B, false); gB := GeneratorsOfGroup(B);
    for na in MxNAs do
      if na * x[1] > 1024 then continue; fi;
      for i in [1..NrSmallGroups(na)] do
        if NanosecondsSinceEpoch() - t0 > guard * 10^9 then
          Print("TIMEGUARD k=", k, " B=", x{[1,2]}, " A1=", [na, i], " stats=", stats, "\n"); return; fi;
        A1 := SmallGroup(na, i);
        HA := MxHoms(A1, true); gA := GeneratorsOfGroup(A1);
        if HA = [] then continue; fi;
        T := DirectProduct(A1, B0); invT := MxInv4(T); idT := fail; dA1 := Size(DerivedSubgroup(A1)); dB0 := Size(DerivedSubgroup(B0));
        DP := DirectProduct(B, A1); e1 := Embedding(DP, 1); e2 := Embedding(DP, 2);
        gensDP := Concatenation(List(gB, y -> Image(e1, y)), List(gA, y -> Image(e2, y)));
        for g in HB do for h in HA do
          if g[1] = 2 and h[1] = 2 then continue; fi;
          stats.tests := stats.tests + 1;
          # both onto: H' = (B x A1)' (Lemma 6), excluded by Theorem B
          if g[1] = 4 and h[1] = 4 then stats.bothonto := stats.bothonto + 1; continue; fi;
          # Lemma 6: |H'| = |U'||V'| must equal |A1'||B0'|
          if g[3] * h[3] <> dA1 * dB0 then stats.ord[1] := stats.ord[1] + 1; continue; fi;
          f := GroupHomomorphismByImages(DP, MxC4, gensDP, Concatenation(g[2], h[2]));
          H := Kernel(f);
          if Size(DerivedSubgroup(H)) <> g[3] * h[3] then Print("ERROR Lemma6 ", x{[1,2]}, [na,i], "\n"); fi;
          if AbelianInvariants(H) <> invT[1] then continue; fi;
          if Size(DerivedSubgroup(H)) <> invT[2] then continue; fi;
          if MxInv4(H) <> invT then continue; fi;
          stats.inv := stats.inv + 1;
          if g[1] = 4 and h[1] = 4 then Print("ERROR both-onto invariant match ", x{[1,2]}, [na,i], "\n"); fi;
          if Size(H) <= 256 then
            if idT = fail then idT := IdGroup(T); fi;
            if IdGroup(H) = idT then
              stats.id := stats.id + 1;
              Print("HIT B=", x{[1,2]}, " B0=", IdGroup(B0), " A1=", [na, i], " imgs=", [g[1], h[1]], " g=", g[2], " h=", h[2], "\n");
            fi;
          else
            io := IsomorphismGroups(H, T);
            if io <> fail then stats.id := stats.id + 1; Print("HIT(iso) B=", x{[1,2]}, " A1=", [na,i], "\n"); fi;
          fi;
        od; od;
      od;
    od;
    Print("DONE k=", k, " B=", x{[1,2]}, " B0=", IdGroup(B0), " secs=", Int((NanosecondsSinceEpoch()-t0)/10^9), " stats=", stats, "\n");
  od;
  Print("STOP stats=", stats, " secs=", Int((NanosecondsSinceEpoch()-t0)/10^9), "\n");
end;;


