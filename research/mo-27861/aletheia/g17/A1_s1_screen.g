Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# Independent screen for claim A1.
# Consequence tested: no group of order < 1024 lies on a NONCONSTANT periodic
# Aut-tower (G_{i+1} ~ Aut G_i, G_{i+p} ~ G_i, members not all isomorphic).
# Every member of such a cycle must have order >= 1024 (and, if < 18432, be a
# 2- or 3-group; 2-group cycles must have all orders >= 1024).
# We iterate Aut (via trusted AutSucc) from every SmallGroup of order <= 127,
# keep all iterates of order <= CAP, detect Aut-cycles among them and check
# every detected cycle against the claim predicate.  Constant towers
# (Aut G ~ G, e.g. D8, S4, S3) are excluded by the hypothesis "nonconstant";
# the harness verifies such constant cycles really occur so the hypothesis bites.

INCLUDE_CONSTANT := false;
CAP := 1023;     # cycles entirely below 1024 are exactly the forbidden ones
DEPTH := 10;

SameIso := function(U, V)
  local a, b;
  if Size(U) <> Size(V) then return false; fi;
  a := SafeId(U); b := SafeId(V);
  if a <> fail and b <> fail then return a = b; fi;
  return IsomorphismGroups(U, V) <> fail;
end;

ClaimOK := function(cyc)
  local Q, n, f;
  for Q in cyc do
    n := Size(Q);
    if n < 1024 then return false; fi;
    if n < 18432 then
      f := Set(Factors(n));
      if not (f = [2] or f = [3]) then return false; fi;
    fi;
  od;
  if ForAll(cyc, W -> IsPGroup(W) and PrimePGroup(W) = 2) and
     ForAny(cyc, W -> Size(W) < 1024) then return false; fi;
  return true;
end;

RunScreen := function()
  local nConst, nNonconst, nGroups, constIds, visited, n, k, G, chain, done,
        d, H, hid, A, j, cyc;
  nConst := 0; nNonconst := 0; nGroups := 0; constIds := []; visited := [];
  for n in [1..127] do
    for k in [1..NrSmallGroups(n)] do
      G := SmallGroup(n, k);
      nGroups := nGroups + 1;
      chain := [G];
      done := false;
      d := 0;
      while not done and d < DEPTH do
        d := d + 1;
        H := chain[Length(chain)];
        if Size(H) > CAP then break; fi;
        hid := SafeId(H);
        # forward orbit of H already explored from an earlier start
        if hid <> fail and hid in visited then break; fi;
        if hid <> fail then AddSet(visited, hid); fi;
        A := AutSucc(H);
        j := PositionProperty(chain, W -> SameIso(W, A));
        if j <> fail then
          cyc := chain{[j..Length(chain)]};
          if Length(cyc) = 1 then
            nConst := nConst + 1;
            AddSet(constIds, SafeId(cyc[1]));
            if INCLUDE_CONSTANT and not ClaimOK(cyc) then
              ScreenFail(Concatenation("periodic (constant) tower of order ",
                String(Size(cyc[1])), " id ", String(SafeId(cyc[1])),
                " from start ", String([n,k])));
            fi;
          else
            nNonconst := nNonconst + 1;
            Print("nonconstant cycle from ", [n,k], ": ",
                  List(cyc, W -> [Size(W), SafeId(W)]), "\n");
            if not ClaimOK(cyc) then
              ScreenFail(Concatenation("nonconstant periodic tower with member of order < 1024, start ",
                String([n,k]), " orders ", String(List(cyc, Size))));
            fi;
          fi;
          done := true;
        else
          Add(chain, A);
        fi;
      od;
    od;
  od;
  Print("groups ", nGroups, " constant-cycles ", nConst, " nonconstant ",
        nNonconst, "\nconstant ids ", constIds, "\n");
  # Hypothesis "nonconstant" must bite: constant towers below 1024 must be seen.
  if not ([8,3] in constIds and [6,1] in constIds and [24,12] in constIds) then
    ScreenFail("harness sanity: constant towers D8/S3/S4 not detected");
  fi;
end;

RunScreen();
ScreenPass();
