# Trusted screen library for mo-27861 (written by the orchestrator, not by generators).
# Every screen must:  Read("<path>/screenlib.g");  ScreenSelfTest();  before its own tests.
# AutSucc(G) returns an actual group isomorphic to Aut(G) (never the input group).

LoadPackage("autpgrp");

AutSucc := function(G)
  local A, iso;
  if IsPGroup(G) and IsPcGroup(G) then
    A := AutomorphismGroup(G);
  else
    A := AutomorphismGroup(G);
  fi;
  if IsSolvableGroup(A) then
    iso := IsomorphismPcGroup(A);
  else
    iso := IsomorphismPermGroup(A);
  fi;
  return Image(iso);
end;

SafeId := function(G)
  if IdGroupsAvailable(Size(G)) then return IdGroup(G); fi;
  return fail;
end;

ScreenFail := function(reason)
  Print("SCREEN FAIL ", reason, "\n");
  QUIT_GAP(0);
end;

ScreenPass := function()
  Print("SCREEN PASS\n");
  QUIT_GAP(0);
end;

# Known-answer controls: if any of these fail, AutSucc / IdGroup are broken and
# the screen is invalid.
ScreenSelfTest := function()
  local A, B;
  # D8 is complete-like: Aut(D8) = D8.
  if SafeId(AutSucc(SmallGroup(8,3))) <> [8,3] then ScreenFail("SELFTEST D8"); fi;
  # Aut(C2^2) = S3, Aut(S3) = S3.
  if SafeId(AutSucc(SmallGroup(4,2))) <> [6,1] then ScreenFail("SELFTEST C2^2"); fi;
  # Aut(Q8) = S4 (order 24, id 12).
  if SafeId(AutSucc(SmallGroup(8,4))) <> [24,12] then ScreenFail("SELFTEST Q8"); fi;
  # C4-type family member P_4 = SmallGroup(64,31): Aut is SmallGroup(64,196), NOT itself.
  A := AutSucc(SmallGroup(64,31));
  if SafeId(A) <> [64,196] then ScreenFail("SELFTEST P4"); fi;
  if SafeId(A) = [64,31] then ScreenFail("SELFTEST P4 self-compare"); fi;
  # Aut(C8) = C2^2, Aut(C2^2) = S3: a two-step tower.
  B := AutSucc(AutSucc(CyclicGroup(8)));
  if SafeId(B) <> [6,1] then ScreenFail("SELFTEST C8 tower"); fi;
  Print("SELFTEST OK\n");
end;
