Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

Iso := function(G,H)
  return Size(G) = Size(H) and IsomorphismGroups(G,H) <> fail;
end;

CheckMutant := function(G)
  local A,A2;
  A := AutSucc(G);
  A2 := AutSucc(A);
  if Iso(A2,G) and Iso(A,G) then
    ScreenFail(Concatenation("mutant rejected at order ",String(Size(G)),
                            " id ",String(SafeId(G))));
  fi;
end;

CheckRange := function()
  local n,groups,G,checked;
  checked := 0;
  for n in [1..63] do
    groups := AllSmallGroups(n);
    for G in groups do
      CheckMutant(G);
      checked := checked + 1;
    od;
  od;
  Print("checked all ",checked," groups of orders 1..63\n");
end;

CheckRange();

ScreenFail("mutant survived the test range");
