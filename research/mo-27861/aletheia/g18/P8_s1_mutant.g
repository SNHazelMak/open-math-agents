Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

P8RequireNonconstant := false;

SameGroup := function(G,H)
  return IsomorphismGroups(G,H) <> fail;
end;

P8AcceptsCycle := function(cycle)
  local i, nonconstant;
  if Length(cycle) = 0 then
    ScreenFail("empty cycle");
  fi;
  nonconstant := false;
  for i in [2..Length(cycle)] do
    if not SameGroup(cycle[1],cycle[i]) then
      nonconstant := true;
      break;
    fi;
  od;
  if P8RequireNonconstant and not nonconstant then
    return true;
  fi;
  return Minimum(List(cycle,Size)) >= 4096;
end;

CheckAutOrbit := function(G,steps,wantCycle)
  local orbit, current, successor, i, j, cycle, answer;
  orbit := [G];
  for i in [1..steps] do
    current := orbit[Length(orbit)];
    successor := AutSucc(current);
    if not IsPGroup(successor) or PrimePGroup(successor) <> 2 then
      if wantCycle then
        ScreenFail("expected cycle but orbit left 2-groups");
      fi;
      return 0;
    fi;
    for j in [1..Length(orbit)] do
      if SameGroup(successor,orbit[j]) then
        cycle := orbit{[j..Length(orbit)]};
        if not P8AcceptsCycle(cycle) then
          ScreenFail("P8 bound violated by computed periodic orbit");
        fi;
        return Length(cycle);
      fi;
    od;
    Add(orbit,successor);
    if Size(successor) > 2^24 then
      return -2;
    fi;
  od;
  if wantCycle then
    ScreenFail("expected cycle was not found");
  fi;
  return -1;
end;

testedCycles := 0;
testedExits := 0;
for order in [2,4,8,16] do
  for G in AllSmallGroups(order) do
    if IdGroupsAvailable(order) and order = 8 and IdGroup(G) = [8,3] then
      if CheckAutOrbit(G,4,true) <> 1 then
        ScreenFail("D8 did not give the computed constant cycle");
      fi;
      testedCycles := testedCycles + 1;
    else
      answer := CheckAutOrbit(G,6,false);
      if answer = 0 then
        testedExits := testedExits + 1;
      fi;
    fi;
  od;
od;

for factors in [[1,2048],[2,1024],[4,512],[16,128],[32,64],[8,256]] do
  G := DirectProduct(CyclicGroup(factors[1]),CyclicGroup(factors[2]));
  if Size(G) <> 2048 then
    ScreenFail("bad direct-product order");
  fi;
  answer := CheckAutOrbit(G,5,false);
  if answer = 0 then
    testedExits := testedExits + 1;
  fi;
od;

if testedCycles <> 1 or testedExits < 20 then
  ScreenFail("insufficient concrete coverage");
fi;

ScreenPass();
