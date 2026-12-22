Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

RequireNondirect := false;

AsPerm := function(G)
  return Image(IsomorphismPermGroup(G));
end;

CycleFromHere := function(G, maxSteps)
  local chain, H, step, j;
  chain := [G];
  for step in [1..maxSteps] do
    H := AutSucc(chain[Length(chain)]);
    for j in [1..Length(chain)] do
      if Size(H) = Size(chain[j]) and IsomorphismGroups(H, chain[j]) <> fail then
        if j = 1 then
          return Length(chain) + 1 - j;
        fi;
        return fail;
      fi;
    od;
    Add(chain, H);
  od;
  return fail;
end;

D8 := SmallGroup(8,3);
Q8 := SmallGroup(8,4);
C2 := AsPerm(CyclicGroup(2));
dD := Length(MinimalGeneratingSet(D8));
dQ := Length(MinimalGeneratingSet(Q8));
ND := WreathProduct(AsPerm(D8), C2);
NQ := WreathProduct(AsPerm(Q8), C2);

if dD <> 2 or dQ <> 2 then
  ScreenFail("rank-two D8/Q8 base");
fi;

p := 2;
predictedN := p^(2*dD*dD-dD+1);
if predictedN <> 128 or Size(ND) <> predictedN or Size(NQ) <> predictedN then
  ScreenFail("boundary N_p bound");
fi;
if IdGroup(ND) <> [128,928] or IdGroup(NQ) <> [128,937] then
  ScreenFail("D8/Q8 wreath controls");
fi;

K := DirectProduct(SmallGroup(12,3), SmallGroup(6,1));
PD := DirectProduct(ND, D8);
PQ := DirectProduct(NQ, Q8);
GD := DirectProduct(K, ND);
GQ := DirectProduct(K, NQ);
if Size(K) <> 72 then
  ScreenFail("boundary K order");
fi;
if Size(PD) <> 1024 or Size(PQ) <> 1024 then
  ScreenFail("boundary P order");
fi;
if Size(GD) <> 9216 or Size(GQ) <> 9216 then
  ScreenFail("boundary member order");
fi;
if Size(GD) >= 18432 or Size(GQ) >= 18432 then
  ScreenFail("strict below-18432 classification");
fi;

directD8Period := CycleFromHere(D8, 2);
directQ8Period := CycleFromHere(Q8, 4);
if directD8Period <> 1 or directQ8Period <> fail then
  ScreenFail("periodic-control towers");
fi;
if not RequireNondirect and Size(D8) < 9216 then
  ScreenFail("omitted nondirect hypothesis: D8 fixed tower");
fi;

for n in [1..24] do
  for k in [1..NumberSmallGroups(n)] do
    G := SmallGroup(n,k);
    period := CycleFromHere(G, 3);
    if period <> fail and period > 1 and Size(G) < 9216 then
      ScreenFail(Concatenation("nondirect periodic counterexample ", String([n,k])));
    fi;
  od;
od;

ScreenPass();
