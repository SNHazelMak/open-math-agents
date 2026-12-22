Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# Independent screen for claim A1 (variant: claim as stated, nonconstant towers only).
# Harness: iterate G -> Aut(G) (via trusted AutSucc) from many small starting groups,
# detect periodic segments G_m ~ G_{j+1}, and test the claimed constraints on every
# periodic tower found whose members all have order <= CAP (so every detected tower lies below 1024).
CAP := 1023;; MAXSTEPS := 8;;
SameGrp := function(A, B)
  if Size(A) <> Size(B) then return false; fi;
  if IdGroupsAvailable(Size(A)) then return IdGroup(A) = IdGroup(B); fi;
  return IsomorphismGroups(A, B) <> fail;
end;;
# returns fail, or the list of members of a periodic segment found along the chain
FindCycle := function(G)
  local chain, H, j, m;
  chain := [G];
  for j in [1..MAXSTEPS] do
    H := AutSucc(chain[Length(chain)]);
    if Size(H) > CAP then return fail; fi;
    for m in [1..Length(chain)] do
      if SameGrp(H, chain[m]) then return chain{[m..Length(chain)]}; fi;
    od;
    Add(chain, H);
  od;
  return fail;
end;;
IsPrimePow := function(n, p) return n = 1 or Set(Factors(n)) = [p]; end;;
starts := [];;
for n in [1..6] do Append(starts, AllSmallGroups(2^n)); od;
for n in [1..4] do Append(starts, AllSmallGroups(3^n)); od;
for n in [2..72] do
  if not IsPrimePowerInt(n) then Append(starts, AllSmallGroups(n)); fi;
od;
# targeted 2-groups of order 128/256 including the C4-type family members
Append(starts, [SmallGroup(64,31), SmallGroup(64,196), SmallGroup(128,1), SmallGroup(128,2328)]);
Append(starts, List([1..60], i -> SmallGroup(128, 1 + ((37*i) mod 2328))));
Print("starting groups: ", Length(starts), "\n");
nCyc := 0;; nConst := 0;;
for G in starts do
  cyc := FindCycle(G);
  if cyc <> fail then
    nCyc := nCyc + 1;
    if Length(cyc) = 1 then nConst := nConst + 1; fi;
    # a periodic tower is in scope if it is nonconstant, or (mutant) any periodic tower
    inScope := Length(cyc) > 1 or false;
    if inScope then
      ords := List(cyc, Size);
      if ForAll(ords, o -> IsPrimePow(o, 2)) and Minimum(ords) < 1024 then
        ScreenFail(Concatenation("2-group periodic tower with member order < 1024 from ", String(IdGroup(G)), " orders ", String(ords)));
      fi;
      if Minimum(ords) < 1024 then
        ScreenFail(Concatenation("periodic tower member of order < 1024 from ", String(IdGroup(G)), " orders ", String(ords)));
      fi;
      for o in ords do
        if o < 18432 and not (IsPrimePow(o, 2) or IsPrimePow(o, 3)) then
          ScreenFail(Concatenation("member of order ", String(o), " < 18432 not a 2- or 3-group"));
        fi;
      od;
    fi;
  fi;
od;
Print("periodic segments found: ", nCyc, " (constant: ", nConst, ")\n");
# hypotheses must bite: the scan must actually encounter periodic (constant) towers
if nConst = 0 then ScreenFail("harness found no periodic towers at all; scan too weak"); fi;
ScreenPass();
