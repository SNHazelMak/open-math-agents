# Lnd3a revision recheck. Confirms the two check-5 exceptions are direct
# (the twisted section need not centralize), and re-runs the author's
# assertions on those covers plus the missing-centre negative control.
src := StringFile("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lnd3a_check1.g");;
Read(InputTextString(src{[1..PositionSublist(src,"bases2 :=")-1]}));

CentralSection := function(P)
  local pi, N, Q, U, xs, choices, ys, h;
  pi := Projection(P); N := Kernel(pi); Q := Range(pi); U := Centralizer(P, N);
  xs := SmallGeneratingSet(Q);
  choices := List(xs, x -> Filtered(Elements(U), y -> Image(pi, y) = x));
  for ys in Cartesian(choices) do
    h := GroupHomomorphismByImages(Q, P, xs, ys);
    if h <> fail and ForAll(xs, x -> Image(pi, Image(h, x)) = x) and
       IsSubgroup(U, Image(h)) then
      return h;
    fi;
  od;
  return fail;
end;;

Check3Group := function(Q)
  local N, A, I, actions, a, H, P, s, D, c, seen, movers, K, R, q, inner;
  N := SmallGroup(27, 3);
  A := AutomorphismGroup(N);
  I := InnerAutomorphismsAutomorphismGroup(A);
  D := DerivedSubgroup(Q);
  actions := Filtered(AllHomomorphismClasses(Q, A),
    a -> IsSubgroup(Kernel(a), D) and Size(Image(a)) > 1);
  seen := 0; movers := 0;
  for a in actions do
    if Image(a) <> I then continue; fi;
    H := ForAll(GeneratorsOfGroup(Image(a)),
      b -> ForAll(GeneratorsOfGroup(Centre(N)), z -> Image(b, z) = z));
    if not H then Error("expected H"); fi;
    stats := rec();
    TestCover(Q, N, a, H, false);
    Print("inner test ", IdGroup(Q), " ", stats, "\n");
    if not IsBound(stats.out1OK) or not IsBound(stats.crit3ok)
       or not IsBound(stats.gamma3fixedOK) or not IsBound(stats.ZRinFplusOK) then
      Error("author test did not complete");
    fi;
    if IsBound(stats.outputFequalsN) then Error("twisted section unexpectedly centralizing"); fi;
    seen := seen + 1;
    movers := movers + 1;
    P := SemidirectProduct(Q, a, N);
    s := CentralSection(P);
    if s = fail then Error("no central section"); fi;
    c := Image(s); K := Kernel(Projection(P));
    if Size(c) <> 81 or Size(Intersection(c, K)) <> 1
       or Size(CommutatorSubgroup(c, K)) <> 1
       or Size(ClosureGroup(c, K)) <> 2187 then
      Error("directness invariants failed");
    fi;
    R := Stabilizer(AutomorphismGroup(P), AsSet(K), OnSets);
    for q in GeneratorsOfGroup(c) do
      R := Stabilizer(R, AsSet(RightCoset(K, q)), OnSets);
    od;
    if Size(R) <> 3888 then Error("unexpected |R|"); fi;
    for q in GeneratorsOfGroup(c) do
      inner := InnerAutomorphism(P, q ^ -1);
      if not ForAll(GeneratorsOfGroup(R), r -> inner * r = r * inner) then
        Error("successor section is not centralizing");
      fi;
    od;
    Print("DIRECT via alternate section |Q|=", Size(Q),
      " |image|=", Size(c), " |image cap N|=", Size(Intersection(c, K)),
      " |[image,N]|=", Size(CommutatorSubgroup(c, K)),
      " |<image,N>|=", Size(ClosureGroup(c, K)), " |R|=", Size(R),
      " twisted section noncentral; successor centralizing section OK\n");
  od;
  Print("Q=", IdGroup(Q), " actions=", Length(actions),
    " full inner=", seen, " twisted noncentral=", movers, "\n");
  if seen <> 1 or movers <> 1 then Error("missing mover control"); fi;
end;;

for i in [7, 8] do Check3Group(SmallGroup(81, i)); od;
stats := rec();
RunBase(SmallGroup(32, 6), [SmallGroup(8, 2)], true);
if not IsBound(stats.nonH_gamma3moved) or stats.nonH_gamma3moved <> 1 then
  Error("negative control missing");
fi;
Print("NEGCTRL OK nonH_gamma3moved=", stats.nonH_gamma3moved, " ", stats, "\n");
Print("REV RECHECK DONE\n");
QUIT_GAP(0);
