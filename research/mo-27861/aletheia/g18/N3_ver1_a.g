Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g18/N3_ver1_lib.g");
# controls
P := SmallGroup(8,3); AP := AutomorphismGroup(P);
V := VRelAut(P, TrivialSubgroup(P), AP);
if Size(V) <> 1 then Error("control1"); fi;
yb := VBuildY(P, TrivialSubgroup(P), V);
if IdGroup(yb.Y) <> [8,3] then Error("control2"); fi;
P := SmallGroup(32,27); AP := AutomorphismGroup(P);
N := First(NormalSubgroups(P), U -> Index(P,U) = 8 and IdGroup(P/U) = [8,3]);
V := VRelAut(P, N, AP);
cnt := Number(AsList(AP), a -> ForAll(GeneratorsOfGroup(P), x -> x^-1 * Image(a, x) in N));
Print("control |V| = ", Size(V), " brute = ", cnt, "\n");
if cnt <> Size(V) then Error("control3"); fi;
# cross-check one screener record: P=(32,6) over D8
P := SmallGroup(32,6); AP := AutomorphismGroup(P);
for N in Filtered(NormalSubgroups(P), U -> Index(P,U) = 8 and IdGroup(P/U) = [8,3]) do
  V := VRelAut(P, N, AP);
  if IsPGroup(V) then
    yb := VBuildY(P, N, V);
    Print("(32,6): Y=", IdGroup(yb.Y), " shift=", VShiftData(P, N, V, 2), " b=", VRank(Intersection(yb.VY, Centre(yb.Y)), 2), "\n");
  fi;
od;
VFamily(16, [1..14], 8, 2, 2048, 600000);
VFamily(32, [1..51], 8, 2, 2048, 900000);
VFamily(81, [1..15], 27, 3, 6561, 300000);
Print("N3 VER1 RUN A DONE\n");
QUIT_GAP(0);
