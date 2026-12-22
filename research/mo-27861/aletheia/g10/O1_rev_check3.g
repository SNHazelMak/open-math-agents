# O1_rev_check3.g  (GAP 4.16.1)
# Pruning power of the local necessary conditions on the certified Aut-graph data
# (search/edges_le511.txt: every non-cyclic G of order <= 511 with Z(G) <> 1 whose Aut has
# order <= 2000 and is identifiable; line = n i nA iA zAut).
#   T1(G): |Aut G / F(Aut G)| = |G / F(G)|      (<=> Aut G = Inn G * F(Aut G); implies Out G nilpotent)
#   T2(G): G^oo cap Z(G) = 1
#   S(G) : radical-index equality |Aut G / R(Aut G)| = |G / R(G)|
#          (implies Out G soluble, but is strictly stronger: S6 x C2 has soluble Out and fails S)
# A member of any cycle (any period, including fixed points) satisfies T1, T2 and S, and so does
# its image Aut G.  We count survivors and list the non-fixed survivors of the 2-step test.
INFILE  := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/search/edges_le511.txt";
OUT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/O1_rev_check3.out";
PrintTo(OUT, "GAP ", GAPInfo.Version, "\n");
f := InputTextFile(INFILE);
EDG := [];
while true do
  l := ReadLine(f);
  if l = fail then break; fi;
  if Length(Chomp(l)) = 0 or l[1] = '#' then continue; fi;
  v := List(SplitString(Chomp(l), " "), Int);
  Add(EDG, v);
od;
CloseStream(f);
AppendTo(OUT, "nodes=", Length(EDG), "\n");

cacheF := NewDictionary([1, 1], true);
FI := function(n, i)
  local G, r;
  if KnowsDictionary(cacheF, [n, i]) then return LookupDictionary(cacheF, [n, i]); fi;
  G := SmallGroup(n, i);
  r := [Index(G, FittingSubgroup(G)), Index(G, RadicalGroup(G)),
        IsTrivial(Intersection(PerfectResiduum(G), Centre(G)))];
  AddDictionary(cacheF, [n, i], r);
  return r;
end;

pass := NewDictionary([1, 1], true);
c1 := 0; c2 := 0; cS := 0; c12 := 0; fixed := 0; fixedpass := 0;
for v in EDG do
  a := FI(v[1], v[2]); b := FI(v[3], v[4]);
  t1 := a[1] = b[1]; t2 := a[3]; s := a[2] = b[2];
  if t1 then c1 := c1 + 1; fi;
  if t2 then c2 := c2 + 1; fi;
  if s then cS := cS + 1; fi;
  if t1 and t2 then c12 := c12 + 1; fi;
  if v[1] = v[3] and v[2] = v[4] then
    fixed := fixed + 1;
    if t1 and t2 and s then fixedpass := fixedpass + 1; fi;
  fi;
  AddDictionary(pass, [v[1], v[2]], t1 and t2 and s);
od;
AppendTo(OUT, "T1 pass=", c1, "  T2 pass=", c2, "  S(radical) pass=", cS, "  T1&T2 pass=", c12, "\n");
AppendTo(OUT, "fixed points in data=", fixed, " of which pass all tests=", fixedpass, "\n");

# 2-step test: G passes, Aut G is again a node (non-cyclic, Z <> 1, identified) and passes.
surv := [];
for v in EDG do
  if LookupDictionary(pass, [v[1], v[2]]) = true and KnowsDictionary(pass, [v[3], v[4]])
     and LookupDictionary(pass, [v[3], v[4]]) = true then
    Add(surv, v);
  fi;
od;
AppendTo(OUT, "2-step survivors (G and Aut G both nodes passing T1,T2,S)=", Length(surv), "\n");
for v in surv do
  AppendTo(OUT, "  ", v{[1, 2]}, " -> ", v{[3, 4]}, "\n");
od;
AppendTo(OUT, "DONE\n");
QUIT;
