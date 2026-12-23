Lpc4Root := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia";
Read(Concatenation(Lpc4Root, "/screenlib.g"));
ScreenSelfTest();

ProbeRank := function(G)
  local p, Phi, Z, S, W, Ms, d, r, s, a, ts;
  p := PrimePGroup(G);
  Phi := FrattiniSubgroup(G);
  Z := Centre(G);
  S := Omega(Z, p, 1);
  W := ClosureGroup(S, Phi);
  d := LogInt(Index(G, Phi), p);
  r := LogInt(Size(S), p);
  s := LogInt(Index(W, Phi), p);
  Ms := List(ConjugacyClassesSubgroups(
    LatticeByCyclicExtension(G, IsElementaryAbelian)), Representative);
  a := Maximum(List(Ms, Size));
  Ms := Filtered(Ms, M -> Size(M) = a);
  a := LogInt(a, p);
  ts := List(Ms, M -> LogInt(Index(ClosureGroup(M, Phi), Phi), p));
  return rec(d := d, r := r, s := s, a := a, tmax := Maximum(ts),
    drop := ForAll(ts, t -> t <= s) and a > (d-s)*r,
    cl := NilpotencyClassOfGroup(G));
end;

for i in [28001..28500] do
  G := SmallGroup(256, i);
  R := ProbeRank(G);
  if R.drop then Print("DROP ", [256,i], " ", R, "\n"); fi;
od;
Print("PROBE DONE\n");
QUIT_GAP(0);
