Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();

Twists := [[2], [4], [2, 2], [8]];
IsPow2 := n -> IsInt(LogInt(n, 2)) and 2^LogInt(n, 2) = n;

HomSize := function(tw, Z)
  return Product(List(tw, m -> Number(Elements(Z), z -> IsOne(z^m))));
end;

for n in [2, 4, 8, 16, 32, 64, 128] do
  for tw in Twists do
    leq := 0;
    eq := 0;
    shrink := 0;
    twoaut := 0;
    Print("ORDER ", n, " TWIST ", tw, "\n");
    for i in [1..NumberSmallGroups(n)] do
      P := SmallGroup(n, i);
      a := Size(AutomorphismGroup(P));
      h := HomSize(tw, Centre(P));
      f := h * a;
      if IsPow2(a) then twoaut := twoaut + 1; fi;
      if f < n then
        shrink := shrink + 1;
        Print("SHRINK ", i, " cyc=", IsCyclic(P), " ab=", IsAbelian(P),
              " Z=", AbelianInvariants(Centre(P)), " Aut=", a, " Hom=", h, " F=", f, "\n");
      elif f = n then
        eq := eq + 1;
        Print("EQUAL ", i, " cyc=", IsCyclic(P), " ab=", IsAbelian(P),
              " Z=", AbelianInvariants(Centre(P)), " Aut=", a, " Hom=", h, " F=", f, "\n");
      fi;
      leq := leq + 1;
    od;
    Print("SUMMARY ", [n, tw, NumberSmallGroups(n), twoaut, shrink, eq], "\n");
  od;
od;
QUIT_GAP(0);
