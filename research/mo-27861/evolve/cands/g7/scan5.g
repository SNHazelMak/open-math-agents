OUT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g7/scan5.out";
PrintTo(OUT, "");
W := function(s) AppendTo(OUT, s, "\n"); end;
Best := [];
Note := function(name, g, a, b)
  local r;
  r := b / g;
  if r < 1 then r := 1 / r; fi;
  Add(Best, [r, name, g, a, b]);
  if b * 20 >= g * 19 and g * 20 >= b * 19 then
    W(Concatenation("HIT ", name, " |G|=", String(g), " |A|=", String(a), " |A2|=", String(b)));
  fi;
end;
Try := function(name, G0, lim)
  local G, A, s, B, t;
  G := Image(IsomorphismPermGroup(G0));
  A := AutomorphismGroup(G);
  s := Size(A);
  if s > lim then
    W(Concatenation("BIG ", name, " |G|=", String(Size(G)), " |A|=", String(s)));
    return;
  fi;
  B := Image(IsomorphismPermGroup(A));
  t := Size(AutomorphismGroup(B));
  Note(name, Size(G), s, t);
end;
for k in [3 .. 8] do
  Try(Concatenation("A4C", String(2^k)), DirectProduct(AlternatingGroup(4), CyclicGroup(2^k)), 80000);
  Try(Concatenation("SLC", String(2^k)), DirectProduct(SL(2, 3), CyclicGroup(2^k)), 80000);
  Try(Concatenation("D10C", String(2^k)), DirectProduct(DihedralGroup(10), CyclicGroup(2^k)), 80000);
od;
for k in [2 .. 5] do
  Try(Concatenation("S4C3e", String(k)), DirectProduct(SymmetricGroup(4), CyclicGroup(3^k)), 80000);
  Try(Concatenation("F56C3e", String(k)), DirectProduct(SmallGroup(56, 11), CyclicGroup(3^k)), 80000);
od;
for p in [5, 7, 11, 13] do
  Try(Concatenation("D", String(2*p), "C", String(p)), DirectProduct(DihedralGroup(2*p), CyclicGroup(p)), 80000);
  Try(Concatenation("D", String(2*p), "C", String(p^2)), DirectProduct(DihedralGroup(2*p), CyclicGroup(p^2)), 80000);
od;
W("PHASE1");
Sort(Best);
for x in Best{[1 .. Minimum(12, Length(Best))]} do
  W(Concatenation("TOP ", x[2], " ratio ", String(x[1]), " ", String(x[3]), " ", String(x[4]), " ", String(x[5])));
od;
W("DONE");
QUIT;
