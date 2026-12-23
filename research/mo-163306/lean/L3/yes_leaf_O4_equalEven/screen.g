SizeScreen([4000, 24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O4/strict.g");;

O4InvCheap := function(G)
  local Z, D;
  Z := Centre(G);
  D := DerivedSubgroup(G);
  return [Size(G), AbelianInvariants(G), AbelianInvariants(Z), List(LowerCentralSeries(G), Size),
          List(DerivedSeries(G), Size), Exponent(G), RankPGroup(G), AbelianInvariants(D),
          AbelianInvariants(FrattiniSubgroup(G)), List(UpperCentralSeries(G), Size),
          Size(Omega(G, 2, 1)), Size(Agemo(G, 2, 1)), AbelianInvariants(Centralizer(G, D))];
end;

O4Diff := function(P)
  local mk, M, N, a, b, i;
  mk := O4Mark(P);
  M := mk[2]; N := mk[3];
  a := O4InvCheap(M); b := O4InvCheap(N);
  Print("|P| ", Size(P), " abP ", AbelianInvariants(P), " classP ", NilpotencyClassOfGroup(P),
        " dP ", Length(AbelianInvariants(P)), " |P'| ", Size(DerivedSubgroup(P)), "\n");
  Print("M ", a, "\n");
  Print("N ", b, "\n");
  for i in [1..Length(a)] do
    if a[i] <> b[i] then Print("diff ", i, "\n"); fi;
  od;
  Print("OmM ", a[11], " OmN ", b[11], " killed2 M ", Number(AsList(M), x -> Order(x) <= 2),
        " N ", Number(AsList(N), x -> Order(x) <= 2), "\n");
  return a[11] = b[11];
end;

Print("BASE\n");
O4Diff(O4Plane([1,13,6,0,0,17,24,49,5,16,0,36], [0,0,0,0,0,0,0,0,0,0,0,3,0]));

# Vary the central squares of x and y, and the square of e (row[12]).
O4Scan := function()
  local tw, row, masks, m, P, eq;
  masks := [0, 1, 2, 3];
  for m in masks do
    tw := [0,0,0,0,0,0,0,0,0,0,0,m,0];
    P := O4Plane([1,13,6,0,0,17,24,49,5,16,0,36], tw);
    if not IsInternallyConsistent(Pcgs(P)) then Print("bad twist ", m, "\n"); continue; fi;
    Print("twist12=", m, " ");
    eq := O4Diff(P);
  od;
end;
O4Scan();
QUIT;
