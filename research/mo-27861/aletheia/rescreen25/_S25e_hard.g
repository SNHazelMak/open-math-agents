Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
# Time Aut+AutSucc+Centre on high-rank nonabelian groups.
Scan := function(n, dmin)
  local i, G, t, AG, A, nr, slow, phi;
  nr := NrSmallGroups(n);
  Print("SCAN ", n, " d>=", dmin, " nr=", nr, "\n");
  slow := 0;
  for i in [1..nr] do
    G := SmallGroup(n, i);
    if IsAbelian(G) then continue; fi;
    if not IsElementaryAbelian(Center(G)) then continue; fi;
    phi := Size(G) / Size(FrattiniSubgroup(G));
    if phi < dmin then continue; fi;
    t := Runtime();
    AG := AutomorphismGroup(G);
    A := AutSucc(G);
    if Size(A) <> Size(AG) then Print("MISMATCH ", n, " ", i, "\n"); fi;
    Print("  id ", i, " dlog ", LogInt(phi, PrimePGroup(G)), " |Aut| ", Size(AG), " |ZA| ", Size(Center(AG)), " ms ", Runtime()-t, "\n");
    slow := slow + 1;
  od;
  Print("  count ", slow, "\n");
end;
Scan(128, 2^4);
Scan(729, 3^3);
Scan(625, 5^2);
QUIT_GAP(0);
