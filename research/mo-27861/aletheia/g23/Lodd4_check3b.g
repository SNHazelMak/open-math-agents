Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g23/Lodd4_lib.g");
Read(Concatenation(LODD4_DIR, "/g22/Lpg3_ids.g"));
ScreenSelfTest();
SizeScreen([240,10000]);
# Check 3: the explicit subgroup <I_M, D> of the proof (case t = 0): for groups of order
# 3^6, 3^7 (Lpg3 p-group-Aut lists, 3^7 first 40 with 3-group Aut) and all nonabelian 5^5 with S <= Phi
# having a maximum M <= Phi: verify <I_M,D> elementary abelian of dimension a - r + h,
# D fixes Phi pointwise, and a - r + h >= a - rho_min.  Also compare with p-rank of Aut P
# for the 3^6 list.
Lodd4C3 := function(G, wantAut)
  local C, aA;
  C := Lodd4Construct(G);
  if wantAut then aA := LogInt(Size(Lodd4MaxElAb(AutSucc(G))[1]), PrimePGroup(G)); else aA := -1; fi;
  if C.constructed then
    if not C.ok then Print("BAD ", IdGroup(G), "\n"); fi;
    Print("T0 ", IdGroup(G), " a=", C.a, " r=", C.data.r, " h=", C.data.h, " rhomin=", C.data.rhomin,
          " dim<IM,D>=", C.dimB, " aAut=", aA, " ok=", C.ok, "\n");
    return 1;
  else
    Print("T", C.t, " ", IdGroup(G), " a=", C.a, " aAut=", aA, "\n");
    return 0;
  fi;
end;
ct := 0;
for i in First(LPG3_IDS, x -> x[1] = 729)[2] do ct := ct + Lodd4C3(SmallGroup(729, i), false); od;
Print("T0COUNT 729 ", ct, "\n");
ct := 0;
for i in [ 18, 24, 28, 30, 32, 46, 47, 48, 49, 50, 51, 55, 56, 57, 61, 62, 63, 68, 70, 72, 74, 75, 77, 89, 119, 163, 164, 165, 167, 169, 170, 171, 172, 176, 186, 198, 215, 219, 223, 227 ] do ct := ct + Lodd4C3(SmallGroup(2187, i), false); od;
Print("T0COUNT 2187(first40 pAut ids from check2b) ", ct, "\n");
ct := 0;
for i in [1 .. NrSmallGroups(3125)] do
  G := SmallGroup(3125, i);
  if IsAbelian(G) or not IsSubgroup(FrattiniSubgroup(G), Omega(Centre(G), 5, 1)) then continue; fi;
  ct := ct + Lodd4C3(G, false);
od;
Print("T0COUNT 3125 ", ct, "\n");
Print("COMPLETE time=", Runtime(), "\n");
QUIT_GAP(0);


