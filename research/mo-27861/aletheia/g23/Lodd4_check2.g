Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g23/Lodd4_lib.g");
Read(Concatenation(LODD4_DIR, "/g22/Lpg3_ids.g"));
ScreenSelfTest();
SizeScreen([240,10000]);
# Check 2: for every Q of order 3^6 with Aut(Q) a 3-group (Lpg3 list), and the first
# NS ids of order 3^7, put P = Aut(Q) (computed with AutSucc) and test whether P carries a
# certificate (a coset g Phi(P) != Phi(P) with [K,_{p-1} g]=1), plus h, r, faithfulness.
Lodd4AutCert := function(n, ids)
  local i, Q, P, D, ct, cert;
  ct := 0; cert := 0;
  for i in ids do
    Q := SmallGroup(3 ^ n, i);
    P := AutSucc(Q);
    if not IsPGroup(P) then Print("NOTP ", [3 ^ n, i], "\n"); continue; fi;
    ct := ct + 1;
    D := Lodd4Data(P);
    if D.rhomin = 0 then cert := cert + 1; fi;
    Print("AUT ", [3 ^ n, i], " |P|=3^", LogInt(Size(P), 3), " SinPhi=", D.SinPhi, " d=", D.d, " k=", D.k,
          " r=", D.r, " h=", D.h, " rhomin=", D.rhomin, " faithful=", D.faithful, " ok=", D.ok, "\n");
  od;
  Print("AUTCERT ", 3 ^ n, " tested=", ct, " withCertificate=", cert, " time=", Runtime(), "\n");
end;
Lodd4AutCert(6, First(LPG3_IDS, x -> x[1] = 729)[2]);
Lodd4AutCert(7, First(LPG3_IDS, x -> x[1] = 2187)[2]{[1 .. 60]});
Print("COMPLETE\n");
QUIT_GAP(0);
