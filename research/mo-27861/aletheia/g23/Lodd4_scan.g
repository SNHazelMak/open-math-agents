Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g23/Lodd4_lib.g");
ScreenSelfTest();
SizeScreen([240,10000]);
# Check 1: for every nonabelian P of the given orders with S=Omega_1 Z(P) <= Phi(P):
#  (a) K^V = S (dimension r);  (b) h >= hb >= r - rho_min, where hb = best hyperplane
#  inflation bound;  statistics of rho_min (rho_min = 0 <=> a no-drop certificate exists).
Lodd4Scan := function(p, n, lo, hi)
  local i, P, D, ct, bad, cert, nocert, hlt, faith, distr;
  ct := 0; bad := 0; cert := 0; nocert := []; hlt := 0; faith := 0; distr := [];
  for i in [lo .. hi] do
    P := SmallGroup(p ^ n, i);
    if IsAbelian(P) then continue; fi;
    if not IsSubgroup(FrattiniSubgroup(P), Omega(Centre(P), p, 1)) then continue; fi;
    ct := ct + 1;
    D := Lodd4Data(P);
    if not D.ok then bad := bad + 1; Print("BAD ", [p ^ n, i], " ", [D.d, D.k, D.r, D.rfix, D.h, D.hb, D.rhomin], "\n"); fi;
    if D.h < D.r then hlt := hlt + 1; fi;
    if D.faithful then faith := faith + 1; fi;
    if D.rhomin = 0 then cert := cert + 1; else Add(nocert, i); fi;
    if not IsBound(distr[D.rhomin + 1]) then distr[D.rhomin + 1] := 0; fi;
    distr[D.rhomin + 1] := distr[D.rhomin + 1] + 1;
  od;
  Print("SCAN ", [p, n, lo, hi], " SinPhi=", ct, " bad=", bad, " h<r=", hlt, " faithfulOnK=", faith,
        " certificate=", cert, " rhominDistr=", distr, " noCertIds=", nocert, " time=", Runtime(), "\n");
end;
