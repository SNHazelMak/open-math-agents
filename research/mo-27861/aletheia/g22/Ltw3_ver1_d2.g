IDX := 2;; MAXKY := 6000;;
Read("Ltw3_ver1_lib.g");
KI := KS[IDX];;
K := KI[2];; inv := KI[3];;
if not CheckComplete(K) then Print("FAIL K not complete\n"); QUIT_GAP(1); fi;
Print("K=",KI[1]," |K|=",Size(K)," ab=",AbelianInvariants(K),"\n");
nweak := 0;; nstrict := 0;; nstrictNon2 := 0;; skipped := 0;; ties := [];;
for ord in [2,4,8,16,32] do
  for i in [1..NrSmallGroups(ord)] do
    P := SmallGroup(ord,i);
    if ord = 32 and not IsPGroup(AutomorphismGroup(P)) then continue; fi;
    if ord = 32 and Size(AutomorphismGroup(P))*HomOrder(inv,Centre(P)) > 256 then skipped := skipped+1; continue; fi;
    Y := Succ(K, inv, P);
    a := Rank2(P); b := Rank2(Y);
    nweak := nweak+1;
    if b < a then Print("FAIL weak growth P=",IdGroup(P),"\n"); QUIT_GAP(1); fi;
    if b = a then Add(ties, IdGroup(P)); fi;
    if not IsAbelian(P) and IsPGroup(Y) and not IsAbelian(Y) then
      if Size(K)*Size(Y) > MAXKY then skipped := skipped+1; continue; fi;
      Y2 := Succ(K, inv, Y);
      c := Rank2(Y2);
      nstrict := nstrict+1;
      if not IsPGroup(Y2) then nstrictNon2 := nstrictNon2+1; fi;
      Print("  P=",IdGroup(P)," |Y|=",Size(Y)," |Y2|=",Size(Y2)," 2grp=",IsPGroup(Y2)," ranks ",a,",",b,",",c,"\n");
      if c < b+1 then Print("FAIL strict P=",IdGroup(P),"\n"); QUIT_GAP(1); fi;
    fi;
  od;
  Print("through ",ord," weak=",nweak," strict=",nstrict," non2=",nstrictNon2," skipped=",skipped," ties=",ties,"\n");
od;
Print("DONE OK\n");
