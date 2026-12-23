U2cnt := 0;
# U2 local checks driver.  Before Read-ing, set U2_Q (list of [order,id]) and U2_ORDERS, U2_MAXT.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g19/U2_lib.g");

U2SelfTest := function()
  local Q, AutQ, Inn, Autc, P, N, pi, r;
  Q := SmallGroup(8,3); AutQ := AutomorphismGroup(Q);
  Inn := U2Inn(Q, AutQ); Autc := U2Autc(Q, AutQ);
  # identity cover: T_Q(Q) = Q
  pi := IdentityMapping(Q);
  r := U2LocalTest(Q, AutQ, Inn, Autc, Q, TrivialSubgroup(Q), pi, 1024);
  if r.sizeT <> 8 then Print("SELFTEST FAIL identity\n"); QUIT_GAP(1); fi;
  # direct cover D8 x C2: T = D8 x Hom(C2^2,C2) = order 32, direct
  P := DirectProduct(Q, CyclicGroup(2));
  N := Image(Embedding(P,2));
  pi := Projection(P,1);
  r := U2LocalTest(Q, AutQ, Inn, Autc, P, N, pi, 1024);
  if r.sizeT <> 32 or r.directT <> true or r.directP <> true then
    Print("SELFTEST FAIL direct ", r, "\n"); QUIT_GAP(1); fi;
  Print("SELFTEST OK\n");
end;

U2Run := function(Qid, orders, maxT)
  local Q, AutQ, Inn, Autc, n, cov, c, r, tot, bad, stat;
  Q := SmallGroup(Qid[1], Qid[2]);
  AutQ := AutomorphismGroup(Q);
  Inn := U2Inn(Q, AutQ); Autc := U2Autc(Q, AutQ);
  Print("Q = ", Qid, " |Aut Q| = ", Size(AutQ), " |Inn| = ", Size(Inn),
        " |Aut_c| = ", Size(Autc), " |Inn.Aut_c| = ", Size(ClosureGroup(Inn, Autc)), "\n");
  for n in orders do
    cov := U2Covers(Q, n);
    stat := rec(covers := Length(cov), orderFail := 0, A1fail := 0, A1liftFail := 0,
                A2fail := 0, A2skip := 0, monoFail := 0, liftPfalse := 0, autcPfalse := 0,
                centralN := 0, centralNnotDirectT := 0, directP := 0, directPnotDirectT := 0,
                nondirectP := 0, nondirectPnondirectT := 0, maxSizeT := 0);
    U2cnt := 0;
    for c in cov do
      r := U2LocalTest(Q, AutQ, Inn, Autc, c[2], c[3], c[4], maxT);
      if not r.order then stat.orderFail := stat.orderFail + 1; fi;
      if not r.A1 then stat.A1fail := stat.A1fail + 1; fi;
      if not r.A1lift then stat.A1liftFail := stat.A1liftFail + 1; fi;
      if r.A2 = "skip" then stat.A2skip := stat.A2skip + 1;
      else
        if not r.A2 then stat.A2fail := stat.A2fail + 1; Print("A2 FAIL at ", n, " ", c[1], "\n"); fi;
        if not r.mono then stat.monoFail := stat.monoFail + 1; fi;
      fi;
      if not r.liftP then stat.liftPfalse := stat.liftPfalse + 1; fi;
      if not r.autcP then stat.autcPfalse := stat.autcPfalse + 1; fi;
      if r.centralN then stat.centralN := stat.centralN + 1;
        if not r.directT then stat.centralNnotDirectT := stat.centralNnotDirectT + 1; fi; fi;
      if r.directP then stat.directP := stat.directP + 1;
        if not r.directT then stat.directPnotDirectT := stat.directPnotDirectT + 1; fi;
      else stat.nondirectP := stat.nondirectP + 1;
        if not r.directT then stat.nondirectPnondirectT := stat.nondirectPnondirectT + 1; fi; fi;
      stat.maxSizeT := Maximum(stat.maxSizeT, r.sizeT);
      U2cnt := U2cnt + 1; if U2cnt mod 10 = 0 then Print("progress ", U2cnt, " ", stat, "\n"); fi;
    od;
    Print("|P| = ", n, " ", stat, "\n");
  od;
end;

U2SelfTest();
for U2q in U2_Q do U2Run(U2q, U2_ORDERS, U2_MAXT); od;
Print("DONE\n");

