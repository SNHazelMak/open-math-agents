SizeScreen([180,40]);;
Read("O5v_lib.g");
Print("GAP ",GAPInfo.Version,"\n");
# Counter-checks of O5 sections 1-2 on all non-nilpotent groups of order <= MAXN:
#  (i) |A/H(A)| >= |G/H(G)| always;
#  (ii) under equality (the periodic hypothesis) and D cap H = 1: A = I H(A), D(A) = c(D(G)),
#       H(A) = kernel of action on K, and A/D(A) isomorphic to T_Q(P) with kernel of order |H(A)|.
MAXN := 110;;
RunFormula := function()
  local n,i,G,H,D,A,iso,Ap,HA,DA,I,ineq,eq,eqd,bad,P,N,pi,r,cntT,badT,Gp,ok;
  ineq:=[]; eq:=0; eqd:=0; bad:=[]; cntT:=0; badT:=[];
  for n in [2..MAXN] do
    if IsPrimePowerInt(n) then continue; fi;
    for i in [1..NrSmallGroups(n)] do
      G:=SmallGroup(n,i);
      if IsNilpotentGroup(G) then continue; fi;
      H:=Last(UpperCentralSeries(G)); # GAP lists upper central series top-down; take hypercentre robustly below
      H:=First(UpperCentralSeries(G));
      D:=Last(LowerCentralSeries(G));
      A:=AutomorphismGroup(G);
      iso:=IsomorphismPermGroup(A); Ap:=Image(iso);
      HA:=First(UpperCentralSeries(Ap));
      if Size(Ap)/Size(HA) < Size(G)/Size(H) then Add(ineq,[n,i]); fi;
      if Size(Ap)/Size(HA) <> Size(G)/Size(H) then continue; fi;
      eq:=eq+1;
      if Size(Intersection(D,H))<>1 then continue; fi;
      eqd:=eqd+1;
      I:=Image(iso,InnerAutomorphismsAutomorphismGroup(A));
      DA:=Last(LowerCentralSeries(Ap));
      ok := Size(ClosureGroup(I,HA))=Size(Ap) and Size(DA)=Size(D)
            and IsSubgroup(I,DA) and Size(Intersection(I,HA))*Size(Centre(G))=Size(H);
      if not ok then Add(bad,[n,i]); fi;
      if Size(H)>1 then
        pi:=NaturalHomomorphismByNormalSubgroup(G,D);
        P:=Image(pi); N:=Image(pi,H);
        r:=O5vBuildT(P,N);
        cntT:=cntT+1;
        if Size(r.T)<>Size(Ap)/Size(DA) or Size(r.R)<>Size(HA) then Add(badT,[n,i,"size"]);
        elif IdGroupsAvailable(Size(r.T)) and IdGroup(r.T)<>IdGroup(Ap/DA) then Add(badT,[n,i,"id"]); fi;
      fi;
    od; if n mod 10 = 0 then Print("through ",n," eq ",eq," T-tests ",cntT," bad ",badT,"\n"); fi;
  od;
  Print("inequality failures: ",ineq,"\n");
  Print("equality cases ",eq,", with D cap H = 1: ",eqd,", section-1 failures: ",bad,"\n");
  Print("formula (1) tests with H<>1: ",cntT,", failures: ",badT,"\nDONE\n");
end;;
RunFormula();
QUIT;

