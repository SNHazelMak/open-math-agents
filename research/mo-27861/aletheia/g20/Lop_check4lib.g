Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g20/Lop_check3lib.g");
# For each p-group P with Aut(P) a p-group (hits of Lop_check1/2): 
# (i) if cl(P)<=2, the theorem predicts NO power-pure B (else Aut P has an element of order p-1);
# (ii) if A=Aut(P) has class<=2 and some B is power-pure for A, the theorem predicts Aut(A) is not a p-group.
Check4 := function(p,L)
  local pr,P,A,subs,pureP,pureA,s2,ok,cnt;
  cnt:=[0,0,0,0];
  for pr in L do
    P:=SmallGroup(pr[1],pr[2]);
    if not IsPPow(AutomorphismGroupPGroup(P).size,p) then Print("NOTHIT ",pr,"\n"); continue; fi;
    if NilpotencyClassOfGroup(P)<=2 then
      cnt[1]:=cnt[1]+1;
      pureP:=Filtered(CandB(P),B->IsPowerPure(P,B,p));
      if pureP<>[] then Print("CONTRADICTION P ",pr,"\n"); else Print("P class2 no pure B (as predicted) ",pr,"\n"); fi;
    fi;
    A:=AutSucc(P);
    if NilpotencyClassOfGroup(A)<=2 then
      cnt[2]:=cnt[2]+1;
      pureA:=Filtered(CandB(A),B->IsPowerPure(A,B,p));
      s2:=AutomorphismGroupPGroup(A).size;
      if pureA<>[] then
        cnt[3]:=cnt[3]+1;
        ok:=BuildSigma(A,pureA[1],p);
        Print("AUT class<=2 ",pr," |A|=",Size(A)," pureB=",Length(pureA)," sigma=",ok," Aut(A) p-group=",IsPPow(s2,p),"\n");
        if IsPPow(s2,p) or ok<>"OK" then Print("CONTRADICTION A ",pr,"\n"); fi;
      else
        cnt[4]:=cnt[4]+1;
        Print("AUT class<=2 no pure B ",pr," Aut(A) p-group=",IsPPow(s2,p),"\n");
      fi;
    fi;
  od;
  Print("CHECK4 ",L[1][1]," hits ",Length(L)," Pclass2 ",cnt[1]," Aclass2 ",cnt[2]," Apure ",cnt[3]," Anopure ",cnt[4],"\n");
end;
