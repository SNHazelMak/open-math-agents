Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lnc3_common.g");

cases:=0; minRatio:=100000; noninc:=[]; bp:=[];
for ni in [1..NumberSmallGroups(27)] do
  N:=SmallGroup(27,ni); A:=AutomorphismGroup(N);
  S:=SylowSubgroup(A,3); subs:=ConjugacyClassesSubgroups(S);
  for cl in subs do
    H:=Representative(cl);
    if Size(H)>81 or Size(H)=1 then continue; fi;
    for qid in [[81,7],[81,8],[81,9],[81,10]] do
      Q:=SmallGroup(qid[1],qid[2]);
      for h in GQuotients(Q,H) do
        if Lnc3KillsDerived(Q,H,h) then continue; fi;
        act:=GroupHomomorphismByImages(Q,A,GeneratorsOfGroup(Q),
          List(GeneratorsOfGroup(Q),q->Image(h,q)));
        if act=fail then Error("action embedding failed"); fi;
        P0:=SemidirectProduct(Q,act,N);
        iso:=IsomorphismPcGroup(P0); P:=Image(iso);
        K:=Image(Embedding(P0,2)*iso);
        R:=Lnc3Rel(AutomorphismGroup(P),P,K);
        ratio:=Size(R)/27;
        if not IsInt(ratio) then Error("relative group not a multiple of kernel"); fi;
        cases:=cases+1; minRatio:=Minimum(minRatio,ratio);
        Add(bp,[qid,ratio,IsPGroup(R)]);
        if Size(R)<=27 then Add(noninc,[ni,qid,SafeId(P),IdGroup(H),Size(R)]); fi;
        if cases<=20 then
          Print("CASE ",cases," N=",ni," Q=",qid," H=",SafeId(H),
            " |P|=",Size(P)," R=",Size(R)," ratio=",ratio,"\n");
        fi;
      od;
    od;
  od;
  Print("NROW ",ni," cumulativeCases=",cases," minRatio=",minRatio,"\n");
od;
Print("SUMMARY odd splitDPrimeNontrivial cases=",cases," minimumRatio=",minRatio,
  " nonincreasing=",noninc,"\nBASEPROFILE ",Collected(bp),"\n");
if cases=0 then Error("no actions"); fi;
Print("LNC3 CHECK7 COMPLETE\n");
QUIT_GAP(0);
