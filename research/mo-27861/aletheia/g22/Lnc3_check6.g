Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lnc3_common.g");

cases:=0; minGain:=100000; noninc:=[]; bp:=[];
for ni in [1..NumberSmallGroups(16)] do
  N:=SmallGroup(16,ni); A:=AutomorphismGroup(N);
  S:=SylowSubgroup(A,2); subs:=ConjugacyClassesSubgroups(S);
  for cl in subs do
    H:=Representative(cl);
    if Size(H)>16 or Size(H)=1 then continue; fi;
    for qid in [[16,7],[16,8],[16,9]] do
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
        gain:=LogInt(Size(R),2)-4;
        cases:=cases+1; minGain:=Minimum(minGain,gain);
        Add(bp,[qid,gain,IsPGroup(R)]);
        if Size(R)<=16 then Add(noninc,[ni,qid,SafeId(P),IdGroup(H),Size(R)]); fi;
        if cases<=30 then
          Print("CASE ",cases," N=",ni," Q=",qid," H=",IdGroup(H),
            " P=",SafeId(P)," R=",Size(R)," gain=",gain,"\n");
        fi;
      od;
    od;
  od;
  Print("NROW ",ni," cumulativeCases=",cases," minGain=",minGain,"\n");
od;
Print("SUMMARY splitDPrimeNontrivial cases=",cases," minimumGain=",minGain,
  " nonincreasing=",noninc,"\nBASEPROFILE ",Collected(bp),"\n");
if cases=0 then Error("no actions"); fi;
Print("LNC3 CHECK6 COMPLETE\n");
QUIT_GAP(0);
