Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lnc3_ver1_common.g");
# Complete census of homomorphisms Q -> Aut N (up to Aut N conjugacy) with Q' acting nontrivially
VScan := function(p,nord,qids,nlist)
  local ni,N,A,qid,Q,homs,h,P0,iso,P,K,R,cases,ratios,noninc,D;
  cases:=0; ratios:=[]; noninc:=[];
  for ni in nlist do
    N:=SmallGroup(nord,ni); A:=AutomorphismGroup(N);
    for qid in qids do
      Q:=SmallGroup(qid[1],qid[2]); D:=DerivedSubgroup(Q);
      homs:=Filtered(AllHomomorphismClasses(Q,A),h->Size(Image(h,D))>1);
      for h in homs do
        P0:=SemidirectProduct(Q,h,N); iso:=IsomorphismPcGroup(P0); P:=Image(iso);
        K:=Image(Embedding(P0,2)*iso);
        R:=VRel(P,K);
        cases:=cases+1; Add(ratios,[qid,R/nord]);
        if R<=nord then Add(noninc,[ni,qid,IdGroup(P),R]); Print("NONINC ",[ni,qid,R],"\n"); fi;
      od;
    od;
    Print("N=",ni," cumulative cases=",cases,"\n");
  od;
  Print("TOTAL cases=",cases," ratios=",Collected(ratios)," noninc=",noninc,"\n");
end;;
