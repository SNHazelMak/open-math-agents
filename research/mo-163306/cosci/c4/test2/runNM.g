Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c4/test2/lib.g");;
Cheap:=X->[Size(X),AbelianInvariants(X),List(LowerCentralSeries(X),Size),Size(Centre(X)),AbelianInvariants(Centre(X)),Size(FrattiniSubgroup(X))];;
RunFile:=function(path,tag)
  local P,tr,r,N,G,R,Z2,Ms,M,cands,tw,gm,K,bgr,W,phiP,D,st;
  st:=Runtime();
  Candidate:=fail; Read(path); P:=Candidate();
  if not IsPcGroup(P) then P:=Image(IsomorphismPcGroup(P)); fi;
  Print("== ",tag," |P|=",Size(P)," d=",RankPGroup(P),"\n");
  tr:=EvTriples(P); R:=B1(P); Z2:=Z2of(P); Ms:=EvKernelsToC4(P); phiP:=FrattiniSubgroup(P);
  for r in tr[2] do
    N:=r[1]; G:=tr[1]{r[2]};
    gm:=AllEq(List(G,Cheap));
    cands:=Filtered(Ms,M->Size(ClosureGroup(M,N))=Size(P) and Cheap(M)=Cheap(N));
    if not gm and cands=[] then continue; fi;
    W:=B1(N);
    bgr:=ForAll(G,g->B1(g)=R);
    tw:=TowerTest(P,N,G,tag,0);
    for M in cands do
      D:=Intersection(M,N); K:=ClosureGroup(M,phiP);
      Print(tag," Gmatch=",gm," MNcheap=true escW=",not IsSubset(D,W)," cpn=",Centralizer(P,N)=Centre(N),
        " h83=",IsSubset(Intersection(K,N),Z2)," |W:R|=",When2(IsSubset(W,R),Size(W)/Size(R))," bgr=",bgr,
        " BGsizes=",List(G,g->Size(B1(g)))," tower=",tw," g3N=",Size(Gam(N,3)),"\n");
    od;
    if cands=[] then Print(tag," Gmatch=",gm," (no cheap-matched M) bgr=",bgr," tower=",tw,"\n"); fi;
  od;
  Print("cpu ",Runtime()-st," stats ",St,"\n");
end;;
When2:=function(c,a) if c then return a; else return "W!>R"; fi; end;;
D0:="/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/";;
for f in [["aletheia/r8_yes/cand_128_1621.g","c1621"],["cosci/c1/test1/cand_stem.g","stem"],
          ["aletheia/r8_yes/cand_256_53064.g","c53064"],["aletheia/r9_yes/cand_R53066.g","R53066"],
          ["aletheia/r9_yes/cand_Q256.g","Q256"]] do
  RunFile(Concatenation(D0,f[1]),f[2]);
od;
QUIT;
