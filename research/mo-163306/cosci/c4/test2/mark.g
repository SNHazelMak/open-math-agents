Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c4/test2/lib.g");;
Pat:=[];;
# M isomorphic to N case-2 markings: branch data and Omega-upper tower
ScreenMark:=function(P,n,i)
  local Ms,tr,r,N,G,M,D,K,R,U,W,Z2,h83,cpn,bgr,tw,escW,rr,iso3,S,eqS,SN,AA,phiP;
  if IsAbelian(P) then return; fi;
  Ms:=EvKernelsToC4(P); if Ms=[] then return; fi;
  tr:=EvTriples(P); R:=B1(P); Z2:=Z2of(P); phiP:=FrattiniSubgroup(P);
  for r in tr[2] do
    N:=r[1]; G:=tr[1]{r[2]};
    if IsAbelian(N) then continue; fi;
    for M in Ms do
      if Size(ClosureGroup(M,N))<>Size(P) then continue; fi;
      if not IsoX(M,N) then continue; fi;
      Inc("mark");
      D:=Intersection(M,N); K:=ClosureGroup(M,phiP);
      U:=B1(M); W:=B1(N);
      escW:=not IsSubset(D,W);
      cpn:=Centralizer(P,N)=Centre(N);
      h83:=IsSubset(Intersection(K,N),Z2);
      bgr:=ForAll(G,g->B1(g)=R);
      rr:=fail; if IsSubset(W,R) then rr:=Log(Size(W)/Size(R),2); fi;
      iso3:=IsoX(G[1],G[2]) and IsoX(G[1],G[3]);
      tw:=TowerTest(P,N,G,n,i);
      S:=fail; eqS:=fail;
      if bgr then
        S:=List(G,g->SR(g,R)); eqS:=AllEq(S);
        if not (ForAll(S,s->IsSubset(N,s)) or ForAll(S,s->not IsSubset(N,s))) then
          if AllEq(List(S,Size)) then Viol("mixedS",n,i,List(S,Size)); fi; fi;
      fi;
      Add(Pat,[n,i,rec(escW:=escW,cpn:=cpn,h83:=h83,bgr:=bgr,r:=rr,iso3:=iso3,tw:=tw,eqS:=eqS,
        Sidx:=SidxF(S,N))]);
    od;
  od;
end;;
SidxF:=function(S,N) if S=fail then return fail; fi; return List(S,s->Index(s,Intersection(s,N))); end;;
Summ:=function()
  local keys;
  keys:=List(Pat,p->[p[3].escW,p[3].cpn,p[3].h83,p[3].bgr,p[3].r,p[3].iso3,p[3].tw,p[3].eqS,p[3].Sidx]);
  Print("PATTERNS [escW,cpn,h83,bgr,r,iso3,tower[esc,div,flags],eqS,Sidx] -> count\n");
  for k in Collected(keys) do Print(k,"\n"); od;
end;;
