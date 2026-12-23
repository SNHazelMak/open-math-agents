# Lp5a library: p-rank by centralizer recursion (with optional early exit),
# and the invariants of the Lp5a inequality.
SetPrintFormattingStatus("*stdout*",false);;

# Returns log_p of the largest elementary abelian p-subgroup found; exact when
# the result is < target.  Every elementary abelian subgroup is central in its
# centralizer chain, so the recursion over centralizers of noncentral elements
# of order p is exhaustive.
EaRank:=function(G,p,target)
  local best,visit;
  best:=0;
  visit:=function(C)
    local S,cc,cl,x,D,seen;
    if best>=target then return; fi;
    if Size(C)<=p^best then return; fi;
    S:=Omega(Centre(C),p,1);
    if Size(S)>p^best then best:=LogInt(Size(S),p); fi;
    if best>=target then return; fi;
    if IsAbelian(C) or Size(C)<p^(best+2) then return; fi;
    seen:=[];
    cc:=Filtered(ConjugacyClasses(C),c->Size(c)>1 and Order(Representative(c))=p);
    SortBy(cc,Size);
    for cl in cc do
      if best>=target then return; fi;
      if Size(C)<=p^best*Size(cl) then break; fi;
      x:=Representative(cl);
      D:=Centralizer(C,x);
      if not ForAny(seen,H->IsSubgroup(H,D)) then
        Add(seen,D);
        visit(D);
      fi;
    od;
  end;
  visit(G);
  return best;
end;;

# Invariants: d,s,r of P; rI = dim Omega1(Z(P/Z)); aI = a(P/Z); c = dim Z2S/Z
# computed directly from the definition Z2S = {g : [g,P] <= S};
# rho = dim C_P(Z2S)Phi/Phi; zc = dim Z(P)Phi/Phi.
Lp5aData:=function(P)
  local p,F,Z,S,d,r,s,hom,Q,ZQ,rI,aI,Z2,Z2S,c,rho,zc,gens;
  p:=PrimePGroup(P);
  F:=FrattiniSubgroup(P); Z:=Centre(P); S:=Omega(Z,p,1);
  d:=LogInt(Index(P,F),p); r:=LogInt(Size(S),p);
  s:=LogInt(Index(ClosureGroup(F,S),F),p);
  hom:=NaturalHomomorphismByNormalSubgroup(P,Z);
  Q:=Image(hom); ZQ:=Centre(Q);
  rI:=LogInt(Size(Omega(ZQ,p,1)),p);
  aI:=EaRank(Q,p,infinity);
  gens:=GeneratorsOfGroup(P);
  Z2:=PreImage(hom,ZQ);
  Z2S:=SubgroupNC(P,Filtered(AsList(Z2),g->ForAll(gens,x->Comm(g,x) in S)));
  Z2S:=ClosureGroup(Z,Z2S);
  if not ForAll(AsList(Z2S),g->ForAll(gens,x->Comm(g,x) in S)) then
    Error("Z2S not closed");
  fi;
  c:=LogInt(Index(Z2S,Z),p);
  rho:=LogInt(Index(ClosureGroup(F,Centralizer(P,Z2S)),F),p);
  zc:=LogInt(Index(ClosureGroup(F,Z),F),p);
  return rec(p:=p,d:=d,r:=r,s:=s,rI:=rI,aI:=aI,c:=c,rho:=rho,zc:=zc);
end;;

# Test one group.  Returns a record; calls ScreenFail on any violation.
Lp5aTest:=function(P,label)
  local D,p,a,bound,Y,tgt,v,res,delta;
  D:=Lp5aData(P); p:=D.p;
  if D.c<>D.rI then ScreenFail(Concatenation("c<>rI at ",String(label))); fi;
  a:=EaRank(P,p,infinity);
  if D.aI<a-D.r then ScreenFail(Concatenation("aI<a-r at ",String(label))); fi;
  bound:=D.aI+(D.d-D.s)*D.r-D.rI;
  Y:=AutSucc(P);
  if not IsPGroup(Y) or PrimePGroup(Y)<>p then
    return rec(skip:=true);
  fi;
  tgt:=Maximum(bound,a+1);
  v:=EaRank(Y,p,tgt);
  # v>=tgt is a certified lower bound; v<tgt is exact
  if v<bound then ScreenFail(Concatenation("bound violated at ",String(label))); fi;
  delta:=D.aI-a+D.r;
  res:=rec(skip:=false,label:=label,a:=a,aY:=v,exact:=(v<tgt),bound:=bound,
           D:=D,delta:=delta,newstrict:=(bound>a),
           oldstrict:=((D.d-D.s)*D.r>a),
           eq:=(v<tgt and v<=a),cls:=NilpotencyClassOfGroup(P));
  if res.eq and D.s=0 then
    # corollary (i)-(iii) must hold at every equality member with S<=Phi
    if D.c<(D.d-1)*D.r+delta then ScreenFail(Concatenation("(i) at ",String(label))); fi;
    if D.rho>1 or (D.rho=1 and delta<>0) then ScreenFail(Concatenation("(ii) at ",String(label))); fi;
    if D.zc>1 then ScreenFail(Concatenation("(iii) at ",String(label))); fi;
  fi;
  return res;
end;;

Lp5aRun:=function(n,ids)
  local i,P,res,cnt;
  cnt:=rec(tested:=0,newstrict:=0,oldstrict:=0,newonly:=0,eq:=[],sphi:=0);
  for i in ids do
    P:=SmallGroup(n,i);
    if not IsAbelian(P) then
      res:=Lp5aTest(P,[n,i]);
      if not res.skip then
        cnt.tested:=cnt.tested+1;
        if res.D.s=0 then cnt.sphi:=cnt.sphi+1; fi;
        if res.newstrict then cnt.newstrict:=cnt.newstrict+1; fi;
        if res.oldstrict then cnt.oldstrict:=cnt.oldstrict+1; fi;
        if res.newstrict and not res.oldstrict then cnt.newonly:=cnt.newonly+1; fi;
        if res.eq then
          Add(cnt.eq,[n,i]);
          Print("EQ ",[n,i]," a=",res.a," aY=",res.aY," class=",res.cls," D=",res.D," delta=",res.delta,"\n");
        fi;
      fi;
    fi;
  od;
  Print("TOTAL ",n," tested=",cnt.tested," S<=Phi=",cnt.sphi," newstrict=",cnt.newstrict,
        " oldstrict=",cnt.oldstrict," newonly=",cnt.newonly," equality=",cnt.eq,"\n");
  return cnt;
end;;
