Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# A maximum elementary subgroup contains U = Omega_1 Z(H). Its cosets
# are a clique of order-p lifts; all choices of lifts commute equally.
RankByCosets := function(H,p)
  local U,T,best,search;
  U:=Omega(Centre(H),p);
  T:=Filtered(AsList(RightTransversal(H,U)),x->IsOne(x^p));
  best:=1;
  search:=function(R)
    local i,x,C;
    i:=Length(R);
    while i>0 and Length(R)>=p*best do
      x:=R[i];
      C:=Filtered(R,y->x*y=y*x);
      if Length(C)<Length(R) then
        # Branches with x, then without x. Any larger subgroup must
        # have at least p*best cosets, even after earlier exclusions.
        if Length(C)>=p*best then search(C); fi;
        Remove(R,i);
      fi;
      i:=i-1;
    od;
    if i=0 then best:=Maximum(best,p^LogInt(Length(R),p)); fi;
  end;
  search(T);
  return LogInt(Size(U)*best,p);
end;;

# Assign unknown vectors to the quotient generators. Propagate along
# the Cayley graph: every repeated vertex gives linear constraints
# f(qg)=f(q)^g+f(g). Compute coboundaries separately from the action.
CrossedData := function(P,N,D,p)
  local pi,Q,gens,els,k,n,field,basis,act,mats,vars,vals,todo,pos,
        i,j,u,v,next,eqs,delta,h,first,pair,x,norm,normRank;
  pi:=NaturalHomomorphismByNormalSubgroup(P,N);
  Q:=Image(pi);
  if Size(Q)=1 then return rec(h:=0,pair:=false,normRank:=0); fi;
  gens:=MinimalGeneratingSet(Q);
  els:=AsSSortedList(Q);
  basis:=Pcgs(D);
  k:=Length(basis);
  n:=Length(gens)*k;
  field:=GF(p);
  act:=function(q)
    local lift;
    lift:=PreImagesRepresentative(pi,q);
    return List(basis,b->ExponentsOfPcElement(basis,b^lift)*One(field));
  end;
  mats:=List(gens,act);
  vars:=List([1..Length(gens)],i->IdentityMat(n,field){[1..n]}{[(i-1)*k+1..i*k]});
  vals:=[];
  todo:=[PositionSorted(els,One(Q))];
  vals[todo[1]]:=NullMat(n,k,field);
  eqs:=[];
  pos:=1;
  while pos<=Length(todo) do
    u:=todo[pos]; pos:=pos+1;
    for j in [1..Length(gens)] do
      v:=PositionSorted(els,els[u]*gens[j]);
      next:=vals[u]*mats[j]+vars[j];
      if IsBound(vals[v]) then
        Append(eqs,TransposedMat(next-vals[v]));
      else
        vals[v]:=next;
        Add(todo,v);
      fi;
    od;
  od;
  if Length(todo)<>Size(Q) then ScreenFail("incomplete Cayley graph"); fi;
  delta:=Concatenation(List(mats,m->TransposedMat(m-IdentityMat(k,field))));
  h:=n-RankMat(eqs)-RankMat(delta);
  pair:=false; first:=fail; normRank:=0;
  if IsElementaryAbelian(Q) then
    for x in els do
      if not IsOne(x) then
        norm:=Sum([0..p-1],i->act(x^i));
        normRank:=RankMat(norm);
        if normRank=0 then
          if first=fail then first:=Group(x);
          elif not x in first then pair:=true; break; fi;
        fi;
      fi;
    od;
  fi;
  return rec(h:=h,pair:=pair,normRank:=normRank);
end;;

hits:=rec(groups:=0,maximum:=0,normal:=0,nonfrattini:=0,pairs:=0,
          cyclic:=0,other:=0,eps1:=0,residual:=0);;
disputed:=[];;
CheckExample:=function(P,A,p,expectedResidual)
  local id,check,F,S,K,d,r,E,a,b,normals,M,t,MF,N,D,data,bound,
        certified,L,B,eps,dimW,oc;
  id:=IdGroup(P);
  check:=function(ok,label)
    if not ok then ScreenFail(Concatenation(String(id)," ",label)); fi;
  end;
  check(not IsAbelian(P) and IsOddInt(Size(A)) and IsPGroup(A),"hypotheses");
  F:=FrattiniSubgroup(P);
  S:=Omega(Centre(P),p);
  K:=Omega(Centre(F),p);
  d:=LogInt(Index(P,F),p);
  r:=LogInt(Size(S),p);
  check(IsSubgroup(F,S) and d>=2 and r>=1,"initial invariants");
  # Conjugacy preserves each normal N and all tested invariants.
  E:=Filtered(List(ConjugacyClassesSubgroups(P),Representative),IsElementaryAbelian);
  a:=LogInt(Maximum(List(E,Size)),p);
  b:=RankByCosets(A,p);
  check(a=RankByCosets(P,p),"rank control against subgroup lattice");
  normals:=NormalSubgroups(P);
  certified:=false;
  hits.groups:=hits.groups+1;
  for M in Filtered(E,m->Size(m)=p^a) do
    hits.maximum:=hits.maximum+1;
    MF:=ClosureGroup(F,M);
    t:=LogInt(Index(MF,F),p);
    bound:=a+(t-1)*r;
    check(b>=bound,"A");
    certified:=certified or bound>a;
    if b<=a then check(t<=1,"consequence 1"); fi;
    if expectedResidual then check(d=2 and r=1 and t=0,"residual structure"); fi;
    for N in Filtered(normals,n->IsSubgroup(n,M)) do
      hits.normal:=hits.normal+1;
      D:=Omega(Centre(N),p);
      data:=CrossedData(P,N,D,p);
      bound:=a-r+data.h;
      check(b>=bound,"B: cohomology bound");
      if expectedResidual and bound>a and not certified then
        if D=N then
          oc:=OneCocycles(P,N);
          check(Dimension(oc.oneCocycles)-Dimension(oc.oneCoboundaries)=data.h,
                "independent OneCocycles control");
        fi;
        Print(id," B certifies: |N|=",Size(N)," F<=N: ",IsSubgroup(N,F),
              " a=",a," r=",r," h=",data.h," rank(Aut)=",b,"\n");
      fi;
      certified:=certified or bound>a;
      if b<=a then check(data.h<=r,"consequence 2"); fi;
      if not IsSubgroup(N,F) then hits.nonfrattini:=hits.nonfrattini+1;
      elif Index(P,N)>=p^2 and data.pair then
        hits.pairs:=hits.pairs+1;
        check(data.h>=r+1,"B: zero pair");
        check(b>a,"consequence 3");
      fi;
    od;
    if t=1 then
      L:=Centralizer(K,M);
      check(IsNormal(P,L),"C: invariance");
      B:=Filtered(Elements(Centralizer(M,F)),
                  m->ForAll(GeneratorsOfGroup(P),x->Comm(x,m) in L));
      check(IsSubset(B,Elements(L)) and Length(B) in [Size(L),p*Size(L)],
            "C: containment or index");
      eps:=LogInt(Length(B)/Size(L),p);
      if eps=1 then hits.eps1:=hits.eps1+1; fi;
      data:=CrossedData(P,MF,L,p);
      bound:=a+data.h-eps;
      check(b>=bound,Concatenation("C: rank ",String(b)," < ",String(bound),
                                    ", epsilon ",String(eps)));
      certified:=certified or bound>a;
      dimW:=LogInt(Index(P,MF),p);
      if d=2 then
        hits.cyclic:=hits.cyclic+1;
        check(eps=0 and dimW=1,"C: cyclic quotient");
        if b<=a then
          check(Size(L)=p^(p*r) and data.normRank=r and a>=p*r+1,"consequence 4");
        fi;
      else
        hits.other:=hits.other+1;
        if b<=a then check(data.h<=1 and not data.pair,"consequence 5"); fi;
      fi;
    fi;
  od;
  if certified=expectedResidual then Add(disputed,id); fi;
  if expectedResidual then
    hits.residual:=hits.residual+1;
    check(b>a,"residual automorphism rank");
  fi;
end;;

Lp5dExamples:=function()
  local n,i,ids,P,A,p;
  # Exhaust the three small orders and check every claimed residual.
  for n in [729,243,3125,2187] do
    p:=SmallestPrimeDivisor(n);
    if n=2187 then
      ids:=[119,227,230,232,234,269,332,333,334,338,343,344,345,346,347,353,355,356,376,377];
    elif n=729 then
      ids:=Concatenation([467],Difference([1..NumberSmallGroups(n)],[467]));
    else ids:=[1..NumberSmallGroups(n)]; fi;
    for i in ids do
      P:=SmallGroup(n,i);
      if n=2187 or (not IsAbelian(P) and IsPGroup(AutomorphismGroup(P))) then
        A:=AutSucc(P);
        CheckExample(P,A,p,n=2187 or (n=729 and i=90));
      fi;
    od;
    Print("checked order ",n," at ",Runtime()," ms\n");
  od;
end;;
Lp5dExamples();
Print(hits,"\n");
if hits.residual<>21 or Minimum([hits.eps1,hits.cyclic,hits.other,hits.pairs])=0 then
  ScreenFail("missing test cases");
fi;
if Length(disputed)>0 then
  ScreenFail(Concatenation("residual classification under unrestricted (B): ",String(disputed)));
fi;
ScreenPass();
