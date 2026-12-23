SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
ROOT:="/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/";;
Read(Concatenation(ROOT,"evolve/evaluate.g"));;
B1:=X->Omega(Centre(X),2,1);;
# preimage in X of Omega1 Z(X/R), R normal in X
SR:=function(X,R) local f; if Size(R)=Size(X) then return X; fi; f:=NaturalHomomorphismByNormalSubgroup(X,R); return PreImage(f,B1(Image(f))); end;;
Z2of:=function(P) local q; q:=NaturalHomomorphismByNormalSubgroup(P,Centre(P)); return PreImage(q,Centre(Image(q))); end;;
Gam:=function(X,j) local l; l:=LowerCentralSeries(X); if j<=Length(l) then return l[j]; else return TrivialSubgroup(X); fi; end;;
St:=rec();;
Inc:=function(k) if IsBound(St.(k)) then St.(k):=St.(k)+1; else St.(k):=1; fi; end;;
Viol:=function(tag,n,i,data) local k; k:=Concatenation("VIOL_",tag); Inc(k);
  if St.(k)<=8 then Print("VIOL ",tag," ",n," ",i," ",data,"\n"); fi; end;;
AllEq:=l->Length(Set(l))=1;;
IsoX:=function(A,B) if Size(A)<>Size(B) then return false; fi;
  if Size(A)<=256 then return IdGroup(A)=IdGroup(B); fi;
  if AbelianInvariants(A)<>AbelianInvariants(B) then return false; fi;
  return IsomorphismGroups(A,B)<>fail; end;;

# Lemma 1' test: T normal in P, R/T elementary central in P/T.
# S_v = preimage of Omega1 Z(G_v/R).  If all three S_v escape N, then every exterior
# x in S_v has [[x,P],P] <= T, and [x,y]^2 in T, [x,y] central mod T.
LemmaTest:=function(P,N,G,T,R,tag,n,i)
  local S,ext,v,x,y,c,sz;
  S:=List(G,g->SR(g,R));
  ext:=List(S,s->Filtered(AsList(s),x->not x in N));
  sz:=List(S,Size);
  Inc(Concatenation(tag,"_cases"));
  if ForAll(ext,e->e<>[]) then
    Inc(Concatenation(tag,"_allesc"));
    for v in [1..3] do for x in ext[v] do
      if not ForAll(GeneratorsOfGroup(P),g->ForAll(GeneratorsOfGroup(P),h->Comm(Comm(x,g),h) in T)) then
        Viol(Concatenation(tag,"_notZ2"),n,i,[v]); fi;
    od; od;
    x:=ext[1][1]; y:=ext[2][1]; c:=Comm(x,y);
    if not c^2 in T then Viol(Concatenation(tag,"_c2"),n,i,[]); fi;
    if not ForAll(GeneratorsOfGroup(P),g->Comm(c,g) in T) then Viol(Concatenation(tag,"_cZ"),n,i,[]); fi;
  fi;
  if AllEq(sz) then
    Inc(Concatenation(tag,"_eqsz"));
    if not (ForAll(ext,e->e<>[]) or ForAll(ext,e->e=[])) then Viol(Concatenation(tag,"_mixed"),n,i,sz); fi;
    if ForAll(ext,e->e<>[]) then Inc(Concatenation(tag,"_eqsz_allesc")); fi;
  fi;
end;;

# Omega-upper tower of the three overgroups: R_0=1, R_k(G)=preimage of Omega1 Z(G/R_{k-1}(G)).
# While R_{k-1} is common to all three and lies in N, apply LemmaTest with T=[R,P]R^2.
# Returns [first escape level per v, first level where R_k differ, list of flags T<=gamma3(N) at common levels]
TowerTest:=function(P,N,G,n,i)
  local Rk,k,S,esc,div,flags,T,g3,R,v;
  Rk:=List(G,g->TrivialSubgroup(g)); k:=0; esc:=[0,0,0]; div:=0; flags:=[];
  g3:=Gam(N,3);
  while ForAny(esc,e->e=0) and k<20 do
    k:=k+1;
    if div=0 and AllEq(Rk) and IsSubset(N,Rk[1]) then
      R:=Rk[1]; T:=ClosureGroup(CommutatorSubgroup(R,P),List(GeneratorsOfGroup(R),x->x^2));
      Add(flags,IsSubset(g3,T));
      if k>1 then LemmaTest(P,N,G,T,R,"TW",n,i); fi;
    elif div=0 then div:=k-1; fi;
    S:=List([1..3],v->SR(G[v],Rk[v]));
    for v in [1..3] do if esc[v]=0 and not IsSubset(N,S[v]) then esc[v]:=k; fi; od;
    Rk:=S;
  od;
  return [esc,div,flags];
end;;

# all N with P/N = C2^2: (a) T=1, R=B(P); (b) T=gamma3(N), R/T=Omega1 Z(P/T)
ScreenN:=function(P,n,i)
  local tr,r,N,G,R,T,f;
  if IsAbelian(P) then return; fi;
  tr:=EvTriples(P);
  R:=B1(P);
  for r in tr[2] do
    N:=r[1]; G:=tr[1]{r[2]};
    LemmaTest(P,N,G,TrivialSubgroup(P),Intersection(R,N),"L1",n,i);
    T:=Gam(N,3);
    if Size(T)>1 then
      f:=NaturalHomomorphismByNormalSubgroup(P,T);
      LemmaTest(P,N,G,T,Intersection(N,PreImage(f,B1(Image(f)))),"L1T",n,i);
    fi;
    TowerTest(P,N,G,n,i);
  od;
end;;

ScreenRangeN:=function(n,ids,cap)
  local st,i;
  st:=Runtime();
  for i in ids do
    if Runtime()-st>cap then Print("CAP reached at ",n," ",i,"\n"); break; fi;
    ScreenN(SmallGroup(n,i),n,i);
  od;
  Print("DONE N-screen order ",n," cpu ",Runtime()-st," stats ",St,"\n");
end;;
