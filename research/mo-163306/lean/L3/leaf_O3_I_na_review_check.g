SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Reviewer screen for leaf_O3_I_na_draft.md, sections 1-2 and 4 (Q-rule).
# Enumerate (P,M,N) with P/M=C4, P/N=C2^2, MN=P, and the "local data" of section 1
# (centres elementary, U,W<=D, |U|=|W|=4|R|, distinct hyperplanes, weight bound
# |X||C_P(X)|<=|P||R| for every subgroup X: tested on all subgroup classes).
# No isomorphism M~N is assumed: these are the iso-free lemmas of section 2.

Maxs := function(G)
  local es,m;
  es:=Filtered(Concatenation(List(ConjugacyClassesSubgroups(G),Elements)),IsElementaryAbelian);
  m:=Maximum(List(es,Size));
  return Filtered(es,A->Size(A)=m);
end;;

QRule := function(X,ms)
  local c,F;
  c:=TrivialSubgroup(X);
  for F in ms do c:=ClosureGroup(c,Group(List(Elements(Centralizer(X,F)),x->x^2),One(X))); od;
  return c;
end;;

stats:=rec(cand:=0,loc:=0,fail:=0,qtriv:=0,hit:=0);;

CheckLocal := function(P,M,N)
  local R,U,W,D,S,m,X,hom,Q,t,v,Gs,fx,z,rho,ms,F,J,SJ,stab,T,Kp,u,a,b,img,
        pi1,pi2,TD,fs,c;
  R:=Centre(P); U:=Centre(M); W:=Centre(N); D:=Intersection(M,N);
  if not (IsElementaryAbelian(U) and IsElementaryAbelian(W)) then return; fi;
  if not (IsSubgroup(D,U) and IsSubgroup(D,W)) then return; fi;
  if Size(U)<>4*Size(R) or Size(W)<>4*Size(R) then return; fi;
  Gs:=Filtered(MaximalSubgroups(P),G->IsSubgroup(G,N));
  fx:=List(Gs,G->Centralizer(W,G));
  if ForAny(fx,C->Index(W,C)<>2) or Length(Set(fx))<>3 then return; fi;
  m:=Size(P)*Size(R);
  if ForAny(ConjugacyClassesSubgroups(P),
       c->Size(Representative(c))*Size(Centralizer(P,Representative(c)))>m) then return; fi;
  stats.loc:=stats.loc+1;
  # section 2 claims
  S:=Centre(D);
  if S<>ClosureGroup(U,W) or Centralizer(P,D)<>S or Centralizer(P,S)<>D
     or Size(S)<>16*Size(R) or not IsElementaryAbelian(S) then
    Print("FAIL S ",IdGroup(P),"\n"); stats.fail:=stats.fail+1; return; fi;
  t:=First(Elements(N),x->not x^2 in D);
  if Centralizer(U,t)<>R or ForAll(Elements(U),a->a^(t^2)=a) then
    Print("FAIL t ",IdGroup(P),"\n"); stats.fail:=stats.fail+1; return; fi;
  img:=Set(Concatenation(List(Gs,G->List(Elements(W),w->Comm(w,First(Elements(G),g->not g in N))))));
  if Length(img)<>2 then Print("FAIL z ",IdGroup(P),"\n"); stats.fail:=stats.fail+1; return; fi;
  z:=First(img,x->x<>One(P));
  rho:=First(List(Elements(U),a->Comm(Comm(a,t),t)),x->x<>One(P));
  hom:=NaturalHomomorphismByNormalSubgroup(P,D);
  ms:=Maxs(P);
  for F in ms do
    J:=Image(hom,F);
    SJ:=Filtered(Elements(S),s->ForAll(GeneratorsOfGroup(F),f->s^f=s));
    SJ:=Group(Concatenation(SJ,[One(P)]));
    if Intersection(F,S)<>SJ or Index(S,SJ)<>Size(J) then
      Print("FAIL tight ",IdGroup(P),"\n"); stats.fail:=stats.fail+1; return; fi;
    stab:=Filtered(Elements(Image(hom)),y->ForAll(GeneratorsOfGroup(SJ),
           s->s^PreImagesRepresentative(hom,y)=s));
    if Set(stab)<>Set(Elements(J)) then
      Print("FAIL stab ",IdGroup(P),"\n"); stats.fail:=stats.fail+1; return; fi;
    if Size(ClosureGroup(Intersection(F,D),S))<>Size(F) then
      Print("FAIL F0 ",IdGroup(P),"\n"); stats.fail:=stats.fail+1; return; fi;
    if z<>rho then
      # product of projections: J = (J cap image(N)) x (J cap image(M))
      if Size(Intersection(J,Image(hom,N)))*Size(Intersection(J,Image(hom,M)))<>Size(J) then
        Print("FAIL product ",IdGroup(P),"\n"); stats.fail:=stats.fail+1; return; fi;
    fi;
  od;
  # Q-rule equality (section 4) for the five groups
  Q:=QRule(D,Filtered(ms,A->IsSubgroup(D,A)));
  for X in Concatenation([M,N],Gs) do
    if QRule(X,Filtered(ms,A->IsSubgroup(X,A)))<>Q then
      Print("FAIL Q ",IdGroup(P),"\n"); stats.fail:=stats.fail+1; return; fi;
  od;
  if Size(Q)=1 then stats.qtriv:=stats.qtriv+1; fi;
  if ForAll(Gs,G->ForAny(ms,A->IsSubgroup(G,A) and not IsSubgroup(N,A))) then
    stats.hit:=stats.hit+1; fi;
  Print("local ",IdGroup(P)," z=rho:",z=rho," |Q|=",Size(Q)," maxima=",Length(ms),
        " iso:",IdGroup(M)=IdGroup(N),"\n");
end;;

for n in [32,64,128] do
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    if IsAbelian(P) or not IsElementaryAbelian(Centre(P)) then continue; fi;
    ns:=Filtered(NormalSubgroups(P),X->Index(P,X)=4);
    Ms:=Filtered(ns,X->IsCyclic(P/X));
    Ns:=Filtered(ns,X->not IsCyclic(P/X));
    for M in Ms do for N in Ns do
      if Index(P,Intersection(M,N))<>16 then continue; fi;
      stats.cand:=stats.cand+1;
      CheckLocal(P,M,N);
    od; od;
  od;
  Print(n," ",stats,"\n");
od;
QUIT;
