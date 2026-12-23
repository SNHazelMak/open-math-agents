Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g24/Lp5d_lib.g");;

# Enumerate candidate derivations by their generator images and propagate directly in P.
V2Der:=function(P,N,L)
  local pi,Q,elts,Y,lifts,T,ii,start,ok;
  pi:=NaturalHomomorphismByNormalSubgroup(P,N); Q:=Image(pi);
  if Size(Q)=1 then return 1; fi;
  elts:=AsSSortedList(Q); Y:=MinimalGeneratingSet(Q);
  start:=PositionSorted(elts,One(Q)); ii:=[1..Length(Y)];
  lifts:=List(Y,g->PreImagesRepresentative(pi,g));
  T:=List(elts,x->List(Y,y->PositionSorted(elts,x*y)));
  ok:=function(vals)
    local j,k,a,b,guess,todo,images;
    images:=[]; images[start]:=One(P); todo:=[start]; k:=1;
    while k<=Length(todo) do
      a:=todo[k]; k:=k+1;
      for j in ii do
        b:=T[a][j]; guess:=images[a]^lifts[j]*vals[j];
        if IsBound(images[b]) then
          if images[b]<>guess then return false; fi;
        else
          images[b]:=guess; Add(todo,b);
        fi;
      od;
    od;
    return Length(todo)=Size(Q);
  end;
  return Number(Tuples(AsList(L),Length(Y)),ok);
end;;

V2Test:=function(n,i)
  local P,p,F,K,A,AP,gens,E,a,maxes,M,N,Ns,L,
        rows,good,h,hfox,r,b,raw,matched,oc,cert;
  P:=SmallGroup(n,i); p:=SmallestPrimeDivisor(n);
  F:=FrattiniSubgroup(P); K:=Omega(Centre(F),p);
  gens:=MinimalGeneratingSet(P);
  E:=Filtered(List(ConjugacyClassesSubgroups(P),Representative),IsElementaryAbelian);
  a:=LogInt(Maximum(List(E,Size)),p); maxes:=Filtered(E,x->Size(x)=p^a);
  r:=LogInt(Size(Omega(Centre(P),p)),p);
  Ns:=NormalSubgroups(P);
  if n=729 and i=90 or n=2187 and i=119 then
    A:=AutomorphismGroup(P); AP:=Image(IsomorphismPcGroup(A));
    raw:=ForAll(GeneratorsOfGroup(A),f->ForAll(gens,g->g^-1*Image(f,g) in F));
    Print("Aut ",[n,i]," ",Size(AP)," action on V trivial=",raw," dim K ",LogInt(Size(K),p),"\n");
    b:=Lp5dHasEA(AP,p,a+1);
    Print("rank at least ",a+1,": ",b,"\n");
    if not b then Error("no direct growth"); fi;
  fi;
  cert:=false;
  for M in maxes do
    rows:=[];
    for N in Ns do
      if not IsSubgroup(N,M) then continue; fi;
      L:=Omega(Centre(N),p);
      if L=N then
        oc:=OneCocycles(P,N);
        matched:=p^Dimension(oc.oneCocycles);
        if p^Dimension(oc.oneCoboundaries)*p^r<>Size(L) then Error("coboundaries"); fi;
      else
        matched:=V2Der(P,N,L);
      fi;
      h:=LogInt(matched,p)-LogInt(Size(L),p)+r;
      hfox:=Lp5dH1Gen(P,N,L,p);
      if p^(hfox+LogInt(Size(L),p)-r)<>matched then Error("cocycle count"); fi;
      Add(rows,[Size(N),Size(L),h,IsSubgroup(N,F),matched]);
    od;
    good:=Filtered(rows,x->x[3]>r);
    Print([n,i]," a=",a," r=",r," |M|=",Size(M)," normal=",IsNormal(P,M)," |M^P|=",Size(NormalClosure(P,M)),
          " |K|=",Size(K)," M<=K=",IsSubgroup(K,M)," rows=",Length(rows)," h=",Set(rows,x->x[3])," cert [N,L,h,F<=N,Z1]=",good,"\n");
    cert:=cert or Length(good)>0;
  od;
  if (n=729 and i=90 or n=2187 and i=119) = cert then Error("residual"); fi;
end;;
for id in [[729,90],[2187,119],[2187,269],[2187,227],[2187,234],[2187,353],[2187,355],[2187,356],[2187,376],[2187,377],[2187,230],[2187,232],[2187,332],[2187,333],[2187,334],[2187,338],[2187,343],[2187,344],[2187,345],[2187,346],[2187,347],[3125,38]] do
  V2Test(id[1],id[2]);
od;
P:=SmallGroup(27,3);; A:=AutSucc(P);; F:=FrattiniSubgroup(P);;
M:=Lp5dMaxEA(P,3)[2][1];;
Print("Without no-involution assumption [27,3]: |Aut|=",Size(A)," ranks=",[Lp5dMaxEA(P,3)[1],Lp5dMaxEA(SylowSubgroup(A,3),3)[1]]," d=",RankPGroup(P)," t=",LogInt(Index(ClosureGroup(M,F),F),3)," |L|=",Size(Centralizer(Omega(Centre(F),3),M)),"\n");
Lp5dRecheck(3,6,[90,135,361,467],true);
Lp5dRecheck(3,7,[119,227,269,353],true);
Lp5dRecheck(5,5,[38],true);
ScreenPass();
