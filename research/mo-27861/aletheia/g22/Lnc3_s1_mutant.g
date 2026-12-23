Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Express a full GAP presentation as a test on images of minimal generators.
# A successful evaluation gives a homomorphism: the presentation generators
# are words in T and we check that T maps back to the proposed tuple.
LncTest := function(G,T)
  local iso,F,U,words,checks,w,i,slp;
  iso:=IsomorphismFpGroup(G);
  F:=Range(iso);
  U:=Group(T);
  words:=List(GeneratorsOfGroup(F),
    x->ExtRepOfObj(Factorization(U,PreImagesRepresentative(iso,x))));
  checks:=List(RelatorsOfFpGroup(F),r->ShallowCopy(ExtRepOfObj(r)));
  Append(checks,List(T,t->ShallowCopy(ExtRepOfObj(UnderlyingElement(Image(iso,t))))));
  for w in checks do
    for i in [1,3..Length(w)-1] do w[i]:=w[i]+Length(T); od;
  od;
  for i in [1..Length(T)] do
    Append(checks[Length(checks)-Length(T)+i],[i,-1]);
  od;
  slp:=StraightLineProgram(Concatenation(words,[checks]),Length(T));
  if not ForAll(ResultOfStraightLineProgram(slp,T),IsOne) then
    ScreenFail("presentation rejected the identity");
  fi;
  return y->ForAll(ResultOfStraightLineProgram(slp,y),IsOne);
end;;

LncCensus := function()
  local ord,i,P,lower,T,test,frat,N,total,ratios,cs,r,inside;
  total:=0;
  for ord in [32,64,243,729] do
    ratios:=[];
    for i in [1..NumberSmallGroups(ord)] do
      P:=SmallGroup(ord,i);
      lower:=LowerCentralSeriesOfGroup(P);
      if Length(lower)<=3 then continue; fi;
      T:=MinimalGeneratingSet(P);
      test:=LncTest(P,T);
      frat:=FrattiniSubgroup(P);
      for N in NormalSubgroups(P) do
        # gamma_3(P/N) is the image of gamma_3(P).
        if Size(N)=1 or IsSubgroup(N,lower[3]) then continue; fi;
        total:=total+1;
        cs:=List(T,t->AsList(RightCoset(N,t)));
        inside:=IsSubgroup(frat,N);
        # Every lift generates if the kernel is Frattini-contained.
        r:=Number(Cartesian(cs),y->test(y) and
          (inside or Size(SubgroupNC(P,y))=ord));
        if r<=Size(N) then
          Print("witness: ",[ord,i]," kernel ",GeneratorsOfGroup(N),
                " |R|=",r," |N|=",Size(N),"\n");
          ScreenFail("relative automorphisms do not outnumber kernel");
        fi;
        Add(ratios,r/Size(N));
      od;
    od;
    Print("order ",ord," covers ",Length(ratios)," ratios ",Collected(ratios),"\n");
  od;
  if total<>2637 then ScreenFail("wrong census cardinality"); fi;
end;;

LncControls := function()
  local spec,P,A,N,C,T,x,H,q,n,y,psi,found,nt;
  for spec in [[351,7],[361,8],[364,9]] do
    P:=SmallGroup(128,spec[1]);
    A:=AutomorphismGroup(P);
    found:=0;
    for N in NormalSubgroups(P) do
      if Size(N)<>8 or IdGroup(N)<>[8,3] or IdGroup(P/N)<>[16,spec[2]] then
        continue;
      fi;
      H:=A;
      for x in MinimalGeneratingSet(P) do
        H:=Stabilizer(H,AsSet(RightCoset(N,x)),OnSets);
      od;
      if Size(H)<>5*Size(N) then
        Print("control ",spec[1]," |R|=",Size(H)," |N|=",Size(N),"\n");
        ScreenFail("wrong split ratio");
      fi;
      for C in ComplementClassesRepresentatives(P,N) do
        if IsSubgroup(Centralizer(P,N),DerivedSubgroup(C)) then continue; fi;
        # Test the twisted section on actual products x*n. Its value there
        # is (x*n*x^-1)*(q*x*q^-1), while psi(x)*psi(n) is (q*x*q^-1)*n.
        T:=GeneratorsOfGroup(C);
        nt:=GeneratorsOfGroup(N);
        psi:=false;
        for q in T do
          for x in T do
            y:=q*x*q^-1;
            for n in nt do
              if x*n*x^-1*y<>y*n then psi:=true; fi;
            od;
          od;
        od;
        if not psi then ScreenFail("no twisted-section defect"); fi;
        found:=found+1;
      od;
    od;
    if found=0 then ScreenFail("no split control with nontrivial derived action"); fi;
    Print("control ",spec[1]," active complement classes ",found,"\n");
  od;
end;;

# For a split cover an automorphism over Q is a homomorphic lift of T
# together with an automorphism of N intertwining the two conjugation
# actions. Each compatible tuple in the orbit has |Stab| intertwiners.
LncSplit := function(Q,T,test,N,A,act)
  local P,h,k,ns,actions,orb,opts,elts,row,lifts,r,i;
  P:=SemidirectProduct(Q,act,N);
  h:=Embedding(P,1);
  k:=Embedding(P,2);
  ns:=AsList(N);
  actions:=List(T,t->Image(act,t));
  if IsAbelian(Image(act)) then ScreenFail("inactive action"); fi;
  elts:=List(T,t->List(ns,n->Image(h,t)*Image(k,n)));
  if IsAbelian(N) then
    return Number(Cartesian(elts),test)*Size(Centralizer(A,Image(act)))/Size(N);
  fi;
  orb:=Orbit(A,actions,OnTuples);
  opts:=List(actions,a->List(ns,n->a*InnerAutomorphism(N,n)));
  r:=0;
  for row in orb do
    lifts:=[];
    for i in [1..Length(T)] do
      Add(lifts,elts[i]{Positions(opts[i],row[i])});
    od;
    r:=r+Number(Cartesian(lifts),test);
  od;
  return r*Size(A)/Length(orb)/Size(N);
end;;

# Independent samples in library order, including a rank-five stress
# case for each class-three base of order 16. Use the same epimorphism
# to the nonabelian p^3 group for all four noncyclic p^3 kernels.
LncActions := function(p,orders,limit)
  local kernels,auts,maps,D,ratios,ord,i,j,Q,T,test,epi,act,r,B,bases;
  kernels:=List([2..5],i->SmallGroup(p^3,i));
  auts:=List(kernels,AutomorphismGroup);
  D:=SmallGroup(p^3,3);
  maps:=List(auts,A->IsomorphismGroups(D,SylowSubgroup(A,p)));
  if fail in maps then ScreenFail("missing Sylow identification"); fi;
  ratios:=[];
  for ord in orders do
    for i in [1..NumberSmallGroups(ord)] do
      B:=SmallGroup(ord,i);
      if NilpotencyClassOfGroup(B)<>3 then continue; fi;
      bases:=[B];
      if ord=16 then Add(bases,DirectProduct(B,ElementaryAbelianGroup(8))); fi;
      for Q in bases do
        T:=MinimalGeneratingSet(Q);
        test:=LncTest(Q,T);
        epi:=GQuotients(B,D)[1];
        if not IsIdenticalObj(B,Q) then epi:=Projection(Q,1)*epi; fi;
        for j in [1..4] do
          act:=epi*maps[j];
          r:=LncSplit(Q,T,test,kernels[j],auts[j],act);
          Add(ratios,r);
        od;
      od;
      if Length(ratios)=limit then break; fi;
    od;
    if Length(ratios)=limit then break; fi;
  od;
  Print("prime ",p," actions ",Length(ratios)," ratios ",Collected(ratios),"\n");
  if Length(ratios)<>limit then ScreenFail("incomplete action sample"); fi;
  return ratios;
end;;

LncControls();
LncOdd:=LncActions(3,[81],16);;
if Minimum(LncOdd)<>9 then ScreenFail("wrong ternary minimum"); fi;
LncBinary:=LncActions(2,[16,32,64],320);;
if Set(LncBinary)<>[4,8,16,32] then
  ScreenFail("wrong binary gain range");
fi;
LncCensus();
ScreenPass();
