# Run from g22. Reuse the author's definitions without the long census.
src := StringFile("Lnd3a_check1.g");;
Read(InputTextString(src{[1..PositionSublist(src,"bases2 :=")-1]}));

# Search for *another* section inside C_P(N), by lifting generators of Q.
CentralSection := function(P)
  local pi,N,Q,U,xs,choices,ys,h;
  pi:=Projection(P); N:=Kernel(pi); Q:=Range(pi); U:=Centralizer(P,N);
  xs:=SmallGeneratingSet(Q);
  choices:=List(xs,x->Filtered(Elements(U),y->Image(pi,y)=x));
  for ys in Cartesian(choices) do
    h:=GroupHomomorphismByImages(Q,P,xs,ys);
    if h<>fail and ForAll(xs,x->Image(pi,Image(h,x))=x) and
       IsSubgroup(U,Image(h)) then return h; fi;
  od;
  return fail;
end;;

Check3Group := function(Q)
  local N,A,I,actions,a,H,P,s,D,c,seen,movers,K,R,q,inner;
  N:=SmallGroup(27,3); A:=AutomorphismGroup(N); I:=InnerAutomorphismsAutomorphismGroup(A);
  D:=DerivedSubgroup(Q); actions:=Filtered(AllHomomorphismClasses(Q,A),
    a->IsSubgroup(Kernel(a),D) and Size(Image(a))>1);
  seen:=0; movers:=0;
  for a in actions do
    if Image(a)<>I then continue; fi;
    H:=ForAll(GeneratorsOfGroup(Image(a)),b->ForAll(GeneratorsOfGroup(Centre(N)),z->Image(b,z)=z));
    if not H then Error("expected H"); fi;
    stats:=rec(); TestCover(Q,N,a,H,false); Print("inner test ",IdGroup(Q)," ",stats,"\n");
    if not IsBound(stats.out1OK) or not IsBound(stats.crit3ok) then Error("author test did not complete"); fi;
    seen:=seen+1;
    if not IsBound(stats.outputFequalsN) then
      movers:=movers+1;
      P:=SemidirectProduct(Q,a,N); s:=CentralSection(P);
      if s=fail then Error("no central section"); fi;
      c:=Image(s); K:=Kernel(Projection(P));
      # Intersect setwise stabilizers of the generator fibres to compute R
      # independently of the author's SubgroupProperty test.
      R:=Stabilizer(AutomorphismGroup(P),AsSet(K),OnSets);
      for q in GeneratorsOfGroup(c) do
        R:=Stabilizer(R,AsSet(RightCoset(K,q)),OnSets);
      od;
      for q in GeneratorsOfGroup(c) do
        inner:=InnerAutomorphism(P,q^-1);
        if not ForAll(GeneratorsOfGroup(R),r->inner*r=r*inner) then Error("successor section is not centralizing"); fi;
      od;
      Print("NONFIXED twisted section; alternate input section |Q|=",Size(Q),
        " |image|=",Size(c)," |image cap N|=",Size(Intersection(c,K)),
        " |[image,N]|=",Size(CommutatorSubgroup(c,K)),
        " |<image,N>|=",Size(ClosureGroup(c,K))," |R|=",Size(R),
        " successor centralizing section OK\n");
    fi;
  od;
  Print("Q=",IdGroup(Q)," actions=",Length(actions)," full inner=",seen," twisted noncentral=",movers,"\n");
  if movers<>1 then Error("missing mover control"); fi;
end;;
for i in [7,8] do Check3Group(SmallGroup(81,i)); od;
stats:=rec();
RunBase(SmallGroup(16,7),[SmallGroup(8,3),SmallGroup(4,2)],true);
RunBase(SmallGroup(32,6),[SmallGroup(8,2)],true);
RunBase(SmallGroup(32,8),[SmallGroup(8,4)],true);
Print("RECHECK DONE\n");
QUIT_GAP(0);
