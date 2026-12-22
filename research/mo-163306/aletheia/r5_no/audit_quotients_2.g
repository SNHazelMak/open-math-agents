SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Candidate:=fail;;
Read("../../evolve/evaluate.g");;
SQ5:=X->Agemo(DerivedSubgroup(X),2,1);;
AuditQuot:=function(name)
  local P,X,T,f,V,Ms,inv,tt,tr,j,Mi,Ni,M,N,D,C,GS,Gs,h,i,cin,out,odd,ord,ivs,k,cn,mks,cols,seen,ids,cache,key,x,y,t,stat,axis;
  Read(Concatenation("../../evolve/cands/",name,".g"));
  P:=Candidate(); X:=DerivedSubgroup(P); T:=SQ5(P);
  if not IsAbelian(X) or not IsCyclic(T) then Error("ambient structure"); fi;
  f:=NaturalHomomorphismByNormalSubgroup(P,T);
  Ms:=EvKernelsToC4(P); inv:=List(Ms,EvInv); tt:=EvTriples(P);
  cache:=[]; mks:=[]; cols:=[];
  for tr in tt[2] do
    N:=tr[1]; if IsAbelian(N) then continue; fi;
    Ni:=EvInv(N);
    for j in Positions(inv,Ni) do
      M:=Ms[j]; if ClosureGroup(M,N)<>P then continue; fi;
      if SQ5(M)<>T or SQ5(N)<>T then Error("bad kernel squares"); fi;
      D:=Intersection(M,N); C:=Centralizer(M,D);
      GS:=List(tr[2],i->tt[1][i]);
      if not ForAll(GS,g->SQ5(g)=T) then Error("bad overgroup squares"); fi;
      odd:=PositionProperty(GS,g->IsSubset(g,C));
      if odd=fail or Index(ClosureGroup(C,D),D)<>2 then Error("missing line"); fi;
      for i in tr[2] do
        if not IsBound(cache[i]) then
          h:=Image(f,tt[1][i]);
          cache[i]:=[Number(Elements(h),z->Order(z)<=2),Number(Elements(h),z->Order(z)<=4),AbelianInvariants(h),
             AbelianInvariants(FrattiniSubgroup(h)),List(LowerCentralSeries(h),Size)];
        fi;
      od;
      k:=Image(f,D); Mi:=Image(f,M);
      cn:=Index(ClosureGroup(k,Centralizer(Mi,k)),k);
      ord:=Concatenation([tr[2][odd]],Difference(tr[2],[tr[2][odd]]));
      y:=First(GeneratorsOfGroup(Centralizer(Mi,k)),z->not z in k);
      x:=First(GeneratorsOfGroup(Mi),z->not z in ClosureGroup(k,y));
      t:=First(GeneratorsOfGroup(Image(f,N)),z->not z^2 in k);
      stat:=List([k,RightCoset(k,x),RightCoset(k,y),RightCoset(k,x*y),RightCoset(k,t),RightCoset(k,t^2),RightCoset(Centre(k),y)],
            U->List([2,4],b->Number(Elements(U),z->z^b=One(Image(f)))));
      Add(cols,[NilpotencyClassOfGroup(Image(f)),Size(DerivedSubgroup(k)),stat]);
      Add(mks,[cn,NilpotencyClassOfGroup(Mi),List(ord,i->cache[i])]);
    od;
  od;
  Print(name," P'=",AbelianInvariants(X)," |T|=",Size(T)," |P/T|=",Size(Image(f)),
      " marked pairs=",Length(mks)," collected (centralizer image, class M/T, root counts and invariants odd first): ",Collected(mks),"\n");
  Print("  class P/T, |(D/T)'|, [2,4] roots in D,xD,yD,xyD,tD,t^2D,yZ(D): ",Collected(cols),"\n");
end;;
for name in ["g9_A1","g9_B1","g10_B2","g10_A1"] do AuditQuot(name); od;
Print("done\n");
QUIT;
