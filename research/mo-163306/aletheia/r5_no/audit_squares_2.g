SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
AssertR5:=function(cond) if not cond then Error("square assertion failed"); fi; end;;
PowR5:=X->Agemo(X,2,1);;
for i in [3,4] do
  L:=SmallGroup(8,i); S:=SylowSubgroup(AutomorphismGroup(L),2);
  Print("order-8 test ",IdGroup(L)," |Syl2(Aut)|=",Size(S)," derived order=",Size(DerivedSubgroup(S)),
        " |Inn|=",Index(L,Centre(L)),"\n");
od;

cntR5:=rec(groups:=0,pairs:=0,rank2:=0,proper:=0,nonab:=0,fullrank:=0);;
startR5:=Runtime();;
TestX:=function(X)
  local Q,ns,H,F,T,R,cos,imgs,v,sub,cap;
  cap:=0;
  Q:=PowR5(X);
  if IsTrivial(Q) or not IsCyclic(Q) then return; fi;
  cntR5.groups:=cntR5.groups+1;
  ns:=Filtered(NormalSubgroups(X),h->Size(h)>=4 and Index(X,h)<=16);
  if IsAbelian(X) and RankPGroup(X)<=3 then
    sub:=Filtered(ns,h->RankPGroup(h)=3);
    AssertR5(Length(sub)=Length(Set(List(sub,Size))) and ForAll(sub,h->IsCyclic(X/h)));
    cntR5.fullrank:=cntR5.fullrank+Length(sub);
  fi;
  ns:=Filtered(ns,h->RankPGroup(h)<=2 and not IsTrivial(PowR5(h))
               and IsSubset(h,DerivedSubgroup(X)) and IsSubset(PowR5(h),CommutatorSubgroup(X,h)));
  for H in ns do
    for F in ns do
      if Size(H)<>Size(F) or RankPGroup(H)<>RankPGroup(F) then continue; fi;
      T:=PowR5(H); R:=ClosureGroup(H,F);
      if Index(X,R)>4 or not IsSubset(R,Q) then continue; fi;
      if cap>=20 or Runtime()-startR5>200000 then return; fi;
      cap:=cap+1;
      cntR5.pairs:=cntR5.pairs+1;
      if not IsAbelian(X) then cntR5.nonab:=cntR5.nonab+1; fi;
      AssertR5(T=PowR5(F) and PowR5(R)=T and IsSubset(T,CommutatorSubgroup(X,R)));
      cos:=List(RightCosets(X,R),Representative);
      for v in cos do
        AssertR5(PowR5(ClosureGroup(F,v))=ClosureGroup(T,v^2) and PowR5(ClosureGroup(R,v))=ClosureGroup(T,v^2));
      od;
      if Length(cos)=4 then
        cntR5.rank2:=cntR5.rank2+1;
        imgs:=List(Filtered(cos,z->not z in R),z->z^2 in T);
        AssertR5(true in imgs);
        if false in imgs then cntR5.proper:=cntR5.proper+1; fi;
      fi;
    od;
  od;
end;;
for n in [16,32,64,128,256] do
  if n<=64 then ids:=[1..NrSmallGroups(n)];
  elif n=128 then ids:=Union([1,12..2322],[1..20]);
  else ids:=Union([1,251..56001],[1..20]); fi;
  for i in ids do
    if Runtime()-startR5>200000 then Print("budget reached n=",n," i=",i,"\n"); break; fi;
    TestX(SmallGroup(n,i));
  od;
  Print("cumulative to ",n," ",cntR5,"\n");
od;
for n in [8,16,32,64] do TestX(AbelianGroup([n,2,2])); od;
Print("done ",cntR5,"\n");
QUIT;
