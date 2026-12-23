Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([180,100]);

Lnc3Rel := function(A,P,N)
  local B,h,F,act;
  B:=Stabilizer(A,N,function(U,a) return Image(a,U); end);
  h:=NaturalHomomorphismByNormalSubgroup(P,N);
  F:=Image(h);
  act:=ActionHomomorphism(B,AsList(F),
    function(v,a)
      return Image(h,Image(a,PreImagesRepresentative(h,v)));
    end);
  return Kernel(act);
end;

Lnc3TargetBases := function(p,maxe)
  local e,i,Q,b;
  b:=[];
  for e in [3..maxe] do
    for i in [1..NumberSmallGroups(p^e)] do
      Q:=SmallGroup(p^e,i);
      if not IsAbelian(Q) and NilpotencyClassOfGroup(Q)>=3 then
        Add(b,[p^e,i,IdGroup(Q)]);
      fi;
    od;
  od;
  return b;
end;

Lnc3KillsDerived := function(Q,H,h)
  local q;
  for q in Elements(DerivedSubgroup(Q)) do
    if Image(h,q)<>One(H) then return false; fi;
  od;
  return true;
end;

Lnc3PrimeMoverCount := function(P,K,S)
  local x,n,c;
  c:=0;
  for x in Elements(DerivedSubgroup(S)) do
    for n in GeneratorsOfGroup(K) do
      if Comm(x,n)<>One(P) then c:=c+1; break; fi;
    od;
  od;
  return c;
end;

Lnc3Scan := function(p,srcE,targetMaxE)
  local src,targets,targetIds,i,P,good,K,F,id,ni,A,R,rs,noninc,
        minGain,gains,baseProfile,cand,disp;
  src:=p^srcE;
  targets:=Lnc3TargetBases(p,targetMaxE);
  targetIds:=List(targets,t->t[3]);
  noninc:=[]; gains:=[]; baseProfile:=[]; cand:=0; minGain:=1000000;
  Print("TARGETS p=",p," through ",p^targetMaxE,": ",targets,"\n");
  for i in [1..NumberSmallGroups(src)] do
    P:=SmallGroup(src,i);
    good:=[];
    for K in NormalSubgroups(P) do
      ni:=Index(P,K);
      if ni<=p^2 or ni>=src then continue; fi;
      F:=P/K;
      id:=IdGroup(F);
      if id in targetIds then Add(good,[K,id]); fi;
    od;
    if Length(good)=0 then continue; fi;
    A:=AutomorphismGroup(P);
    Print("SOURCE ",[src,i]," matchingKernels=",Length(good),"\n");
    for disp in good do
      K:=disp[1]; id:=disp[2]; R:=Lnc3Rel(A,P,K); rs:=Size(R);
      cand:=cand+1;
      minGain:=Minimum(minGain,LogInt(rs,p)-LogInt(Size(K),p));
      Add(gains,LogInt(rs,p)-LogInt(Size(K),p));
      Add(baseProfile,[id,IsPGroup(R),LogInt(rs,p)-LogInt(Size(K),p)]);
      if rs<=Size(K) then Add(noninc,[IdGroup(P),id,Size(K),rs,Factors(rs)]); fi;
    od;
  od;
  Print("SUMMARY p=",p," source=",src," targets=",Length(targets),
    " covers=",cand," minGain=",minGain," gains=",Collected(gains),
    " nonincreasing=",Length(noninc),"\n");
  Print("BASEPROFILE ",Collected(baseProfile),"\n");
  Print("NONINCREASING ",noninc,"\n");
  return rec(covers:=cand,minGain:=minGain,noninc:=noninc);
end;
