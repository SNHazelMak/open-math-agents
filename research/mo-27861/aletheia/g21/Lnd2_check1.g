Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([160,100]);

LFixCentre := function(A,N)
  local C,z;
  C:=A;
  for z in GeneratorsOfGroup(Centre(N)) do
    C:=Stabilizer(C,z,function(v,a) return Image(a,v); end);
  od;
  return C;
end;

LDispOK := function(N,x,y)
  local n,d;
  for n in GeneratorsOfGroup(N) do
    d:=n^-1*Image(x,n);
    if d^-1*Image(y,d)<>One(N) then return false; fi;
  od;
  return true;
end;

LRel := function(P,N)
  local B,h,F,act;
  B:=Stabilizer(AutomorphismGroup(P),N,function(U,a) return Image(a,U); end);
  h:=NaturalHomomorphismByNormalSubgroup(P,N);
  F:=Image(h);
  act:=ActionHomomorphism(B,AsList(F),
    function(v,a) return Image(h,Image(a,PreImagesRepresentative(h,v))); end);
  return Kernel(act);
end;

LRunCheck1 := function()
  local no,ni,N,A,C,Inn,cs,cl,V,els,bases,x,y,qi,Q,hq,VQ,vg,av,act,P0,iso,P,kern,R,gain,
        validClasses,covers,noninc,minGain,pByN,struct,validHere;
  validClasses:=0; covers:=0; noninc:=0; minGain:=1000000; pByN:=[];
  for no in [8,16] do
    for ni in [1..NumberSmallGroups(no)] do
      N:=SmallGroup(no,ni);
      if IsAbelian(N) then
        Print("ROW ",[no,ni]," classes=0 covers=0 min=--\n");
        continue;
      fi;
      A:=AutomorphismGroup(N); C:=LFixCentre(A,N);
      Inn:=Subgroup(A,List(GeneratorsOfGroup(N),n->ConjugatorAutomorphism(N,n)));
      cs:=ConjugacyClassesSubgroups(C);
      pByN:=[]; validHere:=0;
      for cl in cs do
        V:=Representative(cl);
        if Size(V)<>4 or AbelianInvariants(V)<>[2,2] then continue; fi;
        els:=Filtered(AsList(V),a->a<>One(V));
        if not ForAll(els,a->not a in Inn) then continue; fi;
        if not ForAll(els,a->ForAll(els,b->LDispOK(N,a,b))) then continue; fi;
        validClasses:=validClasses+1; validHere:=validHere+1;
        bases:=[];
        for x in els do for y in els do
          if x<>y then Add(bases,[x,y]); fi;
        od; od;
        for struct in bases do
          x:=struct[1]; y:=struct[2];
          for qi in [3,4] do
            Q:=SmallGroup(8,qi);
            hq:=NaturalHomomorphismByNormalSubgroup(Q,Centre(Q));
            VQ:=Image(hq); vg:=MinimalGeneratingSet(VQ);
            if Length(vg)<>2 then Error("unexpected quotient"); fi;
            av:=GroupHomomorphismByImages(VQ,A,vg,[x,y]);
            act:=CompositionMapping(av,hq);
            if act=fail then Error("action failed"); fi;
            P0:=SemidirectProduct(Q,act,N);
            iso:=IsomorphismPcGroup(P0);
            P:=Image(iso); kern:=Image(Embedding(P0,2)*iso);
            R:=LRel(P,kern);
            if not IsPGroup(R) or Size(R)<>2^LogInt(Size(R),2) then Error("nonbinary relative group"); fi;
            gain:=LogInt(Size(R),2)-LogInt(Size(N),2);
            covers:=covers+1;
            minGain:=Minimum(minGain,gain);
            Add(pByN,gain);
            if gain<=0 then noninc:=noninc+1; fi;
          od;
        od;
      od;
      Print("ROW ",[no,ni]," validV4=",validHere," gains=",Collected(pByN),"\n");
    od;
  od;
  Print("SUMMARY validV4classes=",validClasses," orderedActions=",validClasses*6,
    " covers=",covers," minimumGain=",minGain," nonincreasing=",noninc,"\n");
  if validClasses<>42 or covers<>504 or minGain<>4 or noninc<>0 then
    Error("check1 totals");
  fi;
  Print("Lnd2 CHECK1 PASS\n");
end;

LRunCheck1();
QUIT_GAP(0);
