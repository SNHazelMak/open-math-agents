# O8_stage2: filters (F5),(F6),(F7) on a list of cheap candidates [m,i,z]; one output line per pair.
S2Mul:=[];; S2Aut:=[];; S2Cd:=[];;
Stage2:=function(p,Q,list)
  local pr,m,i,z,I,key,mul,ar,zi,s,raw,cd,R,res,t,surv,pos;
  surv:=[];
  for pr in list do
    m:=pr[1]; i:=pr[2]; z:=pr[3]; t:=Runtime();
    I:=SmallGroup(p^m,i); key:=[m,i];
    zi:=AbelianInvariants(Centre(I));
    pos:=Position(List(S2Mul,x->x[1]),key);
    if pos=fail then mul:=AbelianInvariantsMultiplier(I); Add(S2Mul,[key,mul]); else mul:=S2Mul[pos][2]; fi;
    if Maximum(Concatenation([1],mul))<Maximum(Concatenation([1],zi)) then
      Print("S2 ",[p^m,i,z]," F5-killed mul=",mul," ms=",Runtime()-t,"\n"); continue; fi;
    raw:=HomCount(mul,z);
    pos:=Position(List(S2Aut,x->x[1]),key);
    if pos=fail then ar:=Size(AutomorphismGroup(I)); Add(S2Aut,[key,ar]); else ar:=S2Aut[pos][2]; fi;
    s:=ar*AutZSize(z);
    if s>=p^Q*raw then
      Print("S2 ",[p^m,i,z]," F6-killed s=",s," raw=",raw," ms=",Runtime()-t,"\n"); continue; fi;
    pos:=Position(List(S2Cd,x->x[1]),key);
    if pos=fail then
      res:=CALL_WITH_CATCH(CoverDataP,[p,I,mul]);
      if res[1]<>true then Print("S2 ",[p^m,i,z]," UNDECIDED\n"); Add(surv,[m,i,z,"undecided"]); continue; fi;
      cd:=res[2]; Add(S2Cd,[key,cd]);
    else cd:=S2Cd[pos][2]; fi;
    R:=GoodCountP(p,cd,z);
    if s>p^Q*R then
      Print("S2 ",[p^m,i,z]," F7-killed s=",s," R=",R," mul=",mul," ms=",Runtime()-t,"\n"); continue; fi;
    Print("S2 ",[p^m,i,z]," SURVIVOR s=",s," R=",R," mul=",mul," equality=",s=p^Q*R,"\n");
    Add(surv,[m,i,z,s,R]);
  od;
  Print("S2SUMMARY tested ",Length(list)," survivors ",surv,"\n");
  return surv;
end;;
