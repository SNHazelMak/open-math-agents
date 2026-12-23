Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
IsPPow := function(n,p) return n=1 or (n mod p=0 and Set(Factors(n))=[p]); end;
Scan := function(p,n,range)
  local i,P,r,A,s2,cnt,hits;
  cnt:=0; hits:=0;
  for i in range do
    P:=SmallGroup(p^n,i);
    if IsAbelian(P) then continue; fi;
    if not IsSubset(FrattiniSubgroup(P),Omega(Centre(P),p,1)) then continue; fi;
    cnt:=cnt+1;
    r:=AutomorphismGroupPGroup(P);
    if not IsPPow(r.size,p) then continue; fi;
    hits:=hits+1;
    A:=AutSucc(P);
    if Size(A)<>r.size then Print("SIZEMISMATCH ",[p^n,i],"\n"); fi;
    s2:=AutomorphismGroupPGroup(A).size;
    Print("HIT ",[p^n,i]," cl=",NilpotencyClassOfGroup(P)," Z=",AbelianInvariants(Centre(P)),
      " d=",Rank(P)," |A|/|P|=",r.size/(p^n)," clA=",NilpotencyClassOfGroup(A)," ZA=",AbelianInvariants(Centre(A)),
      " A2pgrp=",IsPPow(s2,p)," |A2|/|A|=",s2/r.size,"\n");
  od;
  Print("SUMMARY ",p^n," ",range[1],"..",range[Length(range)]," tested ",cnt," hits ",hits,"\n");
end;
