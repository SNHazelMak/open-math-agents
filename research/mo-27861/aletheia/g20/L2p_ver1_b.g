Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g20/L2p_ver1_lib.g");;
bad:=0;
for Ez in [4,8,16,32,64,128] do for m in [2,4,8,16,32,64] do
  if m<=Ez and m^2*Ez<=2^13 then
    P:=ModelM(Ez,m);
    ZP:=Centre(P);
    if Size(ZP)<>Ez or not IsCyclic(ZP) or NilpotencyClassOfGroup(P)<>2 then bad:=bad+1; Print("BAD model\n"); fi;
    A:=AutSucc(P);
    ez:=Exponent(Centre(A)); eab:=Maximum(AbelianInvariants(A));
    Print("Ez=",Ez," m=",m," |P|=",Size(P)," |A|=",Size(A)," pred=",m^3*Ez/2," expZA=",ez," expAb=",eab," pred=",Maximum(2,Ez/4),"\n");
    if Size(A)<>m^3*Ez/2 or eab<>Maximum(2,Ez/4) or (ez=Ez)<>(m>=4) or ez>Ez then bad:=bad+1; Print("BAD\n"); fi;
  fi; od; od;
Print("bad=",bad,"\n");
if bad=0 then Print("VER B PASS\n"); else Print("VER B FAIL\n"); fi;
QUIT;
