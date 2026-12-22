Read("C:/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();
Read("C:/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g16/C6_searchlib.g");;

A:=AbelianGroup(IsPcGroup,[128,2]); x:=A.1; y:=A.2; q:=32;
h:=GroupHomomorphismByImages(A,A,[x,y],[x^(q+1)*y,x^(2*q)*y]);
if h=fail or Order(h)<>2 then ScreenFail("C4 action"); fi;
P:=BuildCyclicExt(A,h,One(A),2);
H:=PcAut(P);
if Size(P)<>512 or NilpotencyClassOfGroup(P)<>3 then ScreenFail("C4 shape"); fi;
if Exponent(Centre(P))<>64 or Size(P/Centre(P))<>8 then ScreenFail("C4 centre"); fi;
if Size(H)<>Size(P) or NilpotencyClassOfGroup(H)<>2 then ScreenFail("C4 aut"); fi;
if Size(PcAut(H))<>32768 then ScreenFail("C4 tower"); fi;
if NilpotencyClassOfGroup(P)<3 or Exponent(Centre(P))<4 or
   Size(P/Centre(P))<16 then
  Print("NECESSARY-FILTER CONTROL correct: C4 type excluded by |P:Z|=8\n");
else
  ScreenFail("necessary filter control");
fi;
ScreenPass();
