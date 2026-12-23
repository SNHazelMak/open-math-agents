Lpc4Root := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia";
Read(Concatenation(Lpc4Root, "/screenlib.g"));
ScreenSelfTest();
Lpc4Pre := function(lo, hi)
  local i,G,p,Phi,Z,S,W,d,r,s,cl;
  Print("PRE ",[lo,hi],"\n");
  for i in [lo..hi] do
    G:=SmallGroup(256,i);
    p:=2;
    Phi:=FrattiniSubgroup(G);
    Z:=Centre(G);
    S:=Omega(Z,p,1);
    W:=ClosureGroup(S,Phi);
    d:=LogInt(Index(G,Phi),p);
    r:=LogInt(Size(S),p);
    s:=LogInt(Index(W,Phi),p);
    cl:=NilpotencyClassOfGroup(G);
    if cl>=3 and (d-s)*r<8 and ((s=0) or (s=1)) then
      Print("CHEAP ",[256,i]," d=",d," r=",r," s=",s," cl=",cl,"\n");
    fi;
  od;
  Print("PRE DONE ",[lo,hi],"\n");
end;
