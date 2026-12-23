Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
Print("GAP ",GAPInfo.Version,"\n");
N3Bases := function()
  local n,i,K,Q,S,N,c,ns,a,small;
  c:=0; ns:=0; a:=0; small:=[];
  for n in [2..143] do
    if IsPrimePowerInt(n) then continue; fi;
    for i in [1..NrSmallGroups(n)] do
      K:=SmallGroup(n,i);
      if not IsTrivial(Centre(K)) then continue; fi;
      c:=c+1;
      if n<=127 and IsOddInt(Index(K,DerivedSubgroup(K))) then
        a:=a+1;
        if Size(AutomorphismGroup(K))=n then Error("complete odd abelianization"); fi;
      fi;
      N:=Last(LowerCentralSeries(K));
      Q:=K/N; S:=SylowSubgroup(Q,2);
      if IsAbelian(S) then continue; fi;
      ns:=ns+1;
      if n<9*Size(S) then Error("small-index 2-quotient"); fi;
      Add(small,[[n,i],SafeId(S)]);
    od;
  od;
  Print("centreless through 143=",c,", odd abelianization through 127=",a,
        ", nonabelian Sylow 2 in nilpotent quotient=",ns," ",small,"\n");
  if [c,a,ns]<>[104,14,2] or small<>[[[72,40],[8,3]],[[72,41],[8,4]]] then
    Error("base census");
  fi;
end;
N3Bases();
N3Rows := function()
  local D,s,m,g,b,t,rows,q;
  rows:=[];
  # m+g+b <= 10, b>=2, m=D*s>=6.  Count only lower bounds.
  for D in [2..8] do for s in [2..4] do
    if D=2 and s<4 then continue; fi;
    m:=D*s;
    for b in [2..5] do for g in [0..8] do for t in [1..Minimum(b,m)] do
      if m>2^g*t then continue; fi;
      q:=2*b+Maximum(1,m-t+g);
      if q<=10 then Add(rows,[D,s,m,b,g,t,q]); fi;
    od; od; od;
  od; od;
  Print("[D,s,m,b,g,t,q lower bound] at q<=10: ",rows,"\n");
  if rows<>[[3,2,6,2,2,2,10],[3,2,6,3,1,3,10]] then Error("rows"); fi;
end;
N3Rows();
Print("nondirect bounds by cases=", [2*3^3*3^9,9*8*2^11,9*16*2^10],"\n");
Print("N3 CHECK1 PASS\n");
QUIT_GAP(0);
