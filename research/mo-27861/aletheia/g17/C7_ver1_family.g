Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();;
# Independent: build (1) directly as FP group, a,b,t
Pm := function(m)
  local F,a,b,t,q,G,iso,P;
  q:=2^(m-2);
  F:=FreeGroup("a","b","t");; a:=F.1; b:=F.2; t:=F.3;
  G:=F/[a^(4*q),b^2,t^2,Comm(a,b),t^-1*a*t*(a^(q+1)*b)^-1,t^-1*b*t*(a^(2*q)*b)^-1];
  iso:=IsomorphismPcGroup(G); P:=Image(iso);
  return [P,Image(iso,G.1),Image(iso,G.2),Image(iso,G.3)];
end;;
for m in [4..9] do
  q:=2^(m-2); L:=Pm(m); P:=L[1]; a:=L[2]; b:=L[3]; t:=L[4];
  cenz:=Centre(P); D:=DerivedSubgroup(P);
  ok:= Size(P)=16*q and NilpotencyClassOfGroup(P)=3 and IsCyclic(cenz) and Size(cenz)=2*q
       and cenz=Group(a^2*b) and D=Group(a^q*b) and Order(a^q*b)=4
       and LowerCentralSeries(P)[3]=Group(a^(2*q)) and Centralizer(P,D)=Group(a,b);
  A:=AutSucc(P);
  W:=DirectProduct(DihedralGroup(IsPcGroup,8),CyclicGroup(IsPcGroup,q),CyclicGroup(IsPcGroup,2));
  isoW:= IsomorphismGroups(A,W)<>fail;
  self:= IsomorphismGroups(A,P)<>fail;
  A2:=AutSucc(A);
  Print("V m=",m," struct=",ok," |P|=",Size(P)," |Aut|=",Size(A)," AutIsoD8xCqxC2=",isoW,
        " AutIsoP=",self," clAut=",NilpotencyClassOfGroup(A)," |Aut2|=",Size(A2)," =1024q:",Size(A2)=1024*q,"\n");
  if m=7 then
    Print("ISO512_2014 ",IsomorphismGroups(P,SmallGroup(512,2014))<>fail,
          " others: ",IsomorphismGroups(P,SmallGroup(512,2013))<>fail,IsomorphismGroups(P,SmallGroup(512,2015))<>fail,"\n");
  fi;
od;
# edge m=3 (q=2) not covered by claim
L:=Pm(3); Print("m=3 size=",Size(L[1])," aut=",Size(AutomorphismGroup(L[1])),"\n");
QUIT_GAP(0);;
