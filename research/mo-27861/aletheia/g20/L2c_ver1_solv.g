Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();;
SizeScreen([200,50]);;
# Cross-check autpgrp against GAP library AutomorphismGroupNilpotentGroup on minimizers of rows 1,3 (order 2048)
Cross := function(abc,target)
  local A,U,T,reps,h,G,s,t,c;
  A:=AbelianGroup(IsPcGroup,abc); U:=AutomorphismGroup(A); T:=CyclicGroup(IsPcGroup,2);
  reps:=List(Filtered(ConjugacyClasses(U),c->Order(Representative(c))<=2),Representative);
  c:=0;
  for h in reps do
    G:=Image(IsomorphismPcGroup(SemidirectProduct(T,GroupHomomorphismByImages(T,U,[T.1],[h]),A)));
    s:=AutomorphismGroupPGroup(G).size;
    if s=target and c<3 then
      c:=c+1;
      t:=AutomorphismGroupSolvableGroup(G); if t=fail then t:=Size(AutomorphismGroup(Image(SmallerDegreePermutationRepresentation(Image(IsomorphismPermGroup(G)))))); else t:=Size(t); fi;
      Print("CROSS ",abc," autpgrp=",s," second=",t," agree=",s=t,"\n");
    fi;
  od;
end;;
Cross([128,4,2],16384);
Cross([64,8,2],32768);
Print("DONE\n"); QUIT;
