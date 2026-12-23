Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();;
SizeScreen([200,50]);;
Small := function(abc)
  local A,U,T,reps,ids,n,brute,i,G,M,ok,inv,auts;
  A:=AbelianGroup(IsPcGroup,abc); U:=AutomorphismGroup(A); T:=CyclicGroup(IsPcGroup,2);
  reps:=List(Filtered(ConjugacyClasses(U),c->Order(Representative(c))<=2),Representative);
  ids:=Set(reps,h->IdGroup(SemidirectProduct(T,GroupHomomorphismByImages(T,U,[T.1],[h]),A)));
  n:=2*Size(A); inv:=AbelianInvariants(A); brute:=[];
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i); ok:=false;
    for M in MaximalSubgroups(G) do
      if Index(G,M)=2 and IsAbelian(M) and AbelianInvariants(M)=inv and
         ForAny(Difference(AsList(G),AsList(M)),x->Order(x)=2) then ok:=true; break; fi;
    od;
    if ok then Add(brute,i); fi;
  od;
  Print("SMALL ",abc," classes=",Length(reps)," distinct ids=",Length(ids),
        " brute split ids=",Length(brute)," equal=",List(ids,x->x[2])=brute,"\n");
  auts:=List(ids,x->Size(AutSucc(SmallGroup(x))));
  Print("   min aut=",Minimum(auts)," |G|=",n," nonincreasing=",Number(auts,a->a<=n),"\n");
end;;
Small([4,2,2]); Small([8,2,2]); Small([4,4,2]);
Print("DONE\n"); QUIT;
