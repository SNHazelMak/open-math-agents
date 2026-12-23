Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();;
SizeScreen([200,50]);;
VerRow := function(abc)
  local A,U,P,iso,cp,pc,n2,reps,T,res,h,G,s,n,mins,minall,nb;
  A:=AbelianGroup(IsPcGroup,abc); U:=AutomorphismGroup(A);
  iso:=IsomorphismPermGroup(U); P:=Image(iso);
  cp:=Filtered(ConjugacyClasses(P), c->Order(Representative(c))<=2);
  pc:=Image(IsomorphismPcGroup(U));
  n2:=Number(AsSSortedList(pc), x->IsOne(x^2));
  Print("ROW ",abc," |U|=",Size(U)," permclasses=",Length(cp)," sumsizes=",Sum(List(cp,Size))," bruteinv=",n2,"\n");
  if Sum(List(cp,Size))<>n2 then Print("MISMATCH INVOLUTION COUNT\n"); fi;
  reps:=List(cp, c->PreImagesRepresentative(iso,Representative(c)));
  T:=CyclicGroup(IsPcGroup,2); res:=[]; n:=2*Size(A);
  for h in reps do
    G:=SemidirectProduct(T,GroupHomomorphismByImages(T,U,[T.1],[h]),A);
    G:=Image(IsomorphismPcGroup(G));
    if Size(G)<>n then Print("BAD ORDER\n"); fi;
    s:=AutomorphismGroupPGroup(G).size;
    Add(res,[s, Set(Factors(s))=[2], IsOne(h), G]);
  od;
  minall:=Minimum(List(res,r->r[1]));
  nb:=Number(res,r->r[2]);
  Print("ROW ",abc," actions=",Length(res)," binary=",nb," nonbinary=",Length(res)-nb,
        " min=",minall," minbinary=",Minimum(List(Filtered(res,r->r[2]),r->r[1])),
        " minnonbinary=",Minimum(Concatenation([infinity],List(Filtered(res,r->not r[2]),r->r[1]))),
        " nonincreasing=",Number(res,r->r[1]<=n),"\n");
  Print("  nonbinary sizes=",Collected(List(Filtered(res,r->not r[2]),r->r[1])),"\n");
  Print("  sorted sizes (first 12)=",List(res,r->r[1]){[1..Minimum(12,Length(res))]}, "\n");
  Print("  size spectrum=",Collected(List(res,r->r[1])),"\n");
  return res;
end;;
