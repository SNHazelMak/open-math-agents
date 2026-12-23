Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g21/Lnd2_vlib.g");
Brute := function(P,K)
  local mgs,kl,cnt,tup,h,iter;
  mgs:=MinimalGeneratingSet(P); kl:=AsList(K); cnt:=0;
  Print("d(P)=",Length(mgs),"\n");
  iter:=IteratorOfCartesianProduct(List(mgs,g->kl));
  for tup in iter do
    h:=GroupHomomorphismByImages(P,P,mgs,List([1..Length(mgs)],i->mgs[i]*tup[i]));
    if h<>fail and IsBijective(h) then cnt:=cnt+1; fi;
  od;
  return cnt;
end;
N:=SmallGroup(16,3); f:=Pcgs(N);
x:=GroupHomomorphismByImages(N,N,AsList(f),[f[1]*f[3],f[2]*f[4],f[3],f[4]]);
y:=GroupHomomorphismByImages(N,N,AsList(f),[f[1]*f[3]*f[4],f[2],f[3],f[4]]);
c:=VCover(SmallGroup(8,3),x,y,N);
Print("seed-type cover id=",IdGroup(c.P)," VRel=",VRel(c.P,c.K)," brute=",Brute(c.P,c.K),"\n");
c:=VCover(SmallGroup(8,4),x,y,N);
Print("Q8 cover id=",IdGroup(c.P)," VRel=",VRel(c.P,c.K)," brute=",Brute(c.P,c.K),"\n");
QUIT_GAP(0);
