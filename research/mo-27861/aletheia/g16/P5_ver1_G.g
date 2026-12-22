Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g16/P5_ver1_data.g");;
VPairs := [
  [16,3,[8,4]], [16,3,[16,2]], [16,3,[32]],
  [32,2,[8,2]], [32,6,[16]], [32,9,[8,2]], [32,9,[16]], [32,24,[16]],
  [64,8,[8]], [64,18,[8]], [64,32,[8]], [64,34,[8]], [64,35,[8]],
  [64,67,[8]], [64,90,[8]], [64,91,[8]], [64,99,[8]], [64,123,[8]],
  [128,2,[4,2]], [128,65,[4]], [128,75,[4]] ];;
# independent Schur cover via SchurCover (fp) and a searched kernel
VCover := function(I)
  local F,C,ZD,cands,K,m;
  F:=SchurCover(I); C:=Image(IsomorphismPcGroup(F));
  m:=Product(AbelianInvariantsMultiplier(I));
  if Size(C)<>Size(I)*m then Error("cover size"); fi;
  ZD:=Intersection(Centre(C),DerivedSubgroup(C));
  cands:=Filtered(NormalSubgroups(ZD),K->Size(K)=m and IdGroup(C/K)=IdGroup(I));
  if cands=[] then Error("no kernel"); fi;
  return [C,cands[1]];
end;;
VG := function(I,Z)
  local cc,C,K,hom,Q,kg,zl,invs,comms,count,imgs,lam,b,ok,y,cnt;
  cc:=VCover(I); C:=cc[1]; K:=cc[2];
  hom:=NaturalHomomorphismByNormalSubgroup(C,K); Q:=Image(hom);
  kg:=IndependentGeneratorsOfAbelianGroup(K);
  invs:=Filtered(AsList(Centre(Q)),x->Order(x)=2);
  comms:=List(invs,x->List(GeneratorsOfGroup(C),y->Comm(PreImagesRepresentative(hom,x),y)));
  count:=0;
  for imgs in Cartesian(List(kg,k->Filtered(AsList(Z),z->Order(k) mod Order(z)=0))) do
    lam:=GroupHomomorphismByImages(K,Z,kg,imgs);
    if lam=fail then Error("lam"); fi;
    if ForAll(comms,cl->ForAny(cl,c->Image(lam,c)<>One(Z))) then count:=count+1; fi;
  od;
  return count;
end;;
for a in [1..21] do
  pp:=VPairs[a]; I:=SmallGroup(pp[1],pp[2]); Zab:=AbelianGroup(pp[3]);
  q:=Size(AutomorphismGroup(I))*Size(AutomorphismGroup(Zab));
  g:=VG(I,Zab);
  data:=Filtered(V1Data,x->x[1]=a);
  mass:=Sum(data,x->q/x[5]);
  # nonisomorphism with a different invariant set
  gs:=List(data,x->PcGroupCode(x[4],pp[1]*Product(pp[3])));
  keys:=List([1..Length(gs)],i->[data[i][5],Collected(List(AsList(gs[i]),Order)),CharacterDegrees(gs[i]),
      List(LowerCentralSeries(gs[i]),Size),AbelianInvariants(Centre(DerivedSubgroup(gs[i]))),
      Collected(List(NormalSubgroups(gs[i]),N->[Size(N),AbelianInvariants(N)]))]);
  tests:=0; iso:=0;
  for i in [1..Length(gs)] do for j in [i+1..Length(gs)] do
    if keys[i]=keys[j] then tests:=tests+1; if IsomorphismGroups(gs[i],gs[j])<>fail then iso:=iso+1; Print("ISO ",a," ",data[i][2]," ",data[j][2],"\n"); fi; fi;
  od; od;
  Print("G ",a," g=",g," mass=",mass," types=",Length(data)," isotests=",tests," iso=",iso, " ok=",g=mass and iso=0,"\n");
od;
Print("V2DONE\n");
QUIT;


