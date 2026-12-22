Read("C:/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g16/C6_searchlib.g");;
BuildMetaExt := function(A,h,z,q)
  local F,x,t,e,ez,pcgs,a;
  F:=FreeGroup("x","t");; x:=F.1; t:=F.2;
  pcgs:=Pcgs(A); a:=LogInt(Size(A),2);
  e:=Sum([1..a],i->ExponentsOfPcElement(pcgs,h(A.1))[i]*2^(i-1));
  ez:=Sum([1..a],i->ExponentsOfPcElement(pcgs,z)[i]*2^(i-1));
  return Image(IsomorphismPcGroup(
    F/[x^(2^a),t^-1*x*t*x^((-e) mod 2^a),t^q*x^((-ez) mod 2^a)]));
end;
ERow := function(A,q,builder,label)
  local U,reps,h,zs,z,P,tot,el,hit,m;
  U:=AutomorphismGroup(A); m:=Size(A)*q;
  reps:=Filtered(List(ConjugacyClasses(U),Representative),x->q mod Order(x)=0);
  tot:=0; el:=0; hit:=0;
  for h in reps do
    zs:=CocycleReps(A,h,q);
    for z in zs do
      P:=builder(A,h,z,q); tot:=tot+1;
      if Size(P)<>m then Error("size"); fi;
      if NilpotencyClassOfGroup(P)>=3 and Exponent(Centre(P))=2 and Size(P)/Size(Centre(P))>=16 then
        el:=el+1;
        if AutomorphismGroupPGroup(P).size=m then hit:=hit+1;
          Print("EHIT ",label," class=",NilpotencyClassOfGroup(P)," Z=",AbelianInvariants(Centre(P)),"\n"); fi;
      fi;
    od;
  od;
  Print("EROW ",label," order=",m," pres=",tot," elemZ_eligible=",el," hits=",hit,"\n");
end;
for m in [11,12] do
  for q in [2,4] do for b in [1..3] do
    ERow(AbelianGroup(IsPcGroup,[2^(m-LogInt(q,2)-b),2^b]),q,BuildCyclicExt,[q,m-LogInt(q,2)-b,b]);
  od; od;
  for q in [2,4,8,16] do
    ERow(CyclicGroup(IsPcGroup,2^(m-LogInt(q,2))),q,BuildMetaExt,["meta",q]);
  od;
od;
Print("EDONE\n"); QUIT;

