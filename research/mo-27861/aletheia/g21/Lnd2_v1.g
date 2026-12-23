Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g21/Lnd2_vlib.g");
tot:=0; totgen:=0; covers:=0; allg:=[]; reps16_3:=[];
for no in [8,16] do for ni in [1..NumberSmallGroups(no)] do
  N:=SmallGroup(no,ni);
  if IsAbelian(N) then continue; fi;
  A:=AutomorphismGroup(N);
  C:=Filtered(AsList(A),a->ForAll(AsList(Centre(N)),z->Image(a,z)=z));
  C:=Subgroup(A,C);
  innset:=Set(List(AsList(N),n->ConjugatorAutomorphism(N,n)));
  invs:=Filtered(AsList(C),a->Order(a)=2);
  Vs:=Set([]);
  for a in invs do for b in invs do
    if a<>b and a*b=b*a then AddSet(Vs,AsSSortedList(Group(a,b))); fi;
  od; od;
  Vs:=List(Vs,v->Group(v));
  adm:=Filtered(Vs,v->VAdmissible(N,v,innset));
  admg:=Filtered(Vs,v->VGenOnly(N,v,innset));
  orbs:=Orbits(C,List(adm,v->AsSSortedList(v)),OnSets);
  orbsg:=Orbits(C,List(admg,v->AsSSortedList(v)),OnSets);
  tot:=tot+Length(orbs); totgen:=totgen+Length(orbsg);
  gains:=[];
  for o in orbs do
    V:=Group(o[1]);
    if [no,ni]=[16,3] then Add(reps16_3,V); fi;
    els:=Filtered(o[1],a->a<>One(V));
    for x in els do for y in els do if x<>y then
      for qi in [3,4] do
        c:=VCover(SmallGroup(8,qi),x,y,N);
        r:=VRel(c.P,c.K);
        if not IsPrimePowerInt(r) or r mod 2<>0 then Print("NONBINARY ",r,"\n"); fi;
        Add(gains,LogInt(r,2)-LogInt(Size(N),2)); covers:=covers+1;
      od;
    fi; od; od;
  od;
  Print("ROW ",[no,ni]," |C|=",Size(C)," V4s=",Length(Vs)," admFull=",Length(adm)," orbitsFull=",Length(orbs),
    " orbitsGenOnly=",Length(orbsg)," gains=",Collected(gains),"\n");
  Append(allg,gains);
od; od;
Print("TOTAL orbitsFull=",tot," orbitsGenOnly=",totgen," covers=",covers," gains=",Collected(allg),"\n");
QUIT_GAP(0);
