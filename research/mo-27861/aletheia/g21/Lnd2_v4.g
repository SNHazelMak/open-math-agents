Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g21/Lnd2_vlib.g");
N:=SmallGroup(16,3); A:=AutomorphismGroup(N);
C:=Subgroup(A,Filtered(AsList(A),a->ForAll(AsList(Centre(N)),z->Image(a,z)=z)));
innset:=Set(List(AsList(N),n->ConjugatorAutomorphism(N,n)));
invs:=Filtered(AsList(C),a->Order(a)=2);
Vs:=Set([]); for a in invs do for b in invs do if a<>b and a*b=b*a then AddSet(Vs,AsSSortedList(Group(a,b))); fi; od; od;
adm:=Filtered(Vs,v->VAdmissible(N,Group(v),innset));
orbs:=Orbits(C,adm,OnSets);
Print("classes=",Length(orbs),"\n");
prof:=[];
for qid in [[8,3],[8,4],[16,3],[16,4],[16,6],[16,11],[16,12],[16,13]] do
  Q:=SmallGroup(qid[1],qid[2]); g:=[];
  for o in orbs do
    els:=Filtered(o[1],a->a<>One(A));
    for x in els do for y in els do if x<>y then
      c:=VCover(Q,x,y,N); r:=VRel(c.P,c.K);
      if not (IsPrimePowerInt(r) and r mod 2=0) then Print("NONBINARY ",qid,r,"\n"); fi;
      Add(g,LogInt(r,2)-4);
    fi; od; od;
  od;
  Print("Q ",qid," Qclass=",NilpotencyClassOfGroup(Q)," Q/Z=",AbelianInvariants(Q/Centre(Q))," gains=",Collected(g),"\n");
  Append(prof,g);
od;
Print("TOTAL covers=",Length(prof)," gains=",Collected(prof),"\n");
# which order-16 groups are class two with Q/Z = C2^2 ?
Print("class2 order16 with Q/Z=C2^2: ",Filtered([1..14],i->NilpotencyClassOfGroup(SmallGroup(16,i))=2 and AbelianInvariants(SmallGroup(16,i)/Centre(SmallGroup(16,i)))=[2,2]),"\n");
Print("class2 order16 all: ",Filtered([1..14],i->NilpotencyClassOfGroup(SmallGroup(16,i))=2),"\n");
QUIT_GAP(0);
