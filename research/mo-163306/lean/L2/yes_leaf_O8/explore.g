SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;
F:=FreeGroup("a","b","u");; a:=F.1;; b:=F.2;; u:=F.3;;
Comm2:=function(x,y) return x^-1*y^-1*x*y; end;;
Pool:=[
 a^4,a^8,u^8,u^16,Comm2(a,u)^2,Comm2(a,u)^4,(a*u)^8,Comm2(a,b)^2,
 Comm2(a,b)^4,(a*b^-1)^4,Comm2(a^2,u),Comm2(a,u^2),a^2*u^4,u^4*Comm2(a,b),
 Comm2(Comm2(a,b),u),Comm2(Comm2(a,u),u),Comm2(Comm2(a,u),a),a^4*Comm2(a,u)^2,
 u^4*a^2*b^2,Comm2(a,u)*Comm2(b,u)^-1*a^2,a^2*b^-2*Comm2(a,b),(a*u)^4*u^4,
 Comm2(a^2,b),Comm2(a,b)^2*u^8,a^-2*Comm2(u,a)^2,Comm2(u^2,a)*b^4
];;
w:=a^2;;
sig:=z->MappedWord(z,[a,b,u],[b,(a*b)^-1,u*w]);;
orb:=z->[z,sig(z),sig(sig(z))];;
rels:=Concatenation(Concatenation(List(Pool{[23,5,2,19,9,4]},orb)),[a^8,u^16]);;
Q0:=F/rels;; ep:=EpimorphismPGroup(Q0,2,4);; Q:=Image(ep);;
qa:=Image(ep,Q0.1); qb:=Image(ep,Q0.2); qu:=Image(ep,Q0.3);;
sQ:=GroupHomomorphismByImages(Q,Q,[qa,qb,qu],[qb,(qa*qb)^-1,qu*qa^2]);;
C4:=CyclicGroup(IsPcGroup,4);; c4:=MinimalGeneratingSet(C4)[1];;
V4:=ElementaryAbelianGroup(IsPcGroup,4);; v4:=MinimalGeneratingSet(V4);;
phi:=GroupHomomorphismByImages(Q,C4,[qa,qb,qu],[c4^2,One(C4),c4]);;
nu:=GroupHomomorphismByImages(Q,V4,[qa,qb,qu],[v4[1],v4[2],One(V4)]);;
MQ:=Kernel(phi); NQ:=Kernel(nu);
T:=Intersection(MQ,Image(sQ,MQ),Image(sQ,Image(sQ,MQ)));
ZT:=Omega(Intersection(Centre(Q),T),2,1);
Print("Q=",Size(Q)," sigma=",IsBijective(sQ)," Z=",Size(ZT)," dZ=",Length(MinimalGeneratingSet(ZT))," M=",AbelianInvariants(MQ)," N=",AbelianInvariants(NQ),"\n");
Print("T=",Size(T)," Mquot=",AbelianInvariants(MQ)," Nquot=",AbelianInvariants(NQ),"\n");
Print("CENTRAL_GENS\n");
for x in MinimalGeneratingSet(ZT) do Print(x," order=",Order(x),"\n"); od;
