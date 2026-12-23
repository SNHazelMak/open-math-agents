SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;
base:="/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O8/";;
F:=FreeGroup("a","b","u");; a:=F.1;; b:=F.2;; u:=F.3;;
Comm2:=function(x,y) return x^-1*y^-1*x*y; end;;
Pool:=[
 a^4,a^8,u^8,u^16,Comm2(a,u)^2,Comm2(a,u)^4,(a*u)^8,Comm2(a,b)^2,
 Comm2(a,b)^4,(a*b^-1)^4,Comm2(a^2,u),Comm2(a,u^2),a^2*u^4,u^4*Comm2(a,b),
 Comm2(Comm2(a,b),u),Comm2(Comm2(a,u),u),Comm2(Comm2(a,u),a),a^4*Comm2(a,u)^2,
 u^4*a^2*b^2,Comm2(a,u)*Comm2(b,u)^-1*a^2,a^2*b^-2*Comm2(a,b),(a*u)^4*u^4,
 Comm2(a^2,b),Comm2(a,b)^2*u^8,a^-2*Comm2(u,a)^2,Comm2(u^2,a)*b^4
];;
w:=a^2;; sig:=z->MappedWord(z,[a,b,u],[b,(a*b)^-1,u*w]);;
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
Ls:=Filtered(AllSubgroups(ZT),L->Size(L)=16 and IsSubset(L,Image(sQ,L)));;
Print("stable-subspaces ",Length(Ls),"\n");
rows:=[];;
for i in [1..Length(Ls)] do
 h:=NaturalHomomorphismByNormalSubgroup(Q,Ls[i]); P:=Image(h);
 M:=Image(h,MQ); N:=Image(h,NQ); im:=EvInv(M); inn:=EvInv(N);
 Add(rows,[EvMatch(im,inn),i,AbelianInvariants(M),AbelianInvariants(N),P,M,N,Size(Centre(M)),Size(Centre(N))]);
od;
Sort(rows,function(x,y) return x[1]>y[1] or (x[1]=y[1] and x[2]<y[2]);end);
Print("TOP\n");
for k in [1..Minimum(12,Length(rows))] do
 r:=rows[k]; Print(k," scoreM=",r[1]," l=",r[2]," Mab=",r[3]," Nab=",r[4]," Z=",[r[8],r[9]],"\n");
 PrintTo(Concatenation(base,"cand_",String(k+1),".g"),
   "# stable sigma-invariant quotient ",r[2],"; MN invariant match ",Float(r[1]),"\n",
   "# M ab=",r[3],", N ab=",r[4],"\n",
   "Candidate:=function() return PcGroupCode(",CodePcGroup(r[5]),",",Size(r[5]),"); end;;\n");
 if r[1]=1 then
  Print("ISO ",IsomorphismGroups(r[6],r[7])<>fail,"\n");
 fi;
od;
QUIT;
