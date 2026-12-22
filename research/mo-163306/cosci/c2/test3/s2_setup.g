SizeScreen([4000,24]);;
Skip1:=true;;
Read("cosci/c2/gen1/hybrid.g");;
B:=P1;; pc:=Pcgs(B);;
idx:=Filtered([1..Length(cls1)],i->res1[i]<>fail and res1[i][1]=8 and res1[i][2]=false);;
L0:=Representative(cls1[idx[1]]);;
S:=RightCosets(Q1,L0);; n:=Length(S);;
F:=GF(2);; V:=IdentityMat(n,F);;
U:=List([2..n],i->V[1]+V[i]);;
PermMat:=g->List(S,s->V[Position(S,s*g)]);;
ModMatP:=function(T) return List(U,u->SolutionMat(U,u*T)); end;;
ModMat:=g->ModMatP(PermMat(g));;
mats:=List(pc,g->ModMat(Image(pr1,g)));;
Lm:=GModuleByMats(mats,F);;
# phi on B-level
ph:=ph1;;
Print("phi bijective ",IsBijective(ph),"\n");
# theta: bijection beta of S with beta(s*m)=beta(s)*phq(m)
beta:=[];;
for O in OrbitsDomain(mn1,S,OnRight) do
  s0:=O[1]; st:=Image(phq1,Stabilizer(mn1,s0,OnRight));
  cand:=First(S,t->Stabilizer(nn1,t,OnRight)=st and ForAll(O,x->true) and not ForAny(beta,b->b[2]=Position(S,t)));
  for x in O do
    m:=RepresentativeAction(mn1,s0,x,OnRight);
    Add(beta,[Position(S,x),Position(S,cand*Image(phq1,m))]);
  od;
od;;
Print("beta size ",Length(Set(List(beta,b->b[2]))),"\n");
BP:=List([1..n],i->V[First(beta,b->b[1]=i)[2]]);;
Theta:=ModMatP(BP);;
okT:=ForAll(GeneratorsOfGroup(M1),m->Theta^-1*ModMat(Image(pr1,m))*Theta=ModMat(Image(pr1,Image(ph,m))));;
Print("theta equivariant ",okT,"\n");
mpc:=Pcgs(M1);; k:=Length(mpc);;
npc:=List(mpc,x->Image(ph,x));;
# relators: list of [type, i, j, exps]
rels:=[];;
for i in [1..k] do Add(rels,[i,0,ExponentsOfPcElement(mpc,mpc[i]^2)]); od;
for i in [1..k] do for j in [1..i-1] do Add(rels,[i,j,ExponentsOfPcElement(mpc,mpc[i]^mpc[j])]); od; od;
Print("relators ",Length(rels),"\n");
EvalRel:=function(g,r)
  local lhs,rhs;
  if r[2]=0 then lhs:=g[r[1]]^2; else lhs:=g[r[1]]^g[r[2]]; fi;
  rhs:=Product([1..k],t->g[t]^r[3][t]);
  return lhs*rhs^-1;
end;;
tc:=TwoCohomology(B,Lm);;
Zb:=BasisVectors(Basis(Source(tc.cohom)));;
Print("Z2 dim ",Length(Zb)," H2 dim ",Dimension(Range(tc.cohom)),"\n");
nB:=Length(pc);; dL:=Lm.dimension;;
SecE:=function(epc,b) local e; e:=ExponentsOfPcElement(pc,b); return Product([1..nB],i->epc[i]^e[i]); end;;
Lco:=function(epc,x) local e; e:=ExponentsOfPcElement(epc,x); if not IsZero(e{[1..nB]}) then Error("not in L"); fi; return e{[nB+1..nB+dL]}*One(F); end;;
TVec:=function(E)
  local epc,gm,gn,tm,tn;
  epc:=Pcgs(E);
  gm:=List(mpc,x->SecE(epc,x)); gn:=List(npc,x->SecE(epc,x));
  tm:=Concatenation(List(rels,r->Lco(epc,EvalRel(gm,r))*Theta));
  tn:=Concatenation(List(rels,r->Lco(epc,EvalRel(gn,r))));
  return tm-tn;
end;;
E0:=Extension(B,Lm,Zero(Zb[1]));;
epc0:=Pcgs(E0);;
Print("|E0| ",Size(E0)," action check ",ForAll([1..nB],i->ForAll([1..dL],a->Lco(epc0,epc0[nB+a]^epc0[i])=mats[i][a])),"\n");
# coboundary directions on N side
gn0:=List(npc,x->SecE(epc0,x));;
base0:=Concatenation(List(rels,r->Lco(epc0,EvalRel(gn0,r))));;
Del:=[];;
for i in [1..k] do for a in [1..dL] do
  g:=ShallowCopy(gn0); g[i]:=g[i]*epc0[nB+a];
  Add(Del,Concatenation(List(rels,r->Lco(epc0,EvalRel(g,r))))-base0);
od; od;
Print("Delta rank ",RankMat(Del),"\n");
t0:=Runtime();;
W:=List(Zb,z->TVec(Extension(B,Lm,z)));;
Print("W computed time ",Runtime()-t0," rank ",RankMat(W),"\n");
# linearity check
zz:=Zb[3]+Zb[17]+Zb[50];; Print("linearity ",TVec(Extension(B,Lm,zz))=W[3]+W[17]+W[50],"\n");
ns:=NullspaceMat(Concatenation(W,Del));;
Csp:=List(ns,v->v{[1..Length(Zb)]});;
Csp:=Filtered(TriangulizedMat(Csp),v->not IsZero(v));;
Ccoc:=List(Csp,a->a*Zb);;
Print("compatible cocycle dim ",Length(Ccoc),"\n");
img:=List(Ccoc,c->ImagesRepresentative(tc.cohom,c));;
Print("compatible H2 dim ",RankMat(img),"\n");
SaveWorkspace("cosci/c2/test3/ws_s2.ws");
QUIT;
