Read("cosci/c2/test3/s5_lib.g");;
Gs:=OurG(B1);;
Lift:=function(E,X) local epc,Ls; epc:=Pcgs(E); Ls:=Subgroup(E,epc{[nB+1..nB+dL]}); return ClosureGroup(Ls,List(GeneratorsOfGroup(X),x->SecE(epc,x))); end;;
LB:=NullspaceMat(TransposedMat(Concatenation(List(mats,m->m-One(m)))));;
Print("dim L_B^* ",Length(LB),"\n");
fs:=List(LB,f->f);;   # functionals as vectors: f(l) = l*f
Xs:=Concatenation([B],Gs);;
RelsOf:=function(xp) local r,i,j; r:=[];
  for i in [1..Length(xp)] do Add(r,[i,0,ExponentsOfPcElement(xp,xp[i]^2)]); od;
  for i in [1..Length(xp)] do for j in [1..i-1] do Add(r,[i,j,ExponentsOfPcElement(xp,xp[i]^xp[j])]); od; od; return r; end;;
XP:=List(Xs,Pcgs);; XR:=List(XP,RelsOf);;
EvalR:=function(g,r) local lhs,rhs; if r[2]=0 then lhs:=g[r[1]]^2; else lhs:=g[r[1]]^g[r[2]]; fi;
  rhs:=Product([1..Length(g)],t->g[t]^r[3][t]); return lhs*rhs^-1; end;;
Lam:=function(epc,x) local g; g:=List(XP[x],y->SecE(epc,y)); return List(XR[x],r->Lco(epc,EvalR(g,r))); end;;  # list of L-vectors
# perturbation spans (in E0) for each X and f
Ex0:=Extension(B,Lm,Zero(Zb[1]));; ep0:=Pcgs(Ex0);;
DelX:=List([1..4],function(x) local base,res,i,a,g;
  g:=List(XP[x],y->SecE(ep0,y)); base:=List(XR[x],r->Lco(ep0,EvalR(g,r))); res:=[];
  for i in [1..Length(g)] do for a in [1..dL] do
    g:=List(XP[x],y->SecE(ep0,y)); g[i]:=g[i]*ep0[nB+a];
    Add(res,List(XR[x],r->Lco(ep0,EvalR(g,r)))-base);
  od; od; return res; end);;
QF:=[];;  # QF[x][ff] = [basis of perturbation span, complement]
for x in [1..4] do QF[x]:=[]; for ff in [1..2] do
  D:=List(DelX[x],d->List(d,l->l*fs[ff]));
  Db:=BasisVectors(Basis(VectorSpace(F,Concatenation(D,[Zero(D[1])]))));
  QF[x][ff]:=[Db,BaseSteinitzVectors(IdentityMat(Length(XR[x]),F),Db).factorspace];
od; od;;
QuotF:=function(x,ff,vec) return SolutionMat(Concatenation(QF[x][ff][1],QF[x][ff][2]),vec){[Length(QF[x][ff][1])+1..Length(vec)]}; end;;
Print("quotient dims (X=B,G1,G2,G3; f0,f1) ",List([1..4],x->List([1..2],ff->Length(QF[x][ff][2]))),"\n");
t0:=Runtime();;
Big:=[];;
for j in [1..Length(Zb)] do
  Ex:=Extension(B,Lm,Zb[j]); epc:=Pcgs(Ex);
  part:=[];
  for x in [1..4] do lv:=Lam(epc,x); for ff in [1..2] do Append(part,QuotF(x,ff,List(lv,l->l*fs[ff]))); od; od;
  Add(Big,Concatenation(part,FL[j]));
od;;
Print("Big built time ",Runtime()-t0," image dim of Psi ",RankMat(Big)," (Lambda part ",RankMat(List(Big,b->b{[1..Length(Big[1])-Length(FL[1])]})),")\n");
lensQ:=List([1..4],x->List([1..2],ff->Length(QF[x][ff][2])));;
Decode:=function(y) local pos,rk,x,a,b,m,dl,rr,v,w;
  pos:=0; rk:=[];
  for x in [1..4] do a:=y{[pos+1..pos+lensQ[x][1]]}; pos:=pos+lensQ[x][1]; b:=y{[pos+1..pos+lensQ[x][2]]}; pos:=pos+lensQ[x][2];
    Add(rk,RankMat([a,b])); od;
  # rk[x] = rank of transgression; d = 5 + 2 - rk
  rr:=[];
  for v in [1..3] do w:=Length(PC[v]); m:=List([1..Length(Zv[v])],i->y{[pos+(i-1)*w+1..pos+i*w]}); pos:=pos+Length(Zv[v])*w; Add(rr,RankMat(m)); od;
  return [List(rk,r->7-r),rr];
end;;
# validation on random classes
Reset(GlobalMersenneTwister,3);;
ok:=0;;
for t in [1..12] do c:=List(Zb,z->Random(F)); Ex:=Extension(B,Lm,c*Zb);
  pred:=Decode(c*Big);
  act:=[Concatenation([RankPGroup(Ex)],List(Gs,X->RankPGroup(Lift(Ex,X)))),List([1..3],v->Length(Zv[v])+[1,2,1][v]-Log(Size(Centre(Lift(Ex,Gs[v]))),2))];
  if pred=act then ok:=ok+1; else Print("MISMATCH ",pred," ",act,"\n"); fi;
od;;
Print("validation: ",ok," of 12 random classes predicted exactly (d(E),d(G~_v),delta ranks)\n");
SaveBig:=Big;;


# ---- exhaustive enumeration of image of Psi
Bb:=BasisVectors(Basis(VectorSpace(F,Big)));;
Print("enumerating 2^",Length(Bb),"\n");
tally:=rec();; hits:=[];; t0:=Runtime();;
for e in Tuples([0,1],Length(Bb)) do
  y:=e*Bb*One(F); if Length(Bb)=0 then continue; fi;
  dd:=Decode(y);
  key:=Concatenation(String(dd[1]),"|",String(dd[2]));
  if IsBound(tally.(key)) then tally.(key):=tally.(key)+1; else tally.(key):=1; fi;
  if dd[1][1]=5 and dd[1][2]=dd[1][3] and dd[1][3]=dd[1][4] and dd[2][2]=dd[2][1]+2 and dd[2][3]=dd[2][1] then Add(hits,y); fi;
od;;
Print("enum time ",Runtime()-t0,"\n");
for k in RecNames(tally) do Print(k," : ",tally.(k),"\n"); od;
Print("HITS (Frattini, equal d(G~_v), r2=r1+2=r3+2): ",Length(hits),"\n");
# also partial counts
cntF:=0;; cntFd:=0;; cntFr:=0;;
for k in RecNames(tally) do dd:=EvalString(Concatenation("[",ReplacedString(k,"|",","),"]"));
  if dd[1][1]=5 then cntF:=cntF+tally.(k);
    if dd[1][2]=dd[1][3] and dd[1][3]=dd[1][4] then cntFd:=cntFd+tally.(k); fi;
    if dd[2][2]=dd[2][1]+2 and dd[2][3]=dd[2][1] then cntFr:=cntFr+tally.(k); fi; fi; od;
Print("Frattini images ",cntF," with equal d(G~) ",cntFd," with centre condition ",cntFr,"\n");
PrintTo("cosci/c2/test3/s8_hits.txt","hits:=",hits,";\n");
QUIT;
