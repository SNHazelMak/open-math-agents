SizeScreen([4000,24]);;
Read("cosci/c2/test3/s3_res.txt");;
Read("cosci/c2/test3/reps.txt");;
Gs:=OurG(B1);;
Lift:=function(E,X) local epc,Ls; epc:=Pcgs(E); Ls:=Subgroup(E,epc{[nB+1..nB+dL]}); return ClosureGroup(Ls,List(GeneratorsOfGroup(X),x->SecE(epc,x))); end;;
# ---- (a) delta maps over the full Z^2(B,L)
Zv:=List(Gs,g->MinimalGeneratingSet(Centre(g)));;
Gp:=List(Gs,g->Pcgs(g));;
Print("Z gens ",List(Zv,Length)," pcgs lens ",List(Gp,Length),"\n");
DerVec:=function(epc,z,gp) return Concatenation(List(gp,g->Lco(epc,Comm(SecE(epc,z),SecE(epc,g))))); end;;
# principal derivations: l -> (l(g-1))_g
Prin:=List([1..3],v->List(IdentityMat(dL,F),l->Concatenation(List(Gp[v],g->l*ModMat(Image(pr1,g))-l))));;
Dmat:=[];; t0:=Runtime();;
for z in Zb do
  Ex:=Extension(B,Lm,z); epc:=Pcgs(Ex);
  Add(Dmat,List([1..3],v->List(Zv[v],zz->DerVec(epc,zz,Gp[v]))));
od;;
Print("delta data time ",Runtime()-t0,"\n");
# check: coboundaries give zero mod principal
PB:=List([1..3],v->BasisVectors(Basis(VectorSpace(F,Prin[v]))));; PC:=List([1..3],v->BaseSteinitzVectors(IdentityMat(Length(Prin[v][1]),F),PB[v]).factorspace);; Print("prin dims ",List(PB,Length),"\n");
Quot:=function(v,x) local Bs,cmp; Bs:=PB[v]; cmp:=PC[v]; return SolutionMat(Concatenation(Bs,cmp),x){[Length(Bs)+1..Length(x)]}; end;;
DeltaRank:=function(c,v) local m; m:=List([1..Length(Zv[v])],i->Quot(v,Sum([1..Length(Zb)],j->c[j]*Dmat[j][v][i]))); return RankMat(m); end;;
# image of the linear map c -> (delta_1,delta_2,delta_3) as FlatD vectors
FlatD:=function(j) return Concatenation(List([1..3],v->Concatenation(List([1..Length(Zv[v])],i->Quot(v,Dmat[j][v][i]))))); end;;
FL:=List([1..Length(Zb)],FlatD);;
Print("rank of c->delta (all three) ",RankMat(FL)," ; on coboundary kernel check ",RankMat(List(BasisVectors(Basis(Kernel(tc.cohom))),b->SolutionMat(Zb,b)*FL)),"\n");
# enumerate image: choose c-basis giving independent images
sel:=[];; imv:=[];;
for j in [1..Length(Zb)] do if RankMat(Concatenation(imv,[FL[j]]))>Length(imv) then Add(imv,FL[j]); Add(sel,j); fi; od;;
Print("image dim ",Length(sel),"\n");
lens:=List([1..3],v->Length(Zv[v])*(Length(Gp[v])*dL-dL));;
cnt:=[];;
for e in Tuples([0,1],Length(sel)) do
  x:=e*imv; pos:=0; rk:=[];
  for v in [1..3] do
    w:=Length(Gp[v])*dL-dL;
    m:=List([1..Length(Zv[v])],i->x{[pos+(i-1)*w+1..pos+i*w]});
    pos:=pos+Length(Zv[v])*w; Add(rk,RankMat(m));
  od;
  Add(cnt,rk);
od;;
Print("visited ",Length(cnt)," delta-images; rank triples ",Collected(cnt),"\n");
Print("center orders |L^G_v|*|Z(G_v)|/2^rank: fixed dims [1,2,1], |Z(G_v)| ",List(Zv,z->2^Length(z)),"\n");
QUIT;

