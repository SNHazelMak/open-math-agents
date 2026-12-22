Read("cosci/c2/test3/s5_lib.g");;
Gs:=OurG(B1);;
Lift:=function(E,X) local epc,Ls; epc:=Pcgs(E); Ls:=Subgroup(E,epc{[nB+1..nB+dL]}); return ClosureGroup(Ls,List(GeneratorsOfGroup(X),x->SecE(epc,x))); end;;
# f0 : L -> F2, sum of coordinates over S+ = cosets of L0 inside image(G_2)
G2b:=Image(pr1,Gs[2]);;
Splus:=Filtered([1..n],i->Representative(S[i]) in G2b);;
Print("|S+| ",Length(Splus),"\n");
f0:=List(U,u->Sum(u{Splus}));;   # f0(l) = l * f0 for l in U-coordinates
Print("f0 is B-invariant: ",ForAll(mats,m->m*f0=f0)," f0 nonzero ",not IsZero(f0),"\n");
# exhaustive check on a basis of Z^2: Phi(G~_v) cap L inside ker f0 ?
chk:=List([1..3],v->0);; t0:=Runtime();;
for z in Zb do
  Ex:=Extension(B,Lm,z); epc:=Pcgs(Ex);
  Ls:=Subgroup(Ex,epc{[nB+1..nB+dL]});
  for v in [1..3] do
    Fr:=Intersection(FrattiniSubgroup(Lift(Ex,Gs[v])),Ls);
    if ForAll(GeneratorsOfGroup(Fr),x->IsZero(Lco(epc,x)*f0)) then chk[v]:=chk[v]+1; fi;
  od;
od;;
Print("visited ",Length(Zb)," basis cocycles; number with Phi(G~_v) cap L <= ker f0, v=1,2,3: ",chk," time ",Runtime()-t0,"\n");
# subspace Y = {c : d(E_c) = 7} (L cap Phi(E) = [L,B]) and delta ranks on it
Ranks:=function(c) local x,pos,rk,v,w,m; x:=c*FL; pos:=0; rk:=[];
  for v in [1..3] do w:=Length(Gp[v])*dL-dL; m:=List([1..Length(Zv[v])],i->x{[pos+(i-1)*w+1..pos+i*w]}); pos:=pos+Length(Zv[v])*w; Add(rk,RankMat(m)); od; return rk; end;;
Reset(GlobalMersenneTwister,11);;
Y:=[];; t0:=Runtime();; tried:=0;;
cobs:=List(BasisVectors(Basis(Kernel(tc.cohom))),b->SolutionMat(Zb,b));;
while Runtime()-t0<300000 and Length(Y)<40 do
  tried:=tried+1; c:=List(Zb,z->Random(F));
  if RankPGroup(Extension(B,Lm,c*Zb))=7 then Add(Y,c); fi;
od;;
Yb:=Filtered(TriangulizedMat(Concatenation(Y,cobs)),v->not IsZero(v));;
Print("d(E)=7: tried ",tried," found ",Length(Y),"; span (with coboundaries) dim ",Length(Yb)," => dim in H^2 ",Length(Yb)-Length(cobs),"\n");
Print("check span members have d(E)=7: ",List([1..5],i->RankPGroup(Extension(B,Lm,List(Yb,x->Random(F))*Yb*Zb))),"\n");
# delta-rank triples over Y (enumerate images)
FY:=Yb*FL;; sel:=[];; imv:=[];;
for j in [1..Length(FY)] do if RankMat(Concatenation(imv,[FY[j]]))>Length(imv) then Add(imv,FY[j]); Add(sel,j); fi; od;;
cnt:=[];;
for e in Tuples([0,1],Length(sel)) do Add(cnt,Ranks(e*Yb{sel})); od;;
Print("delta image dim on Y ",Length(sel)," rank triples ",Collected(cnt),"\n");
QUIT;
