Read("cosci/c3/test3/base.g");;
Tfix:=select(proj*ts[1])*proj;;
Tmov:=select((Ih+proj)*ts[1])*(Ih+proj);;
Print("tensor fixed/natural ",Length(Tfix)," ",Length(Tmov),"\n");
Print("natural restrictions ",List(ts,t->RankMat(Tmov*t)),"\n");
Print("intersection of M restrictions ",RankMat(Tmov*T[1])+RankMat(Tfix*T[1])-RankMat(T[1]),"\n");
rowsE:=function(a,j)
 local d,h;
 d:=5; h:=[1..5];
 if j=1 then return List(h,i->a{[25*i-24..25*i]}); fi;
 if j=3 then return List(h,i->a{[i,i+5..120+i]}); fi;
 Error("axis");
end;;
rad:=function(a,j)
 if RankMat(a)=0 then return 0; fi;
 return RankMat(Concatenation(List(a,t->TransposedMat(rowsE(t,j)))));
end;;
ttype:=a->[RankMat(a),rad(a,1),rad(a,3)];;
aa:=[];; gens:=[];;
for ind in [1,2] do
 Print(ind," fixed ",ttype(Tfix*T[ind])," natural ",ttype(Tmov*T[ind]),"\n");
 Print(" + fixed spectrum ",Collected(List(AsList(VectorSpace(F,Tfix)),t->ttype([t*T[ind]]))),"\n");
 Print(" + natural spectrum ",Collected(List(AsList(VectorSpace(F,Tmov)),t->ttype([t*T[ind]]))),"\n");
od;
natset:=Set(Filtered(AsList(VectorSpace(F,Tmov)),x->not IsZero(x)),x->TriangulizedMat([x*ts[1],x*action*ts[1]]));;
natset:=List(natset,a->List(a,x->SolutionMat(Tmov*ts[1],x)*Tmov));;
Add(natset,Tmov);
Print("nat planes ",List(natset,a->ttype(a*T[1])),"\n");
Print("N fixed orders ",List([nb,Centre(nb),DerivedSubgroup(nb),FrattiniSubgroup(nb)],y->Number(AsList(y),x->Image(sg,x)=x)),"\n");
Print("restriction of moved classes to N: ",RankMat((Ih+proj)*R[2])," zero tensor ",RankMat(NullspaceMat((Ih+proj)*ts[1])*(Ih+proj)*R[2]),"\n");
for ind in [1,2] do
 Print("class two zero tensor rank ",RankMat(NullspaceMat(ts[1])*R[ind])," invariant ",RankMat(NullspaceMat(proj*ts[1])*proj*R[ind]),"\n");
od;
for a in natset do
 Print(ttype(a*T[1])," extendible ",Collected(List(Filtered(AsList(VectorSpace(F,Tfix)),x->rad(Concatenation(a,[x])*T[1],1)<=3),x->ttype(Concatenation(a,[x])*T[1]))),"\n");
od;
fixedgood:=Filtered(AsList(VectorSpace(F,Tfix)),x->rad(Concatenation(natset[1],[x])*T[1],1)<=3);;
Print("compatible fixed on M ",Collected(List(fixedgood,x->ttype([x*T[1]])))," on N ",Collected(List(fixedgood,x->ttype([x*T[2]]))),"\n");
Print("natural good plane spectrum ",Collected(List(AsList(VectorSpace(F,natset[1])),x->ttype([x*T[1]]))),"\n");
Print("natural all restrictions of derived radicals\n");
for ind in [1,2] do
 axes:=[mb,nb][ind]; gens:=S[1+ind];
 if ind=1 then aa:=natset[1]; else aa:=Tfix; fi;
 rads:=NullspaceMat(List([1..5],i->Concatenation(List(aa*T[ind],t->rowsE(t,1)[i]))));
 z2:=ClosureGroup(FrattiniSubgroup(axes),List(rads,y->Product([1..5],i->gens[i]^IntFFE(y[i]))));
 Print("Z2 image ",Size(z2)," /centre ",Size(z2)/Size(Centre(axes))," derived ",Size(DerivedSubgroup(z2))," [Z2,X] ",Size(CommutatorSubgroup(z2,axes))," ",AbelianInvariants(z2),"\n");
 Print("Z2 sq in derived ",IsSubset(DerivedSubgroup(axes),FrattiniSubgroup(z2))," sq in [Z2,X] ",IsSubset(CommutatorSubgroup(z2,axes),FrattiniSubgroup(z2)),"\n");
od;
printCheck:=function(a)
 local ext,pcg,sub,cen,ct,ii,t,rel,rows;
 rows:=select(a*R[2])*a;
 rel:=[];
 for t in Tuples([0,1]*One(F),Length(rows)) do
  ext:=Extension(B,l,t*rows*fr);pcg:=Pcgs(ext);
  sub:=y->Subgroup(ext,Concatenation([pcg[k+1]],List(Pcgs(y),x->MappedPcElement(x,b,pcg{[1..k]}))));
  cen:=sub(Centre(nb)); ct:=sub(nb);
  Add(rel,[Size(FrattiniSubgroup(cen)),IsSubset(DerivedSubgroup(ct),FrattiniSubgroup(cen)),Size(CommutatorSubgroup(cen,ct)),AbelianInvariants(ct)]);
 od;
 Print(Collected(rel),"\n");
end;;
printCheck(NullspaceMat(T[2]));
QUIT;
