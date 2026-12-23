Read(InputTextString(ReplacedString(StringFile("cosci/c3/test3/tensors.g"),"QUIT;","")));;
gts:=mat[4];;
tb:=select(ts[1]);;
nt:=NullspaceMat(tb*T[2])*tb;;
db:=Image(q,D);;
check:=function()
 local y,g,can,sub,ord4,vec,mp,frak,rows,mat,ker,ii,pp,t,ad,zeroN,zeroM;
 y:=mb; g:=S[2]; can:=tb*T[1];
 mp:=r->Product([1..5],j->g[j]^IntFFE(r[j]));
 frak:=FrattiniSubgroup(y); ord4:=r->not mp(r)^2 in DerivedSubgroup(y);
 rows:=List(can,t->rowsE(t,1));
 ad:=[];
 for ii in [2,3] do
  for sub in Subspaces(GF(2)^5,5-ii) do
   vec:=BasisVectors(Basis(sub));
   mat:=List(rows,t->Concatenation(vec*t));
   ker:=NullspaceMat(mat)*tb;
   if rad(ker*T[1],1)=ii and (ii=2 or not ForAny(vec,ord4)) then
    pp:=ClosureGroup(frak,List(vec,mp));
    zeroN:=Concatenation(NullspaceMat(ker*T[2]),[Zero(ker[1]*TransposedMat(ker))])*ker;
    zeroM:=NullspaceMat(ker*T[1])*ker;
    Add(ad,ker);
    Print("rad ",Length(ad)," ",ii," a4 ",ForAny(vec,ord4)," im V ",Size(pp)/Size(Intersection(db,pp))," ranks ",List(Concatenation(T,gts),t->ttype(ker*t))," N0 ",List(Concatenation(T,gts),t->ttype(zeroN*t))," M0 ",List(Concatenation(T,gts),t->ttype(zeroM*t)),"\n");
   fi;
  od;
 od;
 return ad;
end;;
slices:=check();;
Print("generators ",List(S,Length),"\n");
QUIT;
