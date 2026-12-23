Read(InputTextString(ReplacedString(StringFile("cosci/c3/test3/tensors.g"),"QUIT;","")));;
probeRad:=function(i)
 local y,g,can,R3,sub,ord4,ans,vec,mp,frak,rows,ok,mat,ker,ii,pp,t;
 y:=[mb,nb][i]; g:=S[1+i]; can:=select(T[i])*T[i];
 mp:=r->Product([1..5],j->g[j]^IntFFE(r[j]));
 frak:=FrattiniSubgroup(y); ord4:=r->not mp(r)^2 in DerivedSubgroup(y);
 rows:=List(can,t->rowsE(t,1));
 ans:=[];
 for ii in [2,3] do
  for sub in Subspaces(GF(2)^5,5-ii) do
   vec:=BasisVectors(Basis(sub));
   mat:=List(rows,t->Concatenation(vec*t));
   ker:=NullspaceMat(mat);
   if Length(ker)>0 and rad(ker*can,1)=ii then
    pp:=ClosureGroup(frak,List(vec,mp));
    Add(ans,[ii,Length(ker),ForAny(vec,ord4),Size(CommutatorSubgroup(pp,y)),Size(DerivedSubgroup(pp))]);
   fi;
  od;
 od;
 Print("group ",i," ",Collected(ans),"\n");
end;;
probeRad(1); probeRad(2);
QUIT;
