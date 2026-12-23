Read(InputTextString(ReplacedString(StringFile("cosci/c3/gen2/ranks.g"),"QUIT;","")));;
mb:=Image(q,m);; nb:=Image(q,n);;
module1:=y->GModuleByMats(List(Pcgs(y),x->IdentityMat(1,F)),F);;
restr:=function(y,aut)
 local a,hm,bi,fn,pcg,imgs,i,j,ll,rr,r,t,matr;
 a:=Pcgs(y); hm:=TwoCohomology(y,module1(y)).cohom;
 bi:=Basis(Range(hm)); matr:=[];
 for fn in fr do
  pcg:=Pcgs(Extension(B,l,fn));
  imgs:=List(a,x->MappedPcElement(aut(x),b,pcg{[1..k]}));
  t:=[];
  for i in [1..Length(a)] do
   for j in [1..i] do
    if i=j then ll:=imgs[i]^RelativeOrders(a)[i]; rr:=a[i]^RelativeOrders(a)[i];
    else ll:=imgs[i]^imgs[j]; rr:=a[i]^a[j]; fi;
    r:=ll/MappedPcElement(rr,a,imgs);
    Assert(0,r in [One(pcg[1]),pcg[k+1]]);
    Add(t,ExponentsOfPcElement(pcg,r)[k+1]*One(F));
   od;
  od;
  Assert(0,t in Source(hm));
  Add(matr,Coefficients(bi,Image(hm,t)));
 od;
 return matr;
end;;
action:=restr(B,x->Image(sg,x));;
Ih:=IdentityMat(Length(fr),F);;
Assert(0,action^3=Ih and restr(B,x->x)=Ih);;
proj:=Ih+action+action^2;;
ts:=List(mat,t->t[1]);;
Assert(0,List(ts,x->proj*x)=inv);;
R:=List([mb,nb],x->restr(x,y->y));;
T:=ts{[2,3]};;
Ib:=BasisVectors(Basis(VectorSpace(F,proj)));;
Print("H2 fixed ",Length(Ib)," H2 on kernels ",List(R,x->Length(x[1])),"\n");
for sp in [Ib,Ih] do
 Print("space ",Length(sp)," restrictions ",List(R,x->RankMat(sp*x))," class 2 resp ",List([1,2],i->RankMat(NullspaceMat(sp*T[i])*sp*R[i])),"\n");
od;
