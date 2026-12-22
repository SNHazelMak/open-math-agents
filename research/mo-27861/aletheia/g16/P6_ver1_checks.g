SizeScreen([180,60]);;
LoadPackage("polycyclic");;
RequireP6:=function(test,d)
  if not test then Error("P6 verification failed: ",d); fi;
end;;

# For a C4 target, classify maps by kernel. Each cyclic quotient of
# size 1, 2, 4 contributes 1, 1, 2 embeddings respectively.
KernelCheckP6:=function(n,i)
  local g,q,epi,ker,pc,k,lifts,rows,b,bt,sub,d,weight,total,r,gr,empty;
  g:=SmallGroup(n,i);
  q:=Image(IsomorphismPcpGroup(g));
  epi:=SchurExtensionEpimorphism(q);
  ker:=TorsionSubgroup(Kernel(epi));
  pc:=IsomorphismPcGroup(ker);
  k:=Image(pc);
  lifts:=List(GeneratorsOfGroup(q),x->PreImagesRepresentative(epi,x));
  rows:=[];
  for b in Filtered(AsList(Center(q)),x->Order(x)=2) do
    bt:=PreImagesRepresentative(epi,b);
    Add(rows,Subgroup(k,List(lifts,x->Image(pc,Comm(bt,x)))));
  od;
  total:=0; r:=0; gr:=[0,0,0];
  for sub in AllSubgroups(k) do
    d:=Index(k,sub);
    if d>4 or (d=4 and ForAll(GeneratorsOfGroup(k),x->x^2 in sub)) then continue; fi;
    weight:=Phi(d);
    total:=total+weight;
    gr[1+LogInt(d,2)]:=gr[1+LogInt(d,2)]+1;
    if ForAll(rows,x->not IsSubgroup(sub,x)) then r:=r+weight; fi;
  od;
  RequireP6(total=Product(AbelianInvariants(k),a->Minimum(a,4)),[n,i,"kernel census"]);
  empty:=Number(rows,x->Size(x)=1);
  Print("KERNEL ",[n,i]," quotient counts=",gr," homs=",total,
        " invisible involutions=",empty," good=",r,"\n");
  return r;
end;;

CheckAutP6:=function(p)
  local z,a,f,h,j,c,outer,t,x,w,hom,ix,q,cz,fr,e,actual,pred;
  if IsAbelian(p) then return "abelian"; fi;
  z:=Center(p); a:=AutomorphismGroup(p);
  if not IsPGroup(a) or Size(a)>512 then return "other"; fi;
  f:=IsomorphismPcGroup(a); h:=Image(f);
  j:=Image(f,InnerAutomorphismsAutomorphismGroup(a));
  c:=Center(j); outer:=Index(h,j); e:=Exponent(z);
  t:=Centralizer(h,j);
  x:=Subgroup(h,Filtered(Elements(t),v->ForAll(GeneratorsOfGroup(z),
        b->Image(PreImagesRepresentative(f,v),b)=b)));
  w:=AbelianInvariants(j);
  hom:=Filtered(Concatenation(List(w,u->List(AbelianInvariants(z),y->Gcd(u,y)))),y->y>1);
  RequireP6(IsAbelian(x) and SortedList(AbelianInvariants(x))=SortedList(hom)
           and Intersection(x,j)=c,IdGroup(p));
  ix:=Index(x,c);
  if outer=2 then
    RequireP6(ForAll(GeneratorsOfGroup(a),s->ForAll(GeneratorsOfGroup(z),
               b->Image(s,b)=b)) and x=t and ix<=2,IdGroup(p));
    if Exponent(Intersection(Center(h),FrattiniSubgroup(h)))=e then
      RequireP6(Maximum(w)>=e,IdGroup(p));
    fi;
  fi;
  if ix=1 then
    RequireP6(x=c,IdGroup(p));
  elif ix=2 then
    q:=ClosureGroup(j,x); cz:=Center(q); fr:=FrattiniSubgroup(q);
    RequireP6(cz=x and (outer<>2 or q=h),IdGroup(p));
    actual:=Intersection(cz,fr);
    pred:=Intersection(c,FrattiniSubgroup(j));
    RequireP6(actual=ClosureGroup(pred,FrattiniSubgroup(x)),IdGroup(p));
    RequireP6(Exponent(actual)<e or Exponent(pred)=e,IdGroup(p));
  fi;
  return [outer,ix,e];
end;;

for i in [65,75] do RequireP6(KernelCheckP6(128,i)=2,i); od;
RequireP6(KernelCheckP6(256,333)=2,333);
for i in [1984,2198,3922,14369,14843] do RequireP6(KernelCheckP6(256,i)=0,i); od;
for n in [8,16,32,64] do
  res:=List([1..NrSmallGroups(n)],i->CheckAutP6(SmallGroup(n,i)));
  triples:=Filtered(res,x->not IsString(x));
  Print("ACTIONS n=",n," examined=",Length(triples)," outer2=",Number(triples,x->x[1]=2),
        " equal=",Number(triples,x->x[2]=1)," index2=",Number(triples,x->x[2]=2),
        " index2 exp>=4=",Number(triples,x->x[2]=2 and x[3]>=4),"\n");
od;
Print("P6 VERIFIER PASS\n");
QUIT;
