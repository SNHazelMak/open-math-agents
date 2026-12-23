Read("../screenlib.g");;
ScreenSelfTest();

LocRank := function(P,p)
  local Z,F,W,g,z,x,v,M,j,a,b,c,t,gens,imgs,E,Q,nat,out,branch;
  if IsAbelian(P) then return 1; fi;
  Z:=Centre(P); F:=FrattiniSubgroup(P);
  W:=IndependentGeneratorsOfAbelianGroup(Subgroup(P,Filtered(Elements(Z),z->IsOne(z^p))));
  z:=First(W,z->not z in F);
  if z<>fail then
    M:=First(MaximalSubgroups(P),m->not z in m);
    g:=GeneratorsOfGroup(M);
    a:=GroupHomomorphismByImages(P,P,Concatenation(g,[z]),Concatenation(g,[z^-1]));
    if a=fail or not IsBijective(a) or Order(a)<>2 then Error("split"); fi;
    return 2;
  fi;
  gens:=MinimalGeneratingSet(P);
  E:=[];
  for z in W do
    for j in [1..Length(gens)] do
      imgs:=ShallowCopy(gens);
      imgs[j]:=gens[j]*z;
      Add(E,GroupHomomorphismByImages(P,P,gens,imgs));
      if Length(E)=3 then break; fi;
    od;
    if Length(E)=3 then break; fi;
  od;
  branch:=3;
  if Length(E)=2 then
    nat:=NaturalHomomorphismByNormalSubgroup(P,Z);
    Q:=Image(nat);
    out:=First(Elements(Q),t->IsOne(t^p) and not t in Centre(Q));
    if out<>fail then
      branch:=4;
      t:=PreImagesRepresentative(nat,out);
      Add(E,GroupHomomorphismByImages(P,P,gens,List(gens,g->g^t)));
    else
      v:=First(Elements(P),t->IsOne(t^p) and not t in Z and t in F);
      if v=fail then
        v:=First(Elements(P),t->IsOne(t^p) and not t in Z);
        if v=fail then Error("no lift"); fi;
        x:=First(gens,t->Comm(v,t)<>One(P));
        a:=GroupHomomorphismByImages(P,P,[x,v],[x^-1,v]);
        if a=fail or not IsBijective(a) or Order(a)<>2 then Error("class two"); fi;
        return 5;
      fi;
      branch:=6;
      M:=Centralizer(P,v); x:=First(gens,t->not t in M);
      g:=GeneratorsOfGroup(M);
      Add(E,GroupHomomorphismByImages(P,P,Concatenation(g,[x]),Concatenation(g,[x*v])));
    fi;
  fi;
  if fail in E or not ForAll(E,a->IsBijective(a) and Order(a)=p
       and ForAll(gens,g->Image(a,g)*g^-1 in F)
       and ForAll(W,z->Image(a,z)=z)) then Error("kernel"); fi;
  a:=E[1]; b:=E[2]; c:=E[3];
  if a*b<>b*a or b*c<>c*b or c*a<>a*c
    or ForAny([0..p-1],i->a^i=b)
    or ForAny([0..p-1],i->ForAny([0..p-1],j->a^i*b^j=c)) then Error("rank"); fi;
  return branch;
end;;
Print("columns: abelian, split involution, shifts, inner, class-2 involution, shear\n");
for param in [[3,6],[5,5],[7,4]] do
  p:=param[1];
  for n in [3..param[2]] do
    counts:=[0,0,0,0,0,0];
    for i in [1..NrSmallGroups(p^n)] do
      k:=LocRank(SmallGroup(p^n,i),p);
      counts[k]:=counts[k]+1;
    od;
    Print(p^n," total=",Sum(counts)," ",counts,"\n");
  od;
od;
Print("CHECK 9 END\n");
QUIT_GAP(0);
