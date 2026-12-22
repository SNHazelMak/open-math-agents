SizeScreen([240,100]);;
Read("../screenlib.g");;
ScreenSelfTest();

P5Pairs := [
  [16,3,[8,4]], [16,3,[16,2]], [16,3,[32]],
  [32,2,[8,2]], [32,6,[16]], [32,9,[8,2]], [32,9,[16]], [32,24,[16]],
  [64,8,[8]], [64,18,[8]], [64,32,[8]], [64,34,[8]], [64,35,[8]],
  [64,67,[8]], [64,90,[8]], [64,91,[8]], [64,99,[8]], [64,123,[8]],
  [128,2,[4,2]], [128,65,[4]], [128,75,[4]]
];;

P5Cover := function(I,e)
  local ep,C,iso,K,kg,ab,W,wg,ig,d,D,dg,B,emb1,emb2,yg,Y,rg,ns,r,
        aut,ag,acts,yimg,h,x,lift,rows,cs,rel,perm;
  ep:=EpimorphismSchurCover(I);
  C:=Source(ep);
  if not IsPcGroup(C) then
    iso:=IsomorphismPcGroup(C);
    C:=Image(iso);
    ep:=InverseGeneralMapping(iso)*ep;
  fi;
  K:=Kernel(ep);
  if e mod Exponent(K)<>0 or not IsSubgroup(DerivedSubgroup(C),K) or not IsSubgroup(Centre(C),K)
     or Size(K)<>Product(AbelianInvariantsMultiplier(I)) then Error("not a cover"); fi;
  kg:=IndependentGeneratorsOfAbelianGroup(K);
  ab:=NaturalHomomorphismByNormalSubgroup(I,DerivedSubgroup(I));
  W:=Image(ab); wg:=IndependentGeneratorsOfAbelianGroup(W);
  ig:=List(wg,x->PreImagesRepresentative(ab,x));
  d:=List(wg,Order); r:=Length(d);
  D:=AbelianGroup(IsPcGroup,d*e);
  dg:=IndependentGeneratorsOfAbelianGroup(D);
  perm:=SortingPerm(List(dg,Order))*SortingPerm(d)^-1;
  dg:=Permuted(dg,perm);
  if List(dg,Order)<>d*e then Error("D basis"); fi;
  B:=DirectProduct(C,D);
  emb1:=Embedding(B,1); emb2:=Embedding(B,2);
  lift:=function(x)
    local u;
    u:=IndependentGeneratorExponents(W,Image(ab,x));
    return Image(emb1,PreImagesRepresentative(ep,x))*Image(emb2,Product([1..r],j->dg[j]^u[j]));
  end;
  yg:=List(ig,lift); Y:=Group(yg);
  rg:=Concatenation(List(kg,x->Image(emb1,x)),List([1..r],j->Image(emb2,dg[j]^d[j])));
  ns:=Concatenation(List(kg,Order),d);
  if not ForAll(rg,x->x in Y) or Size(Y)<>Size(C)*e^r then Error("fibre product"); fi;
  rel:=Group(rg);
  if Size(rel)<>Size(Y)/Size(I) or not IsSubgroup(Centre(Y),rel) then Error("kernel"); fi;
  # Express an arbitrary relation in the fixed K and D^d bases.
  cs:=function(x)
    local v;
    v:=Permuted(IndependentGeneratorExponents(D,Image(Projection(B,2),x)),perm);
    return Concatenation(IndependentGeneratorExponents(K,Image(Projection(B,1),x)),List([1..r],j->v[j]/d[j]));
  end;
  if List(rg,cs)<>IdentityMat(Length(rg)) then Error("relation basis"); fi;
  acts:=[];
  aut:=AutomorphismGroup(I);
  for ag in GeneratorsOfGroup(aut) do
    yimg:=List(ig,x->lift(Image(ag,x)));
    h:=GroupHomomorphismByImages(Y,Y,yg,yimg);
    if h=fail or Size(Image(h))<>Size(Y) then Error("lift"); fi;
    Add(acts,List(rg,x->cs(Image(h,x))));
  od;
  rows:=[];
  for x in Filtered(AsList(Centre(I)),x->Order(x)=2) do
    Add(rows,List(yg,y->cs(Comm(lift(x),y))));
  od;
  return rec(Y:=Y,rg:=rg,ns:=ns,k:=Length(kg),d:=d,acts:=acts,rows:=rows,ai:=Size(aut));
end;;

P5Orbits:=function(c,Z)
  local zg,z,b,k,l,idx,jdx,vals,h,base,good,reduce,az,g,perms,T,act,q,orbs;
  zg:=IndependentGeneratorsOfAbelianGroup(Z); z:=List(zg,Order);
  b:=Length(z); k:=c.k; l:=Length(c.ns);
  idx:=[1..l]; jdx:=[1..b];
  vals:=List(idx,i->List(z,x->Gcd(c.ns[i],x)));
  h:=Product(vals{[k+1..l]},Product);
  base:=List(idx,i->Cartesian(List(jdx,j->[0..vals[i][j]-1])));
  for q in [1..k] do
    base[q]:=List(base[q],u->List(jdx,j->u[j]*z[j]/vals[q][j]));
  od;
  good:=Set(Filtered(Cartesian(base),M->ForAll(c.rows,rows->
             ForAny(rows*M,v->ForAny(jdx,j->v[j] mod z[j]<>0)))));
  for q in [1..k] do vals[q]:=z; od;
  reduce:=M->List(idx,i->List(jdx,j->M[i][j] mod vals[i][j]));
  az:=AutomorphismGroup(Z);
  perms:=[];
  for T in c.acts do
    act:=List(good,M->PositionSorted(good,reduce(T*M)));
    if not ForAll([1..Length(good)],i->IsBound(good[act[i]]) and good[act[i]]=reduce(T*good[i])) then Error("I-action"); fi;
    Add(perms,PermList(act));
  od;
  for g in GeneratorsOfGroup(az) do
    T:=List(zg,x->IndependentGeneratorExponents(Z,Image(g,x)));
    act:=List(good,M->PositionSorted(good,reduce(M*T)));
    if not ForAll([1..Length(good)],i->IsBound(good[act[i]]) and good[act[i]]=reduce(good[i]*T)) then Error("Z-action"); fi;
    Add(perms,PermList(act));
  od;
  if fail in perms then Error("nonpermutation"); fi;
  orbs:=Orbits(Group(perms),[1..Length(good)]);
  if Sum(orbs,Length)<>Length(good) then Error("orbit count"); fi;
  return rec(h:=h,both:=c.ai*Size(az),z:=z,good:=good,orbs:=orbs);
end;;

P5Build:=function(c,Z,M)
  local B,emb1,emb2,zg,rels,N,P;
  B:=DirectProduct(c.Y,Z);
  emb1:=Embedding(B,1); emb2:=Embedding(B,2);
  zg:=IndependentGeneratorsOfAbelianGroup(Z);
  rels:=List([1..Length(c.rg)],i->Image(emb1,c.rg[i])*
             Image(emb2,Product([1..Length(zg)],j->zg[j]^(-M[i][j]))));
  N:=Subgroup(B,rels);
  P:=B/N;
  if Size(P)<>Size(c.Y)*Size(Z)/Product(List(c.rg,Order))
      or AbelianInvariants(Centre(P))<>AbelianInvariants(Z) then Error("pushout"); fi;
  return P;
end;;

P5Pure:=function(P)
  local ab,U,ds,x,v;
  ab:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  U:=Image(ab); ds:=List(IndependentGeneratorsOfAbelianGroup(U),Order);
  for x in Centre(P) do
    v:=IndependentGeneratorExponents(U,Image(ab,x));
    if ForAny([1..Length(ds)],i->ds[i]=Order(x) and IsOddInt(v[i])) then return false; fi;
  od;
  return true;
end;;

P5Run:=function(a)
  local pp,I,Z,e,c,t,o,M,P,au,pure,ex,expok,homok,pid,A,B,orders,
        pa,ea,ha,allids,eq,iz,v;
  pp:=P5Pairs[a]; I:=SmallGroup(pp[1],pp[2]); Z:=AbelianGroup(pp[3]); e:=Exponent(Z);
  Print("BEGIN ",a," ",pp,"\n");
  c:=P5Cover(I,e); t:=P5Orbits(c,Z);
  Print("BASE ",a," [K then W] ",c.ns," Z ",t.z," h ",t.h," q ",t.both,
        " marked ",Length(t.good)," orbits ",Length(t.orbs),"\n");
  orders:=[]; pa:=[]; ea:=[]; ha:=[]; allids:=[]; eq:=0; v:=Index(I,Centre(I));
  for o in t.orbs do
    M:=t.good[Minimum(o)];
    P:=P5Build(c,Z,M);
    iz:=IdGroup(P/Centre(P));
    if iz<>pp{[1,2]} then Error("wrong quotient"); fi;
    au:=t.h*t.both/Length(o);
    if Size(AutomorphismGroup(P))<>au then Error("wrong stabilizer"); fi;
    pid:=CodePcGroup(P);
    if pid in allids then Error("duplicate"); fi;
    Add(allids,pid);
    pure:=P5Pure(P);
    ex:=AbelianInvariants(P);
    expok:=Maximum(ex)>=e and Exponent(Intersection(Centre(P),FrattiniSubgroup(P)))=e;
    homok:=v*Product(ex,d->Product(t.z,x->Gcd(d,x)))<=512;
    Add(orders,au);
    if pure then Add(pa,au); fi;
    if pure and expok then Add(ea,au); fi;
    if pure and expok and homok then Add(ha,au); fi;
    Print("ROW ",a," ",Minimum(o)," ",Length(o)," ",pid," ",au," ",pure," ",expok," ",homok," ",ex," ",M,"\n");
    if au=512 then
      eq:=eq+1;
      A:=AutSucc(P); B:=AutSucc(A);
      Print("EQUAL ",a," ",pid," -> ",SafeId(A)," -> ",Size(B)," ",SafeId(B),
        " Zexp ",[e,Exponent(Centre(A)),Exponent(Centre(B))],
        " Zsize ",[Size(Z),Size(Centre(A)),Size(Centre(B))],"\n");
    fi;
  od;
  Print("DONE ",a," ",[Length(t.good),Length(orders),Length(pa),Length(ea),Length(ha),eq],
        " aut ",Collected(orders)," filtered ",Collected(ha),"\n");
end;;
