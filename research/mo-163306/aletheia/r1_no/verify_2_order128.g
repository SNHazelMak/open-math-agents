SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
ker := function(P,Q)
  local f;
  f:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  return Set(List(GQuotients(Image(f),Q),a->PreImage(f,Kernel(a))));
end;;
count2 := S -> Number(S,x->Order(x)=2);;
record := rec();;
failures := 0;;
ck := function(ok,label,ctx)
  if not ok then failures:=failures+1; Print("FAIL ",label," ",ctx,"\n"); fi;
end;;
hit := function(label)
  if not IsBound(record.(label)) then record.(label):=0; fi;
  record.(label):=record.(label)+1;
end;;

test := function(P)
  local Ns,Ms,Maxs,N,M,G,D,K,A,B,F,q,r,s,a,outer,z,L,ls,ctx,abel,counts,ns,parts;
  if Exponent(P/DerivedSubgroup(P))<4 then return; fi;
  Ns:=ker(P,ElementaryAbelianGroup(4)); Ms:=ker(P,CyclicGroup(4));
  Maxs:=MaximalSubgroups(P); ctx:=IdGroup(P);
  for N in Ns do
    A:=DerivedSubgroup(N);
    if Size(A)<=1 then continue; fi;
    G:=Filtered(Maxs,H->IsSubgroup(H,N)); parts:=List(G,H->Difference(AsList(H),AsList(N)));
    abel:=List(G,H->Index(H,DerivedSubgroup(H)));
    for M in Ms do
      D:=Intersection(M,N);
      if Size(D)<>8 then continue; fi;
      K:=First(Maxs,H->IsSubgroup(H,M));
      B:=DerivedSubgroup(M);
      q:=IdGroup(D)[2];
      hit(Concatenation("D",String(q),"_Nderived",String(Size(A))));
      a:=First(AsList(N),x->not x in K);
      ck(Size(A) in [2,4],"N derived bound",ctx);
      if q in [2,5] and Size(A)=4 then
        ck(NilpotencyClassOfGroup(N)>2 and NilpotencyClassOfGroup(M)<=2,
          "abelian D noncyclic rank-two image",ctx);
      fi;
      if q in [3,4] and Size(A)=4 then
        F:=DerivedSubgroup(D);
        r:=First(AsList(A),u->Order(u)=4);
        s:=First(AsList(D),u->not u in A);
        a:=First(AsList(N),x->not x in K and r^x=r^-1 and s^x=r*s);
        ck(a<>fail,"normalize outer lift",ctx);
        if a=fail then continue; fi;
        z:=a^2; ck(z^2 in F and ForAll(AsList(D),x->Comm(z,x)=One(P)),
          "normalized square",ctx);
        ns:=List([One(P),r^2],u->Number(AsList(D),d->d^a*d=u));
        ck(ns=[4,0],"outer norm counts",ctx);
        ls:=List(G,H->First(Difference(AsList(Intersection(H,M)),AsList(D))));
        outer:=List(ls,x->ForAny(AsList(D),d->not Comm(d,x) in F));
        ck(Number(outer,x->x) in [0,2],"outer lines",ctx);
        if B=A and Length(Set(abel))=1 then
          ck(z in Centre(K),"central normalized square",ctx);
          counts:=List(parts,count2);
          ck(Length(Set(counts))>1,"nonabelian D large-derived exclusion",ctx);
        fi;
      fi;
      if q=1 and Size(A)=4 and B=A and Length(Set(abel))=1 then
        hit("cyclicLargeDerived");
        ck(a^2 in Centre(K) and Number(Difference(AsList(Intersection(K,N)),AsList(D)),
          x->Order(x)=2)=2,"cyclic D large-derived counts",ctx);
      fi;
      if Size(A)<>Size(B) or IdGroup(M)<>IdGroup(N) then continue; fi;
      hit(Concatenation("IsoD",String(q),"_Nderived",String(Size(A))));
      counts:=List(parts,count2);
      if q in [3,4] and Size(A)=2 then
        F:=DerivedSubgroup(D); L:=Centralizer(P,D);
        ck(A=F and B=F and ClosureGroup(D,L)=P,"inner action",ctx);
      fi;
      if q=1 and Size(A)=4 and Length(Set(abel))=1 then
        ck(B=A,"cyclic D shared derived subgroup",ctx);
        ck(Length(Set(counts))>1,"cyclic D large-derived exclusion",ctx);
      fi;
      if q=2 and Size(A)=2 and A=Group(List(AsList(D),x->x^2)) and B=A and
         Length(Set(abel))=1 and not IsSubgroup(A,DerivedSubgroup(P)) then
        ck(Length(Set(List(G,H->Exponent(DerivedSubgroup(H)))))>1,
          "rank-two faithful exponent separation",ctx);
      fi;
      ck(Length(Set(counts))>1 or Length(Set(List(G,H->[IdGroup(DerivedSubgroup(H)),
          NilpotencyClassOfGroup(H),Index(H,DerivedSubgroup(H))])))>1,
        "order 128 invariant separation",ctx);
    od;
  od;
end;;

for id in [696,1015,1077,1614,1615,1814,2048,2328] do test(SmallGroup(128,id)); od;
split := function(d)
  local r,s,aut,Q,zs,e;
  if IsCyclic(d) then
    r:=First(AsList(d),x->Order(x)=8);
    aut:=GroupHomomorphismByImages(d,d,[r],[r^3]);
  else
    r:=First(AsList(d),x->Order(x)=4);
    s:=First(AsList(d),x->not x in Group(r));
    aut:=GroupHomomorphismByImages(d,d,[r,s],[r^-1,r*s]);
  fi;
  Q:=AbelianGroup([4,2,2]); zs:=GeneratorsOfGroup(Q);
  e:=GroupHomomorphismByImages(Q,Group(aut),zs,[aut,aut,One(Group(aut))]);
  test(SemidirectProduct(Q,e,d));
end;;
for d in [CyclicGroup(8),DihedralGroup(8),QuaternionGroup(8)] do split(d); od;
Print("ORDER128 TESTS ",record," failures=",failures,"\n");
QUIT;
