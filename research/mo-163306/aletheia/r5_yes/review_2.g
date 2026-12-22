SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

CheckCycles := function()
  local P,gens,a,b,u,v,N,M,D,tau,rho,A,W,L,cyc,pi,Q,acts,f,e,aut,verts,fixed,stab,im,orbits;
  P:=AbelianGroup([4,4,2,2]);
  gens:=IndependentGeneratorsOfAbelianGroup(P);
  A:=Filtered(gens,x->Order(x)=4); W:=Filtered(gens,x->Order(x)=2);
  a:=A[1]; b:=A[2]; u:=W[1]; v:=W[2];
  N:=Group(a,b); M:=Group(b,u,v); D:=Intersection(M,N);
  tau:=GroupHomomorphismByImages(P,P,[a,b,u,v],[b,a,v,u*v]);
  rho:=GroupHomomorphismByImages(P,P,[a,b,u,v],[a^-1,b,v,u*v]);
  if not IsCyclic(P/M) or AbelianInvariants(P/N)<>[2,2] or Size(ClosureGroup(M,N))<>Size(P) then Error("quotients"); fi;
  for f in [tau,rho] do
    if not IsBijective(f) or Image(f,N)<>N or Order(f)<>6 then Error("automorphism"); fi;
    Print("cycling |tau|=",Order(f)," |orbit G|=",Length(Set([0..5],i->Image(f^i,Group(a,b,u)))),
      " |orbit M|=",Length(Set([0..5],i->Image(f^i,M)))," |orbit D|=",Length(Set([0..5],i->Image(f^i,D))),"\n");
  od;
  pi:=NaturalHomomorphismByNormalSubgroup(P,D); Q:=Image(pi);
  gens:=GeneratorsOfGroup(Q);
  acts:=GroupHomomorphismByImages(Q,Q,gens,List(gens,x->Image(pi,Image(rho,PreImagesRepresentative(pi,x)))));
  e:=Image(pi,a^2);
  W:=Subgroup(Q,Filtered(Q,x->x^2=One(Q)));
  Print("sigma on Q order=",Order(acts)," on Omega order=",Order(Permutation(acts,AsList(W),OnPoints)),"\n");
  verts:=Filtered(AllSubgroups(W),L->Size(L)=4 and not e in L);
  cyc:=Filtered(AllSubgroups(Q),L->Size(L)=4 and IsCyclic(L));
  aut:=AutomorphismGroup(Q); im:=0;
  orbits:=[];
  for L in cyc do
    for f in aut do
      if Image(f,L)<>L or ForAny(Filtered(W,x->not x in L),x->Image(f,x)*x in L) then continue; fi;
      fixed:=Filtered(verts,X->Image(f,X)=X);
      if Length(verts)<>4 or Length(fixed)<>1 or not ForAll(verts,X->Image(f^3,X)=X)
        or not ForAll(verts,X->IsCyclic(Q/X) and Size(Intersection(L,X))=1) then Error("complement"); fi;
      Add(orbits,[Order(f),Order(Permutation(f,AsList(W),OnPoints))]);
    od;
  od;
  Print("Q all (C,cycling sigma) [order, restricted order]: ",Collected(orbits),"\n");
end;;

CheckP := function(P,S)
  local D,pi,Q,A,B,t,cos,n,k,m,T,z,val,prof,j,y,x,xp,a,e,W,L,V,w,ws,ps,u,zz,f,ct,cv,ys,h;
  if RankPGroup(P)<3 or Exponent(P)<4 then return; fi;
  for D in NormalSubgroups(P) do
    if Index(P,D)<>16 then continue; fi;
    pi:=NaturalHomomorphismByNormalSubgroup(P,D); Q:=Image(pi);
    if not IsAbelian(Q) or AbelianInvariants(Q)<>[2,2,4] then continue; fi;
    S[1]:=S[1]+1;
    A:=AsList(Q); B:=AsList(D); m:=LogInt(Exponent(P),2);
    prof:=[];
    for z in A do
      t:=PreImagesRepresentative(pi,z);
      cos:=List(B,d->d*t);
      val:=[];
      for k in [1..m] do
        n:=2^k; ct:=Number(cos,x->x^n=One(P));
        if IsAbelian(D) and t^n in D then
          T:=List(B,d->Product([0..n-1],i->d^(t^(-i))));
          if List(cos,x->x^n)<>List(T,w->w*t^n) or (ct>0 and ct<>Number(T,IsOne)) then Error("norm"); fi;
          S[2]:=S[2]+1;
        fi;
        Add(val,ct);
      od;
      Add(prof,val);
    od;
    f:=z->prof[Position(A,z)];
    e:=First(A,z->Order(z)=4)^2;
    W:=Filtered(A,z->Order(z)=2 and z<>e);
    y:=f(e); j:=PositionProperty(y,i->i>0);
    for a in Filtered(A,z->Order(z)=4 and z<z^-1) do
      zz:=f(a);
      if f(a^-1)<>zz or zz[j]<>0 then Error("minimality"); fi;
      for V in Set(List(Filtered(Combinations(W,2),p->p[1]*p[2]<>e),p->Set([p[1],p[2],p[1]*p[2]]))) do
        S[3]:=S[3]+1;
        x:=f(V[1]); xp:=f(V[1]*e);
        if not ForAll(V,w->f(w)=x) then continue; fi;
        S[4]:=S[4]+1;
        if IsAbelian(D) and 3*x[j]=y[j] then Error("Theorem 2"); fi;
        if not ForAll(V,w->f(w*e)=xp) then continue; fi;
        S[5]:=S[5]+1;
        for w in V do
          ps:=List(V,u->u*e); ps[Position(V,w)]:=w;
          if not IsCyclic(Q/Subgroup(Q,ps)) or Sum(ps,f)<>x+2*xp then Error("moved graph"); fi;
        od;
        if x+2*xp=y+2*zz then S[6]:=S[6]+1; Print("profile match ",IdGroup(P)," D abelian=",IsAbelian(D),"\n"); fi;
      od;
    od;
  od;
end;;

CheckCycles();
for sz in [16,32,64,128,256] do
  if sz<=64 then ids:=[1..NrSmallGroups(sz)];
  elif sz=128 then ids:=[696,914,988,1082,1614,1615];
  else ids:=[6647,6723,6757,7668,7676,7687,7688,10515,13325]; fi;
  stats:=[0,0,0,0,0,0];
  for id in ids do CheckP(SmallGroup(sz,id),stats); od;
  Print("order=",sz," groups=",Length(ids)," [D,norm fibres,marks,first orbit,both orbits,moved profile matches]=",stats,"\n");
od;
Print("PASS\n");
QUIT;
