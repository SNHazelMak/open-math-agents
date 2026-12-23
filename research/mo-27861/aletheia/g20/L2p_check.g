# Run from g20. All successors are images of genuine automorphism groups.
Read("../screenlib.g");;
ScreenSelfTest();
SizeScreen([240,50]);;
stats := rec(total:=0, class2:=0, cyclic:=0, planes:=0, odd:=0,
             twists:=0, shear:=0, binary:=0, displacements:=0,
             metacyclic:=0, full:=0, drops:=0);;

AssertL2 := function(test, msg)
  if not test then Error(msg); fi;
end;;

# Choose orthogonal pairs in successive centralizers, checking splitting.
PlanesL2 := function(G,Z)
  local H,L,m,x,y,K;
  L:=[]; H:=G;
  while Size(H)>Size(Z) do
    m:=Exponent(H/Z);
    x:=First(GeneratorsOfGroup(H),a->not a^(m/2) in Z);
    y:=First(GeneratorsOfGroup(H),a->Order(Comm(x,a))=m);
    AssertL2(x<>fail and y<>fail,"missing symplectic pair");
    K:=Subgroup(G,Concatenation([x,y],GeneratorsOfGroup(Z)));
    H:=Centralizer(H,K);
    AssertL2(Size(K)=Size(Z)*m^2 and Intersection(H,K)=Z and
             Size(H)*Product(L,p->p[3]^2)*m^2=Size(G),"splitting");
    Add(L,[x,y,m]); stats.planes:=stats.planes+1;
  od;
  return L;
end;;

# Test the order-three map on a plane after changing its two powers.
OddL2 := function(G,Z,u,v,n)
  local K,H,gen,a;
  K:=Subgroup(G,Concatenation([u,v],GeneratorsOfGroup(Z)));
  H:=Centralizer(G,K);
  AssertL2(Order(Comm(u,v))=n and Size(H)*n^2=Size(G)
           and u^n=v^n and Order(u^n)=2,"odd plane");
  gen:=GeneratorsOfGroup(H);
  a:=GroupHomomorphismByImages(G,G,Concatenation([u,v],gen),
                                  Concatenation([v,(u*v)^-1],gen));
  AssertL2(a<>fail and IsBijective(a) and Order(a)=3,"odd map");
  stats.odd:=stats.odd+1;
end;;

CheckPairL2 := function(G,Z,E,L)
  local p,q,m,n,x,y,u,v,z,t,i,j,gen,a,b;
  z:=First(GeneratorsOfGroup(Z),g->Order(g)=E);
  t:=z^(E/2);
  for p in L do
    m:=p[3];
    for i in [1,2] do
      x:=p[i]; y:=p[3-i];
      if E>=4 and Order(x^m)<E then
        gen:=GeneratorsOfGroup(Centralizer(G,Subgroup(G,[x,y])));
        a:=GroupHomomorphismByImages(G,G,Concatenation([x,y],gen),
                                    Concatenation([x,y*x^(E/2)],gen));
        AssertL2(a<>fail and IsBijective(a),"half shear");
        stats.shear:=stats.shear+1;
      fi;
      if Order(x^m)=E then
        for q in L do
          if p=q then continue; fi;
          n:=q[3];
          if not ForAll(q{[1,2]},w->(w^n)^(E*GcdInt(n,m)/n)=One(G)) then continue; fi;
          a:=First([0..m*E-1],k->(q[1]*x^k)^n=t);
          b:=First([0..m*E-1],k->(q[2]*x^k)^n=t);
          AssertL2(a<>fail and b<>fail,"twist powers");
          u:=q[1]*x^a; v:=q[2]*x^b;
          OddL2(G,Z,u,v,n); stats.twists:=stats.twists+1;
        od;
      fi;
    od;
    if E=2 then
      a:=Filtered([p[1],p[2],p[1]*p[2]],g->g^2=t);
      if Length(a)=3 then OddL2(G,Z,a[1],a[2],2);
      else
        AssertL2(Length(a)=1,"D8 plane");
        if Length(L)>1 then
          q:=First(L,r->r<>p);
          x:=First([q[1],q[2],q[1]*q[2]],g->g^2=t);
          b:=Filtered([p[1],p[2],p[1]*p[2]],g->g^2=One(G));
          OddL2(G,Z,b[1]*x,b[2]*x,2);
        fi;
      fi;
    fi;
  od;
end;;

MetacyclicL2 := function(G,A,E,m,x,y)
  local phi,R,T,S,D,b,c,e,gens,alpha;
  phi:=function(u,v)
    local a;
    a:=GroupHomomorphismByImages(G,G,[x,y],[u,v]);
    AssertL2(a<>fail and IsBijective(a),"family automorphism");
    return a;
  end;
  R:=k->phi(x^k,y);
  T:=k->phi(x*y^k,y^(1+E*k/2));
  S:=phi(x,x^E*y);
  # GAP acts on the right, so products below reverse function composition.
  AssertL2(T(1)*S=S*T(1)*R(1+E),"commutator with S");
  AssertL2(R(-1)*S*R(-1)=S^-1,"S inverted");
  gens:=[S,R(-1),R(5)];
  for b in [0..m-1] do
    Add(gens,T(b));
    AssertL2(R(-1)*T(b)*R(-1)=T(-b)*R(1+E*b),"conjugate of T");
    for c in [0..m-1] do
      AssertL2(T(c)*T(b)=T(b+c+E*b*c/2),"T product");
    od;
  od;
  AssertL2(Size(Group(gens))=Size(A) and Size(A)=m^2*m*E/2,"generation");
  e:=Maximum(AbelianInvariants(A));
  AssertL2(e=Maximum(2,E/4),"family abelian exponent");
  if m>=4 then
    alpha:=phi(x^(1+m),y*x^(m*E/2));
    AssertL2(Order(alpha)=E and ForAll(gens,g->g*alpha=alpha*g),"sharp centre");
  fi;
  stats.metacyclic:=stats.metacyclic+1;
end;;

OneL2 := function(n,i)
  local G,Z,E,L,aut,iso,A,C,a,alpha,F,f,gens,vals,full,p,m,x,y,e,j,model;
  G:=SmallGroup(n,i);
  stats.total:=stats.total+1;
  if IsAbelian(G) or NilpotencyClassOfGroup(G)<>2 then return; fi;
  stats.class2:=stats.class2+1;
  Z:=Center(G);
  if not IsCyclic(Z) then return; fi;
  stats.cyclic:=stats.cyclic+1;
  E:=Size(Z); L:=PlanesL2(G,Z);
  CheckPairL2(G,Z,E,L);
  aut:=AutomorphismGroup(G);
  if not IsPGroup(aut) then return; fi;
  iso:=IsomorphismPcGroup(aut); A:=Image(iso); C:=Center(A);
  stats.binary:=stats.binary+1;
  if E=2 then
    AssertL2([n,i]=[8,3] and SafeId(A)=[8,3],"extraspecial endpoint");
    return;
  fi;
  gens:=GeneratorsOfGroup(G);
  for a in Elements(C) do
    alpha:=PreImagesRepresentative(iso,a);
    vals:=List(gens,g->g^-1*Image(alpha,g));
    f:=GroupHomomorphismByImages(G,Z,gens,vals);
    AssertL2(f<>fail and Size(Image(f)) mod Order(a)=0,"displacement");
    if Order(a)=E then
      AssertL2(IsSurjective(f) and Length(L)=1,"primitive plane");
      for p in L do for j in [1,2] do
        x:=p[j];
        if Order(Image(f,x))=E then
          AssertL2(Order(x^p[3])=E,"primitive power");
        fi;
      od; od;
    fi;
    stats.displacements:=stats.displacements+1;
  od;
  p:=L[1]; m:=p[3];
  model:=Length(L)=1 and ForAny([1,2],j->Order(p[j]^m)=E);
  if model then
    j:=First([1,2],k->Order(p[k]^m)=E);
    x:=p[j]; y:=p[3-j];
    y:=First(List([0..E-1],k->y*x^k),g->g^m=One(G));
    AssertL2(y<>fail,"normalization");
    y:=First(List([1,3..m-1],k->y^k),g->Comm(x,g)=x^E);
    AssertL2(y<>fail,"commutator normalization");
    MetacyclicL2(G,A,E,m,x,y);
  fi;
  full:=Exponent(C)=E;
  e:=Maximum(AbelianInvariants(A));
  AssertL2(full=(model and m>=4) and Minimum(e,Exponent(C))<E,"main local test");
  if full then stats.full:=stats.full+1; else stats.drops:=stats.drops+1; fi;
  Print("binary ",[n,i]," E=",E," planes=",List(L,p->p[3])," Aut=",Size(A),
        " expZAut=",Exponent(C)," expAutAb=",e,"\n");
end;;

for n in List([0..8],i->2^i) do
  for i in [1..NrSmallGroups(n)] do OneL2(n,i); od;
  Print("done ",n," cumulative ",stats.total," class2=",stats.class2,
        " cyclic=",stats.cyclic," time(ms)=",Runtime(),"\n");
od;
Print(stats,"\nL2p CHECK PASS\n");
QUIT;
