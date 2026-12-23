# All-target rows, central displacement, and the rank-two dichotomy.
U1Library:=true;;
Read("U1_check.g");;
U1Universal:=function(Y,m,checkAut)
  local S,H,g,rows,z,y,L,v,F,r,s,b,terms,gens,small,A,fix,normal,w,alpha,W,p,act,st;
  S:=U1S(Y); if Size(S)<4 then return 0; fi;
  H:=Filtered(Elements(U1Z2(Y)),x->Order(x)=2);
  g:=MinimalGeneratingSet(Y); F:=GF(2); rows:=fail;
  for z in Filtered(Elements(S),x->Order(x)=2) do
    L:=[];
    for y in H do
      v:=List(g,x->Comm(y,x));
      if ForAll(v,t->t=One(Y) or t=z) and z in v then
        AddSet(L,List(v,t->U1Bit(t=z)*One(F)));
      fi;
    od;
    if rows=fail then rows:=L; else rows:=Intersection(rows,L); fi;
    if IsEmpty(rows) then return 0; fi;
  od;
  U1Need(ForAll(rows,r->ForAll(rows,s->r=s or r+s in rows)),"all-target rows not additive");
  gens:=GeneratorsOfGroup(CyclicGroup(2)); b:=gens[1];
  terms:=List(rows,r->Kernel(GroupHomomorphismByImages(Y,Group(b),g,List(r,c->b^IntFFE(c)))));
  U1Need(ForAll(terms,k->IsSubgroup(k,Centre(Y))),"row does not annihilate Z");
  if m>0 then
    small:=Filtered(Elements(Y),x->x^m=One(Y));
    U1Need(ForAll(terms,k->ForAny(small,x->not x in k)),"row missed all small elements");
  fi;
  if not checkAut then return Length(rows); fi;
  A:=AutomorphismGroup(Y); act:=GeneratorsOfGroup(A);
  U1Need(ForAll(terms,k->ForAll(act,a->Image(a,k) in terms)),"all-target rows not characteristic");
  if U1Two(Size(A)) then
    fix:=Filtered(terms,k->ForAll(act,a->Image(a,k)=k));
    U1Need(Length(fix)>0,"missing invariant row");
    if m>0 then
      st:=Omega(Centre(Y),2,LogInt(m,2));
      W:=Filtered(Elements(Centre(A)),t->ForAll(GeneratorsOfGroup(st),x->Image(t,x)=x));
      w:=First(Elements(S),x->Order(x)=2 and ForAll(act,a->Image(a,x)=x));
      for normal in fix do
        alpha:=GroupHomomorphismByImages(Y,Y,g,List(g,x->x*w^U1Bit(not x in normal)));
        U1Need(alpha in W and not ForAny(W,t->t^m=alpha),"universal shift root");
      od;
    fi;
  fi;
  return Length(rows);
end;;

U1Central:=function(P,B,m,stats)
  local Z,S,E,M,G,W,li,A,small,g,f,x,a,t,sc,cs,act,W2,lo,has,top,non,chi,u,Y,ss,v,L,rho,b;
  Z:=Centre(P); S:=U1S(P); E:=Exponent(Z); M:=Omega(Z,2,LogInt(m,2));
  G:=GeneratorsOfGroup(P); W:=Subgroup(B,Filtered(Elements(Centre(B)),t->ForAll(GeneratorsOfGroup(M),x->Image(t,x)=x)));
  if E<=m or Maximum(AbelianInvariants(P))<E then return; fi;
  # A long central element outside the kernel of some mod-2 reduction
  # of a surjection to C_E would split C_E off. Exclude this directly.
  top:=ClosureGroup(DerivedSubgroup(P),Agemo(P,2,LogInt(E,2)));
  if ForAny(GeneratorsOfGroup(Z),z->not z^(E/2) in top) then return; fi;
  stats[1]:=stats[1]+1;
  A:=Elements(Centre(B)); cs:=GeneratorsOfGroup(Z); small:=Agemo(Z,2,LogInt(m,2));
  has:=ForAny(Elements(W),b->Order(b)=E);
  for a in A do
    sc:=First([1,3..E-1],j->ForAll(cs,z->Image(a,z)=z^j));
    U1Need(sc<>fail,"scalar on centre");
    U1Need(ForAll(G,x->x^-1*Image(a^m,x) in small),"power displacement");
    if Order(a)=E then
      U1Need(sc mod 4=1 and ForAny(G,x->Order(x^-1*Image(a,x))=E),"full displacement");
    fi;
    if has and Order(a)=2 then U1Need(ForAll(G,x->x^-1*Image(a,x) in S),"non-elementary shift"); fi;
  od;
  if has then stats[2]:=stats[2]+1; fi;
  if Size(S)<>4 or U1Low(P,m)<>1 or IsAbelian(P) then return; fi;
  stats[3]:=stats[3]+1;
  li:=U1S(small); W2:=Filtered(Elements(W),a->a^2=One(B));
  lo:=Length(Filtered(AbelianInvariants(W),n->n<=m));
  if not U1Acts(B,S) then
    U1Need(lo>=1,"fixed short line did not give a small factor in W");
    stats[4]:=stats[4]+1;
    return;
  fi;
  if not ForAll(W2,a->ForAll(G,x->x^-1*Image(a,x) in S)) then return; fi;
  stats[5]:=stats[5]+1;
  non:=First(W2,a->ForAny(G,x->not x^-1*Image(a,x) in li));
  if non<>fail then stats[6]:=stats[6]+1; fi;
  u:=First(Elements(S),x->not x in li); v:=First(Elements(li),x->Order(x)=2);
  L:=GroupHomomorphismByImages(S,S,[u,u*v],[u,One(S)]);
  for rho in W2 do
    f:=GroupHomomorphismByImages(P,S,G,List(G,x->x^-1*Image(rho,x)));
    t:=GroupHomomorphismByImages(P,P,G,List(G,x->x*Image(L,Image(f,x))));
    U1Need(t in B and t^2=One(B) and ForAll(GeneratorsOfGroup(M),x->Image(t,x)=x),"L shift");
    for b in GeneratorsOfGroup(B) do
      U1Need(Comm(t,b)=rho^U1Bit(Image(b,u)<>u),"L commutator identity");
    od;
  od;
  chi:=First(Elements(B),b->b^m=One(B) and ForAny(GeneratorsOfGroup(S),x->Image(b,x)<>x));
  if chi=fail or Size(B)*Size(M)>4096 then return; fi;
  Y:=U1Twist(P,B,[m])[1];
  ss:=U1Universal(Y,m,Size(Y)<=1024);
  U1Need(ss=1,"not exactly one universal character");
  stats[7]:=stats[7]+1;
  if Size(Y)<=1024 then stats[8]:=stats[8]+1; fi;
end;;

U1Run2:=function()
  local n,i,P,B,stats,m,r,total,nonzero,two,more;
  stats:=[List([1..8],j->0),List([1..8],j->0)];
  total:=0; nonzero:=0; two:=0; more:=0;
  for n in [4,8,16,32,64,128] do
    for i in [1..NumberSmallGroups(n)] do
      P:=SmallGroup(n,i);
      if Size(U1S(P))>=4 and n<=64 then
        total:=total+1; r:=U1Universal(P,0,true);
        if r>0 then nonzero:=nonzero+1; fi;
        if r>1 then more:=more+1; fi;
      fi;
      if IsCyclic(P) or Exponent(Centre(P))<=2 or Maximum(AbelianInvariants(P))<Exponent(Centre(P)) then continue; fi;
      B:=AutomorphismGroup(P); if not U1Two(Size(B)) then continue; fi;
      for m in [2,4] do U1Central(P,B,m,stats[LogInt(m,2)]); od;
    od;
  od;
  Print("universal rows [tested,nonzero,multiple] = ",[total,nonzero,more],"\n");
  Print("m=2,4 [scalar,full,rank2,fixed,moved,nonsimple,universal,withAut] = ",stats,"\n");
end;;
U1NonSimple:=function()
  local K,r,x,y,z,u,pi,P,g,beta,t,rho,B,stats;
  K:=DirectProduct(DihedralGroup(8),CyclicGroup(4),CyclicGroup(2));
  r:=First(Elements(Image(Embedding(K,1))),i->Order(i)=4);
  x:=First(Elements(Image(Embedding(K,1))),i->not i in Group(r));
  y:=x*r;
  z:=First(Elements(Image(Embedding(K,2))),i->Order(i)=4);
  u:=First(Elements(Image(Embedding(K,3))),i->Order(i)=2);
  pi:=NaturalHomomorphismByNormalSubgroup(K,Group(r^2*z^2)); P:=Image(pi);
  g:=List([x,y,z,u],i->Image(pi,i)); x:=g[1]; y:=g[2]; z:=g[3]; u:=g[4];
  beta:=GroupHomomorphismByImages(P,P,g,[x*y*z,y,z^-1,u*z^2]);
  rho:=GroupHomomorphismByImages(P,P,g,[x*u,y*z^2,z,u]);
  t:=GroupHomomorphismByImages(P,P,g,[x*u,y*u,z,u]);
  B:=Group(beta,t,rho);
  U1Need(Size(B)=8 and Comm(t,beta)=rho and Centre(B)=Group(rho),"nonsimple model");
  U1Need(U1Universal(U1Twist(P,B,[2])[1],2,true)=1,"nonsimple unique row");
  Print("nonsimple displacement model |P|=",Size(P)," |B|=",Size(B)," |Y|=32 PASS\n");
end;;
U1NonSimple();;
U1Run2();;
U1Rows:=function(D,m,tag)
  local n;
  n:=U1Universal(D[1],m,true);
  U1Need(n>0,"positive control failed");
  Print("universal rows model |Y|=",Size(D[1])," m=",m," nonzero=",n,"\n");
end;;
for m in [2,4] do U1RowControl(m); od;
Print("U1 CHECK2 PASS\n");
QUIT;
