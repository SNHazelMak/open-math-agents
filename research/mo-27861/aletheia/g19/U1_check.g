# U1: local checks and positive controls. Run from g19.
Read("../screenlib.g");;
ScreenSelfTest();;
SizeScreen([180,40]);;
U1Need:=function(test,why) if not test then Error(why); fi; end;;
U1Two:=n->2^LogInt(n,2)=n;;
U1Bit:=function(test) if test then return 1; fi; return 0; end;;
U1S:=G->Omega(Centre(G),2,1);;
U1Low:=function(G,m)
  return Length(Filtered(AbelianInvariants(Centre(G)),n->n<=m));
end;;
U1Z2:=function(G)
  local pi;
  pi:=NaturalHomomorphismByNormalSubgroup(G,Centre(G));
  return PreImage(pi,Centre(Image(pi)));
end;;
U1Acts:=function(B,S)
  return ForAny(GeneratorsOfGroup(B),a->ForAny(GeneratorsOfGroup(S),x->Image(a,x)<>x));
end;;
U1Prod:=function(B,M,action)
  local iso,H,g,acts,rep,G,pc;
  if Size(B)=1 then return [M,TrivialSubgroup(M),M]; fi;
  iso:=IsomorphismPermGroup(B); H:=Image(iso); g:=GeneratorsOfGroup(H);
  acts:=List(g,x->action(PreImagesRepresentative(iso,x)));
  rep:=GroupHomomorphismByImages(H,Group(acts),g,acts);
  G:=SemidirectProduct(H,rep,M); pc:=IsomorphismPcGroup(G);
  return [Image(pc),Image(pc,Image(Embedding(G,1))),Image(pc,Image(Embedding(G,2)))];
end;;
U1Twist:=function(P,B,tw)
  local parts,M,L,g,i,act;
  parts:=List(tw,a->Omega(Centre(P),2,LogInt(a,2)));
  M:=DirectProduct(parts); L:=[];
  for i in [1..Length(parts)] do
    Append(L,List(GeneratorsOfGroup(parts[i]),x->[i,x]));
  od;
  g:=List(L,t->Image(Embedding(M,t[1]),t[2]));
  act:=b->GroupHomomorphismByImages(M,M,g,List(L,t->Image(Embedding(M,t[1]),Image(b,t[2]))));
  return U1Prod(B,M,act);
end;;
U1Split:=function(D,m)
  local X,B,M,U,W;
  X:=D[1]; B:=D[2]; M:=D[3];
  U:=Intersection(M,Centre(X)); W:=Intersection(B,Centre(X));
  U1Need(Size(U)>1 and m mod Exponent(M)=0 and Size(Centre(X))=Size(U)*Size(W),"centre");
  U1Need(not IsSubgroup(FrattiniSubgroup(X),M),"low generator");
  U1Need(U1Low(X,m)=Length(AbelianInvariants(U))+Length(Filtered(AbelianInvariants(W),n->n<=m)),"small factors");
  return [U,W];
end;;

# Given a mover, construct the small-order mover, not just its character.
U1Shear:=function(D,m,A)
  local X,B,M,U,W,u,beta,x,g,h,delta,all,images,s;
  X:=D[1]; B:=D[2]; M:=D[3]; U:=Intersection(Centre(X),M); W:=Intersection(Centre(X),B);
  if not IsCyclic(U) or U1Low(X,m)<>1 then return false; fi;
  u:=First(Elements(U),x->Order(x)=2);
  beta:=First(GeneratorsOfGroup(A),x->Image(x,u)<>u);
  if beta=fail then return false; fi;
  U1Need(Size(Intersection(M,Image(beta,M)))=1 and Size(Intersection(M,Image(beta,B)))=1,"disjoint copies");
  U1Need(Size(CommutatorSubgroup(M,Image(beta,M)))=1,"commuting copies");
  x:=Concatenation(GeneratorsOfGroup(M),GeneratorsOfGroup(B));
  g:=GroupHomomorphismByImages(X,B,x,Concatenation(List(GeneratorsOfGroup(M),i->One(B)),GeneratorsOfGroup(B)));
  h:=GroupHomomorphismByImages(B,B,GeneratorsOfGroup(B),List(GeneratorsOfGroup(B),i->Image(g,Image(beta,i))));
  U1Need(IsBijective(h),"complement automorphism");
  delta:=GroupHomomorphismByImages(M,B,GeneratorsOfGroup(M),List(GeneratorsOfGroup(M),i->PreImagesRepresentative(h,Image(g,Image(beta,i)))));
  U1Need(IsInjective(delta) and Size(CommutatorSubgroup(M,Image(delta)))=1,"injective shear");
  all:=GeneratorsOfGroup(M);
  U1Need(ForAll(all,n->ForAll(GeneratorsOfGroup(B),b->Image(delta,n^b)=Image(delta,n)^b)),"equivariance");
  images:=Concatenation(List(all,i->i*Image(delta,i)),GeneratorsOfGroup(B));
  s:=GroupHomomorphismByImages(X,X,x,images);
  U1Need(s<>fail and IsBijective(s) and Image(s,u)<>u and m mod Order(s)=0,"small-order mover");
  return true;
end;;

# Compute all characteristic commutator rows by their kernels. Check fixed
# rows by computing full Aut, then test each induced central involution.
U1Rows:=function(D,m,tag)
  local Y,B,M,Z,U,W,S,H,L,small,gen,rows,y,f,ker,C,A,good,V,w,alpha,iso,T,rho,ct,pre,fix,ss;
  Y:=D[1]; B:=D[2]; M:=D[3]; Z:=Centre(Y); U:=Intersection(Z,M); W:=Intersection(Z,B);
  S:=Omega(M,2,1); H:=U1S(U1Z2(Y)); L:=U1S(W);
  U1Need(Size(S)=4 and U1Low(Y,m)=1 and Size(Intersection(S,Z))=2,"row hypotheses");
  U1Need(IsSubgroup(H,S) and L=Intersection(U1S(Y),Agemo(Z,2,LogInt(m,2))),"intrinsic subgroups");
  small:=Filtered(Elements(Y),x->x^m=One(Y));
  gen:=MinimalGeneratingSet(Y); C:=CyclicGroup(2); w:=GeneratorsOfGroup(C)[1]; rows:=[];
  for y in Elements(H) do
    f:=GroupHomomorphismByImages(Y,C,gen,List(gen,x->w^U1Bit(not Comm(y,x) in L)));
    U1Need(f<>fail,"commutator homomorphism");
    ker:=Kernel(f);
    if Size(ker)<Size(Y) then
      U1Need(IsSubgroup(ker,Z) and ForAny(small,x->not x in ker),"row detection");
      AddSet(rows,ker);
    fi;
  od;
  U1Need(Length(rows)>0 and U1Two(Length(rows)+1),"nonzero space");
  A:=AutomorphismGroup(Y); iso:=IsomorphismPcGroup(A); T:=Image(iso);
  U1Need(U1Two(Size(A)),"positive control requires two-group Aut");
  U1Need(ForAll(rows,k->ForAll(GeneratorsOfGroup(A),a->Image(a,k) in rows)),"characteristic row space");
  good:=Filtered(rows,k->ForAll(GeneratorsOfGroup(A),a->Image(a,k)=k));
  U1Need(Length(good)>0,"no fixed row");
  V:=Omega(Z,2,LogInt(m,2));
  fix:=Filtered(Elements(Centre(T)),a->ForAll(GeneratorsOfGroup(V),z->Image(PreImagesRepresentative(iso,a),z)=z));
  ss:=Filtered(Elements(U1S(Y)),z->Order(z)=2 and ForAll(GeneratorsOfGroup(A),a->Image(a,z)=z));
  U1Need(Length(ss)>0,"fixed target");
  ct:=0;
  for rho in good do
    for w in ss do
      alpha:=GroupHomomorphismByImages(Y,Y,gen,List(gen,x->x*w^U1Bit(not x in rho)));
      pre:=Image(iso,alpha);
      U1Need(Order(pre)=2 and pre in fix and not ForAny(fix,t->t^m=pre),"root obstruction");
      ct:=ct+1;
    od;
  od;
  U1Need(ForAll(fix,t->ForAll(small,x->Image(PreImagesRepresentative(iso,t^m),x)=x)),"power fixes small elements");
  Print("rows ",tag," |Y|=",Size(Y)," m=",m," |Aut Y|=",Size(A)," nonzero=",Length(rows)," fixed=",Length(good)," shifts=",ct,"\n");
end;;

U1Census:=function(tw)
  local m,n,i,P,B,Z,S,M,W,D,X,F,U,low,stats,Q,J,t,E0,gs,hit,E,el,deg;
  m:=Maximum(tw); stats:=List([1..15],k->0);
  for n in [2,4,8,16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      P:=SmallGroup(n,i);
      B:=AutomorphismGroup(P); if not U1Two(Size(B)) then continue; fi;
      Z:=Centre(P); S:=U1S(P); M:=Omega(Z,2,LogInt(m,2));
      W:=Subgroup(B,Filtered(Elements(Centre(B)),b->ForAll(GeneratorsOfGroup(M),z->Image(b,z)=z)));
      stats[1]:=stats[1]+1;
      Q:=Filtered(Elements(P),x->x^m=One(P));
      U1Need(ForAll(GeneratorsOfGroup(W),w->ForAll(Q,x->Image(w^m,x)=x)),"power lemma");
      E:=Exponent(Z);
      for t in Elements(W) do
        el:=List(GeneratorsOfGroup(P),x->x^-1*Image(t,x));
        deg:=Maximum(List(el,Order));
        U1Need(ForAll(el,x->x in Z) and Order(t)<=deg and deg<=E,"displacement exponent");
        if deg>1 then
          U1Need(ForAll(GeneratorsOfGroup(P),x->Order(x^-1*Image(t^2,x))<=deg/2),"squaring displacement");
        fi;
      od;
      if Exponent(W)=E and E>m then
        stats[12]:=stats[12]+1;
        U1Need(not IsAbelian(P),"abelian exponent equality");
      fi;
      if IsSubgroup(FrattiniSubgroup(P),S) then
        gs:=MinimalGeneratingSet(P);
        E0:=Filtered(Elements(Centre(B)),b->ForAll(gs,x->x^-1*Image(b,x) in S));
        hit:=ForAny(Elements(P),x->not x in FrattiniSubgroup(P) and ForAll(E0,b->Image(b,x)=x));
        if hit then
          stats[2]:=stats[2]+1;
          J:=IsomorphismPcGroup(B); t:=U1Z2(Image(J));
          U1Need(not U1Acts(PreImage(J,t),S),"second centre action");
          if Size(S)>2 then stats[3]:=stats[3]+1; fi;
        fi;
        if Maximum(AbelianInvariants(P))>m then
          stats[9]:=stats[9]+1;
          U1Need(ForAll(E0,b->b in W),"fixed shift in W");
          if Size(S)>2 and U1Acts(B,S) then stats[10]:=stats[10]+1; fi;
          if ForAny(Q,x->not x in FrattiniSubgroup(P)) and ForAll(AbelianInvariants(W),k->k>m) then
            U1Need(hit,"common fixed vector");
            stats[11]:=stats[11]+1;
          fi;
        fi;
      fi;
      if Size(B)*Product(tw,a->Size(Omega(Z,2,LogInt(a,2))))>4096 then continue; fi;
      D:=U1Twist(P,B,tw); X:=D[1]; F:=U1Split(D,m); U:=F[1]; low:=U1Low(X,m);
      stats[4]:=stats[4]+1;
      U1Need(Size(F[2])=Size(W) and Length(AbelianInvariants(U))>=Length(tw),"twist factors");
      U1Need(Exponent(Centre(X))<=E and Size(X)=Size(B)*Size(D[3]),"order and central exponent");
      if E<=m then
        stats[13]:=stats[13]+1;
        U1Need(Size(X)>=Size(P) and (Size(X)>Size(P) or Size(P)=2),"short exponent growth");
      fi;
      if not IsAbelian(P) then
        U1Need(Size(F[2])>1,"missing inner central element");
        if Size(X)<=256 then
          stats[14]:=stats[14]+1;
          U1Need(Size(AutomorphismGroup(X))*Size(Centre(X))>Size(X),"outer shear");
        fi;
      fi;
      if m=2 and Size(S)>=4 and not U1Acts(B,S) and Size(X)<=256 then
        stats[15]:=stats[15]+1;
        U1Need(Size(AutomorphismGroup(X)) mod 3=0,"direct elementary factor");
      fi;
      if low=1 then stats[5]:=stats[5]+1; fi;
      if Size(S)>=4 and IsCyclic(U) then
        stats[6]:=stats[6]+1;
        U1Need(IsSubgroup(DerivedSubgroup(X),U1S(U)),"derived involution");
      fi;
      if low=1 and Size(F[2])>1 and Size(X)<=1024 then
        stats[7]:=stats[7]+1;
        if U1Shear(D,m,AutomorphismGroup(X)) then stats[8]:=stats[8]+1; fi;
      fi;
    od;
  od;
  Print("census ",tw," [inputs, Z2, Z2ncyc, products, low1, derived, shearTests, movers, E0, E0act, hit, full, growth, outer, GL] = ",stats,"\n");
end;;

# A split input with a known mover, including a mover not itself of
# small order (multiply a shear by a suitable complement automorphism).
U1MoveControl:=function(m)
  local q,K,g,y,z,u,v,a,G,pc,X,x,D,A;
  q:=2*m; K:=AbelianGroup(IsPermGroup,[q,q,m,m]);
  g:=GeneratorsOfGroup(K); y:=g[1]; z:=g[2]; u:=g[3]; v:=g[4];
  a:=GroupHomomorphismByImages(K,K,g,[y*z,z,u*v,v]);
  G:=SemidirectProduct(Group(a),K); pc:=IsomorphismPcGroup(G); X:=Image(pc);
  x:=Image(pc,Image(Embedding(G,1),a));
  g:=List(g,b->Image(pc,Image(Embedding(G,2),b)));
  D:=[X,Group(x,g[1],g[2]),Group(g[3],g[4])]; U1Split(D,m);
  g:=Concatenation([x],g);
  a:=GroupHomomorphismByImages(X,X,g,[x*g[3],g[2],g[3],g[4]*g[2]^2,g[5]*g[3]^2]);
  U1Need(IsBijective(a) and Order(a)>m,"large mover");
  A:=Group(a);
  U1Need(U1Shear(D,m,A),"control shear");
  Print("shear control |X|=",Size(X)," m=",m," input mover order=",Order(a),"\n");
end;;

# (D16 * C_(2m)) acting on C_m x C2 by a reflection transvection.
U1RowControl:=function(m)
  local K,r,s,z,pi,B,N,M,g,a,D,H;
  K:=DirectProduct(DihedralGroup(16),CyclicGroup(2*m));
  r:=First(Elements(Image(Embedding(K,1))),x->Order(x)=8);
  s:=First(Elements(Image(Embedding(K,1))),x->not x in Group(r));
  z:=First(Elements(Image(Embedding(K,2))),x->Order(x)=2*m);
  pi:=NaturalHomomorphismByNormalSubgroup(K,Group(r^4*z^m)); B:=Image(pi);
  N:=Image(pi,Group(r,z)); M:=AbelianGroup(IsPermGroup,[m,2]); g:=GeneratorsOfGroup(M);
  a:=GroupHomomorphismByImages(M,M,g,[g[1],g[2]*g[1]^(m/2)]);
  U1Need(IsSubgroup(N,U1Z2(B)) and Order(Image(pi,s))=2 and not Image(pi,s) in N,"control character");
  D:=U1Prod(B,M,b->a^U1Bit(not b in N)); H:=U1Split(D,m);
  U1Rows(D,m,"model");
end;;
if not IsBound(U1Library) then
  for tw in [[2],[4],[2,2]] do U1Census(tw); od;
  for m in [2,4] do U1MoveControl(m); U1RowControl(m); od;
  Print("U1 CHECK PASS\n");
  QUIT_GAP(0);
fi;
