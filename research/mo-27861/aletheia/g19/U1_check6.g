# Determinant obstruction. Run from g19.
U1Library:=true;;
Read("U1_check.g");;
U1MatrixAction:=function(k)
  local M,g,a,b;
  M:=AbelianGroup(IsPermGroup,[4,k]); g:=GeneratorsOfGroup(M);
  if Order(g[1])<>4 then g:=Reversed(g); fi;
  a:=GroupHomomorphismByImages(M,M,g,[g[1]*g[2]^(k/4),g[2]]);
  b:=GroupHomomorphismByImages(M,M,g,[g[1]^-1,g[2]]);
  return [M,a,b];
end;;
U1DetModel:=function()
  local V,M,H,R,Q,proj,mu,D,Y,B,S,K,W,g,h,u,A,gens,P,delta,q,v,z,
    b,a,i,j,F,alpha,C,N,X,det,coords,t,w,moved,small,sign,pc,roots;
  V:=U1MatrixAction(8); M:=U1MatrixAction(4);
  H:=Group(V[2],V[3]); R:=SemidirectProduct(H,V[1]); proj:=Projection(R);
  Q:=Group(M[2],M[3]);
  mu:=GroupHomomorphismByImages(H,Q,[V[2],V[3]],[M[2],M[3]]);
  D:=U1Prod(R,M[1],x->Image(mu,Image(proj,x)));
  Y:=D[1]; B:=D[2]; S:=D[3]; K:=Centralizer(B,S); W:=Intersection(B,Centre(Y));
  U1Need(U1Low(Y,4)=1 and Size(W)=8 and IsSubgroup(K,Centre(B)) and Centralizer(B,K)=K,"transport hypotheses");
  g:=MinimalGeneratingSet(S);
  coords:=List([0..15],j->g[1]^(j mod 4)*g[2]^QuoInt(j,4));
  det:=function(x)
    local a,b;
    a:=Position(coords,g[1]^x)-1; b:=Position(coords,g[2]^x)-1;
    return ((a mod 4)*QuoInt(b,4)-(b mod 4)*QuoInt(a,4)) mod 4;
  end;
  C:=Subgroup(Y,Filtered(Elements(Y),y->det(y)=1));
  small:=First(Elements(B),x->Order(x)=2 and det(x)=3);
  U1Need(Index(Y,C)=2 and IsSubgroup(C,Centre(Y)) and small<>fail,"determinant character");
  A:=AutomorphismGroup(Y); gens:=Concatenation(GeneratorsOfGroup(B),g);
  P:=GroupHomomorphismByImages(Y,B,gens,Concatenation(GeneratorsOfGroup(B),[One(B),One(B)]));
  moved:=0;
  for a in GeneratorsOfGroup(A) do
    h:=GroupHomomorphismByImages(B,B,GeneratorsOfGroup(B),List(GeneratorsOfGroup(B),x->Image(P,Image(a,x))));
    U1Need(h<>fail and IsBijective(h) and Image(h,K)=K,"acting block");
    delta:=v->PreImagesRepresentative(h,Image(P,Image(a,v)));
    U1Need(ForAll(g,v->delta(v) in K),"graph centralizes whole module");
    q:=GroupHomomorphismByImages(S,S,g,List(g,v->Image(a,v*delta(v)^-1)));
    U1Need(q<>fail and IsBijective(q) and ForAll(g,v->ForAll(gens,y->
       Image(q,v^y)=Image(q,v)^Image(a,y))),"full transporter");
    U1Need(Image(a,C)=C,"determinant not invariant");
    if Image(a,S)<>S then moved:=moved+1; fi;
  od;
  z:=First(Elements(U1S(Y)),x->Order(x)=2 and ForAll(GeneratorsOfGroup(A),a->Image(a,x)=x));
  U1Need(z<>fail,"fixed target");
  alpha:=GroupHomomorphismByImages(Y,Y,gens,List(gens,x->x*z^U1Bit(not x in C)));
  U1Need(alpha in Centre(A) and Image(alpha,small)<>small and Order(alpha)=2,"invariant shift");
  F:=Omega(Centre(Y),2,2);
  roots:=Filtered(Elements(Centre(A)),a->ForAll(GeneratorsOfGroup(F),v->Image(a,v)=v) and a^4=alpha);
  U1Need(IsEmpty(roots),"fourth root");
  Print("determinant model [|Y|, |Aut Y|, moving generators, index, roots] = ",
        [Size(Y),Size(A),moved,Index(Y,C),Length(roots)],"\n");
end;;
U1DetModel();;
U1Rows:=function(D,m,tag)
  local X,C,N,gens,a,M,u,v;
  if m<>4 then return; fi;
  X:=D[1]; C:=D[2]; N:=D[3]; gens:=Concatenation(GeneratorsOfGroup(C),GeneratorsOfGroup(N));
  a:=GroupHomomorphismByImages(X,X,gens,Concatenation(GeneratorsOfGroup(C),List(GeneratorsOfGroup(N),Inverse)));
  M:=Omega(Centre(X),2,2);
  u:=First(Elements(Intersection(M,N)),x->Order(x)=4);
  v:=First(Elements(Intersection(M,C)),x->Order(x)=4);
  U1Need(IsBijective(a) and Order(a)=2 and Group(u,v)=M and Image(a,u)=u^-1 and Image(a,v)=v,"inversion matrix");
  Print("incoming inversion [|X|, |M|, determinant mod 4] = ",[Size(X),Size(M),3],"\n");
end;;
U1RowControl(4);;
Print("U1 CHECK6 PASS\n");
QUIT_GAP(0);
