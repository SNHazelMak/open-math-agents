Read("../screenlib.g");;
ScreenSelfTest();
SizeScreen([150,100]);;

# Work in Sym(Elements(P)). These are the second coordinates in T.
# The first coordinate of each E+ element is 1. For each tested E,
# use the projected pointwise centralizer witnesses (pi(h),conj_h).
Trial := function(pi,p,c)
  local P,Q,N,X,V,d,g,S,ys,u,f,E,H,conj,de,B,a,b,lift,W,lower;
  P:=Source(pi); Q:=Image(pi); N:=Kernel(pi); X:=Elements(P);
  V:=Filtered(Elements(Intersection(N,Center(P))),v->v^p=One(P));
  d:=Number(AbelianInvariants(Q),n->n mod p=0);
  g:=SmallGeneratingSet(Q); S:=[];
  for ys in Tuples(V,Length(g)) do
    u:=GroupHomomorphismByImages(Q,P,g,ys);
    if u<>fail then
      f:=PermList(List(X,x->Position(X,x*Image(u,Image(pi,x)))));
      if f=fail or not ForAll(X,x->Image(pi,X[Position(X,x)^f])=Image(pi,x)) then
        Error("invalid shear");
      fi;
      Add(S,f);
    fi;
  od;
  S:=Set(S);
  if Length(S)<>Length(V)^d then Error("shear count"); fi;
  conj:=h->PermList(List(X,x->Position(X,x^h)));
  for E in AllSubgroups(N) do
    if not IsAbelian(E) or not ForAll(Elements(E),x->x^p=One(P)) then continue; fi;
    H:=Centralizer(P,E);
    if Image(pi,H)<>Q then continue; fi;
    de:=Set(Elements(E),conj);
    B:=[];
    for a in de do
      for b in S do Add(B,a*b); od;
    od;
    B:=Set(B);
    if Intersection(de,S)<>[()] or Size(Group(B))<>Length(B) or
       not IsAbelian(Group(B)) or not ForAll(B,a->a^p=()) then Error("E+ structure"); fi;
    lift:=Filtered(X,h->ForAll(B,b->conj(h)*b=b*conj(h)));
    if not IsSubset(lift,Elements(H)) or Set(lift,h->Image(pi,h))<>Set(Elements(Q)) then
      Error("projected centralizer");
    fi;
    W:=Intersection(Elements(E),V);
    if Length(B)*Length(W)<>Size(E)*Length(V)^d then Error("exact formula"); fi;
    lower:=Size(E)*Length(V)^(d-1);
    if Length(B)<lower then Error("lower bound"); fi;
    c.adm:=c.adm+1;
    if Length(W)<Size(E) then c.noncentral:=c.noncentral+1; fi;
    if d>=2 and Length(V)>1 then
      c.strict:=c.strict+1;
      if Length(B)=lower then c.sharp:=c.sharp+1; fi;
      if Length(B)<p*Size(E) then Error("strict increase"); fi;
    elif d>=2 then
      c.noV:=c.noV+1;
    fi;
  od;
  c.covers:=c.covers+1;
end;;

# For abelian Q, T = Q x R; R consists of all automorphisms fixing every coset.
Edges := function()
  local Q,P,pi,K,R,A,t,cosets,g;
  Q:=ElementaryAbelianGroup(4); P:=DirectProduct(Q,CyclicGroup(2));
  pi:=Projection(P,1); K:=Kernel(pi);
  Print("k=0: d=2 |V0|=",Size(Intersection(K,Center(P)))," |N0|=",Size(K),
        " unsplit-off product bound=",2*Size(K),"\n");
  if Size(K)<>2 then Error("k=0 control"); fi;
  Q:=ElementaryAbelianGroup(9); P:=DirectProduct(Q,CyclicGroup(3));
  pi:=Projection(P,1); K:=Kernel(pi); g:=GeneratorsOfGroup(P);
  A:=AutomorphismGroup(P);
  R:=Filtered(Elements(A),a->ForAll(g,x->Image(pi,Image(a,x))=Image(pi,x)));
  t:=Group(R);
  Print("C3^3 -> C3^2: |V0|=",Size(K)," |R|=",Size(t)," |Z(R)|=",Size(Center(t)),"\n");
  if Size(t)<>18 or Size(Center(t))<>1 then Error("propagation control"); fi;
  Q:=ElementaryAbelianGroup(4); P:=DirectProduct(Q,CyclicGroup(6));
  pi:=Projection(P,1);
  Print("V4 x C6 -> V4: |N|=",Size(Kernel(pi))," d=2 p=2 nonintegral log\n");
end;;
Edges();
c4v:=rec(covers:=0,adm:=0,strict:=0,sharp:=0,noncentral:=0,noV:=0);;
for n4v in [8,12,16,18,24,27,32] do
  for i4v in [1..NrSmallGroups(n4v)] do
    P4v:=SmallGroup(n4v,i4v);
    for N4v in NormalSubgroups(P4v) do
      for p4v in PrimeDivisors(Gcd(Size(N4v),Index(P4v,N4v))) do
        if Index(P4v,N4v) mod (p4v^2) = 0 then
          Trial(NaturalHomomorphismByNormalSubgroup(P4v,N4v),p4v,c4v);
        fi;
      od;
    od;
  od;
  Print("Through order ",n4v," cumulative ",c4v,"\n");
od;
Print("VERIFIER PASS\n");
QUIT;
