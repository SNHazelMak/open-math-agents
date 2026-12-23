# A4: test of the strictness bound (1) of L2p4:
#   a(Aut P) - a(P) >= h - r + m*max(0, r-h)
# for every non-normal maximum elementary abelian M (up to conjugacy), N = normal closure,
# L = Z(N)[p], W = P/N, h = dim H^1(W,L), m = dim N/([P,N] N^p L), with exact a(Aut P).
Read("A4_lib.g");;

# dim Z^1(W,L) by brute force linear algebra over all elements of W
A4H1:=function(P,N,L,p)
  local hom,W,els,n,Lb,ell,F,act,rows,x,y,i,j,k,xi,yi,xyi,row,nul,coords,r,t;
  hom:=NaturalHomomorphismByNormalSubgroup(P,N);
  W:=Image(hom); els:=AsList(W); n:=Length(els);
  F:=GF(p);
  Lb:=Pcgs(L); ell:=Length(Lb);
  if ell=0 then return 0; fi;
  coords:=g->List(ExponentsOfPcElement(Lb,g),e->e*One(F));
  # matrix of t_x acting on L: rows = images of basis
  act:=List(els,w->List(Lb,b->coords(b^(PreImagesRepresentative(hom,w)^-1))));
  # unknowns f(x)_k at index (pos(x)-1)*ell + k
  rows:=[];
  for i in [1..n] do for j in [1..n] do
    xyi:=Position(els,els[i]*els[j]);
    for k in [1..ell] do
      row:=ListWithIdenticalEntries(n*ell,Zero(F));
      # f(x) + x.f(y) - f(xy) = 0, component k
      row[(i-1)*ell+k]:=row[(i-1)*ell+k]+One(F);
      for t in [1..ell] do
        row[(j-1)*ell+t]:=row[(j-1)*ell+t]+act[i][t][k];
      od;
      row[(xyi-1)*ell+k]:=row[(xyi-1)*ell+k]-One(F);
      Add(rows,row);
    od;
  od; od;
  nul:=NullspaceMat(TransposedMat(rows));
  r:=LogInt(Size(Intersection(L,Centre(P))),p);
  return Length(nul)-(ell-r);
end;;

A4Bound1:=function(P,p,aAut)
  local a,cls,c,M,N,L,h,r,m,K,res,lhs,rhs;
  a:=A4Rank(P,p,infinity);
  r:=LogInt(Size(Omega(Centre(P),p,1)),p);
  if a=r then return []; fi;
  cls:=Filtered(ConjugacyClassesSubgroups(P),c->IsElementaryAbelian(Representative(c)) and Size(Representative(c))=p^a);
  res:=[];
  for c in cls do
    M:=Representative(c);
    N:=NormalClosure(P,M);
    if N<>M then
      L:=Omega(Centre(N),p,1);
      if not IsSubgroup(M,L) then Print("ODD L not in M ",IdGroup(P),"\n"); fi;
      h:=A4H1(P,N,L,p);
      K:=ClosureGroup(ClosureGroup(CommutatorSubgroup(P,N),Agemo(N,p)),L);
      m:=LogInt(Index(N,K),p);
      rhs:=h-r+m*Maximum(0,r-h);
      lhs:=aAut-a;
      Add(res,[h,r,m,lhs,rhs]);
      if m<1 or lhs<rhs then Print("BOUND1 FAIL ",IdGroup(P)," ",[h,r,m,lhs,rhs],"\n"); fi;
    fi;
  od;
  return res;
end;;

A4Run1:=function(n,p)
  local i,P,X,aAut,res,tot,tight;
  tot:=0; tight:=0;
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    if not IsAbelian(P) then
      X:=A4SylAut(P,p);
      aAut:=A4Rank(X[2],p,infinity);
      res:=A4Bound1(P,p,aAut);
      tot:=tot+Length(res);
      tight:=tight+Number(res,x->x[4]=x[5]);
      if ForAny(res,x->x[5]>0) then Print("POSRHS ",[n,i]," ",res,"\n"); fi;
    fi;
  od;
  Print("BOUND1 DONE ",[n,p]," nonnormal-max tests=",tot," tight=",tight,"\n");
end;;
