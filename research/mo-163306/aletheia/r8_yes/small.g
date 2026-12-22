Read("shape.g");; Read("build.g");;
Check8:=function(D,a,b,t,d)
  local n,id,e,g,idx,dat,p,M,N,H,c,u,z,G,nd,md,pre,ab,sh,act,ops,one,
    F,tfix,im,ct,U,A,B,C,L,r,w,pred,aa;
  n:=Size(D); id:=IdGroup(D)[2]; e:=AsList(D); g:=MinimalGeneratingSet(D);
  idx:=x->Position(e,x);
  dat:=Concatenation(List([a,b,t],q->List(g,x->idx(Image(q,x)))),[idx(d)]);
  p:=BuildOn8(D,g,dat); M:=p[2]; N:=p[3]; H:=p[4];
  c:=b^t; u:=b*a^2;
  pre:=q->List(g,x->x^-1*Image(q,x));
  nd:=ClosureGroup(DerivedSubgroup(D),pre(a));
  md:=ClosureGroup(DerivedSubgroup(D),Concatenation(pre(u),pre(c)));
  ab:=function(K,X,z)
    local m,i,k,J;
    if IdGroup(K)<>IdGroup(DerivedSubgroup(X)) then Error("derived"); fi;
    for i in [1..7] do
      k:=2^i; J:=ClosureGroup(K,Concatenation(List(g,x->x^k),[d^Maximum(1,k/z)]));
      m:=Minimum(k,z)^(4/z)*n/Size(J);
      if m<>Product(AbelianInvariants(X),v->Minimum(v,k)) then Error("ab"); fi;
    od;
  end;
  ab(nd,N,4); ab(md,M,2);
  sh:=Shape8(D,a,b,t,d);
  act:=X->[Collected(List(Difference(AsList(X),AsList(H)),Order)),NilpotencyClassOfGroup(X),Size(Centre(X))];
  if sh<>[act(M),act(N)] then Print(sh," ",[act(M),act(N)],"\n"); Error("cosets, class or centre"); fi;
  ct:=q->Number(e,x->Image(q,x)*x*d=One(D));
  F:=FrattiniSubgroup(D);
  if ct(a^2)>0 then
    tfix:=Filtered(e,x->x^-1*Image(t,x) in F);
    if not ForAny(tfix,x->d^-1*Image(a^2,x)*x in F) then Error("fixed norm"); fi;
    if Length(tfix)<=4*Size(F) and not d in F then Error("fixed dimension"); fi;
  fi;
  if F=DerivedSubgroup(D) and d in F and Exponent(M/DerivedSubgroup(M))>2 then Error("elementary"); fi;
  if Size(ClosureGroup(nd,pre(b)))>Size(nd) and not IsSubset(H,Centre(M)) then Error("centre containment"); fi;
  if n<=8 or not IsAbelian(D) then
    A:=AutomorphismGroup(D); C:=Centralizer(A,a); L:=Centralizer(C,t);
    pred:=x->x^2=One(A) and x*x^t=x^(t^2);
    B:=Set(Filtered(AsList(C),pred));
    r:=Set(Filtered(List(RightTransversal(C,L),x->x^-1*x^t),pred));
    if r<>B then Error("transversal"); fi;
  fi;
  Print("CHECK ",16*n," ",id," ",Order(a)," ",Order(b)," ",Order(t)," ",Order(d),"\n");
end;;
Examples8:=function()
  local n,D,A,r,g,h,b,t,a,k,one,id,x;
  for n in [1,2,4,8,16,32] do
    D:=SmallGroup(n,1); one:=IdentityMapping(D);
    Check8(D,one,one,one,One(D));
    if n>1 then Check8(D,one,one,one,MinimalGeneratingSet(D)[1]); fi;
    if n>=8 then
      D:=SmallGroup(n,NrSmallGroups(n)); g:=MinimalGeneratingSet(D); one:=IdentityMapping(D);
      h:=ShallowCopy(g); h[2]:=g[3]; h[3]:=g[2]*g[3]; t:=GroupHomomorphismByImages(D,D,g,h);
      h:=ShallowCopy(g); h[1]:=g[1]*g[2]; b:=GroupHomomorphismByImages(D,D,g,h);
      Check8(D,one,b,t,One(D));
      if n>=16 then
        h:=ShallowCopy(g); h[1]:=g[1]*g[4]; a:=GroupHomomorphismByImages(D,D,g,h);
        Check8(D,a,b,t,g[4]);
      fi;
      D:=SmallGroup(n,IdGroup(DihedralGroup(n))[2]); one:=IdentityMapping(D);
      x:=First(AsList(D),w->Order(w)=n/2); a:=InnerAutomorphism(D,x);
      Check8(D,a,one,one,x^4);
    fi;
  od;
  Print("ALLDONE\n");
end;;
Examples8();
QUIT;
