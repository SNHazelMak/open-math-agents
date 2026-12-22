# Pull back an order-eight group along P/N (or P/M in the cyclic test),
# identifying the central kernel with a specified central involution of D.
TwistWith9:=function(p,Q,w,cyclic,u)
  local P,M,N,D,B,i,j,s,r,L,R,f,ims,h,img,one,q,H;
  P:=p[1]; M:=p[2]; N:=p[3]; D:=p[4];
  if u=fail or not u in D or not u in Centre(P) or Order(u)<>2 or not w in Centre(Q) or Order(w)<>2 then Error("twist"); fi;
  H:=Subgroup(Q,[w]); q:=NaturalHomomorphismByNormalSubgroup(Q,H);
  if cyclic then
    s:=NaturalHomomorphismByNormalSubgroup(P,M);
  else
    s:=NaturalHomomorphismByNormalSubgroup(P,N);
  fi;
  r:=IsomorphismGroups(Image(s),Image(q));
  if r=fail then Error("incompatible quotient"); fi;
  B:=DirectProduct(P,Q); i:=Embedding(B,1); j:=Embedding(B,2);
  h:=g->Image(i,g)*Image(j,PreImagesRepresentative(q,Image(r,Image(s,g))));
  one:=Image(j,w);
  L:=Subgroup(B,Concatenation(List(MinimalGeneratingSet(P),h),[one]));
  R:=Subgroup(L,[Image(i,u)*one]);
  f:=NaturalHomomorphismByNormalSubgroup(L,R);
  img:=X->Subgroup(Image(f),Concatenation([Image(f,one)],List(MinimalGeneratingSet(X),g->Image(f,h(g)))));
  ims:=[Image(f),img(M),img(N),img(D)];
  if List(ims,Size)<>List(p,Size) or Intersection(ims[2],ims[3])<>ims[4] or
    not IsNormal(ims[1],ims[2]) or not IsNormal(ims[1],ims[3]) then Error("not a marking"); fi;
  return ims;
end;;
Twist9:=function(p,Q,w,cyclic)
  return TwistWith9(p,Q,w,cyclic,First(AsList(Intersection(p[4],Centre(p[1]))),g->Order(g)=2));
end;;
QTwist9:=function(p)
  local Q;
  Q:=QuaternionGroup(IsPcGroup,8);
  return Twist9(p,Q,First(AsList(Q),g->Order(g)=2),false);
end;;
