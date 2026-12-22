BuildOn8:=function(D,g,data)
  local n,A,e,u,a,b,t,d,c,o,Z,V,H,zH,bH,tH,h,S,s,y,z,p,q,rel,sub,iso,f,P,M,N,base;
  n:=Size(D); A:=AutomorphismGroup(D); e:=AsList(D);
  u:=l->GroupHomomorphismByImages(D,D,g,e{l});
  a:=u(data[1]); b:=u(data[2]); t:=u(data[3]); d:=e[data[4]]; c:=b^t;
  if not (ForAll([a,b,t],x->x in A and Image(x,d)=d)
           and ForAll(g,x->Image(a^4,x)=x^d)) then Error("action data"); fi;
  o:=Order(d); Z:=CyclicGroup(IsPermGroup,4*o); V:=AlternatingGroup(4); H:=DirectProduct(Z,V);
  zH:=Image(Embedding(H,1),MinimalGeneratingSet(Z)[1]);
  bH:=Image(Embedding(H,2),(1,2)(3,4));
  tH:=Image(Embedding(H,2),(1,2,3));
  h:=GroupHomomorphismByImages(H,A,[zH,bH,tH],[a,b,t]);
  if h=fail then Error("not a homomorphism"); fi;
  S:=SemidirectProduct(H,h,D); s:=Embedding(S,1); y:=Embedding(S,2);
  z:=Image(s,zH); p:=Image(s,bH); q:=Image(s,bH^tH);
  if not ForAll(g,x->Image(y,x)^z=Image(y,Image(a,x))) then Error("wrong convention"); fi;
  rel:=z^4*Image(y,d)^-1; sub:=ClosureGroup(Image(y),[z,p,q]);
  if not rel in Centre(sub) or Order(rel)<>o then Error("central relation"); fi;
  iso:=IsomorphismPcGroup(sub);
  f:=CompositionMapping(NaturalHomomorphismByNormalSubgroup(Image(iso),Subgroup(Image(iso),[Image(iso,rel)])),iso);
  P:=Image(f); base:=Image(f,Image(y)); N:=ClosureGroup(base,Image(f,z));
  M:=ClosureGroup(base,[Image(f,p*z^2),Image(f,q)]);
  if Size(P)<>16*n or Intersection(M,N)<>base or not IsNormal(P,M) or not IsNormal(P,N)
    or AbelianInvariants(P/M)<>[4] or AbelianInvariants(P/N)<>[2,2] then Error("bad marking"); fi;
  return [P,M,N,base];
end;;
Build8:=function(n,id,data)
  local D;
  D:=SmallGroup(n,id);
  return BuildOn8(D,MinimalGeneratingSet(D),data);
end;;
