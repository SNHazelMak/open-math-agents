# H11 test: replace the Klein group V4<A4 by Q8<SL(2,3) acting through SL(2,3)->A4.
# variant "id": identify Z(Q8) with k in D (|P| unchanged); variant "ext": keep Z(Q8) as a new central C2 (|P| doubled).
BuildQ8:=function(n,id,data,kidx,variant)
  local D,g,A,e,u,a,b,t,d,o,Z,SLp,cen,qh,A4,iso,bS,tS,V,hV,H,zH,bH,tH,cH,h,S,s,y,z,p,q,rel,rels,sub,isoP,f,P,M,N,base,k,emb1,emb2;
  D:=SmallGroup(n,id); g:=MinimalGeneratingSet(D);
  A:=AutomorphismGroup(D); e:=AsList(D);
  u:=l->GroupHomomorphismByImages(D,D,g,e{l});
  a:=u(data[1]); b:=u(data[2]); t:=u(data[3]); d:=e[data[4]];
  o:=Order(d); Z:=CyclicGroup(IsPermGroup,4*o);
  SLp:=Image(IsomorphismPermGroup(SL(2,3)));
  cen:=Centre(SLp); qh:=NaturalHomomorphismByNormalSubgroup(SLp,cen);
  A4:=AlternatingGroup(4); iso:=IsomorphismGroups(Image(qh),A4);
  bS:=First(AsList(SLp),x->Image(iso,Image(qh,x))=(1,2)(3,4));
  tS:=First(AsList(SLp),x->Order(x)=3 and Image(iso,Image(qh,x))=(1,2,3));
  hV:=GroupHomomorphismByImages(A4,A,[(1,2)(3,4),(1,2,3)],[b,t]);
  if hV=fail then Error("A4 hom"); fi;
  H:=DirectProduct(Z,SLp); emb1:=Embedding(H,1); emb2:=Embedding(H,2);
  zH:=Image(emb1,MinimalGeneratingSet(Z)[1]); bH:=Image(emb2,bS); tH:=Image(emb2,tS);
  cH:=Image(emb2,First(AsList(cen),x->Order(x)=2));
  h:=GroupHomomorphismByImages(H,A,[zH,bH,tH],[a,b,t]);
  if h=fail then Error("H hom"); fi;
  S:=SemidirectProduct(H,h,D); s:=Embedding(S,1); y:=Embedding(S,2);
  z:=Image(s,zH); p:=Image(s,bH); q:=Image(s,bH^tH);
  rels:=[z^4*Image(y,d)^-1];
  sub:=ClosureGroup(Image(y),[z,p,q]);
  if variant="id" then
    k:=Image(y,e[kidx]);
    Add(rels,Image(s,cH)*k^-1);
    if not ForAll(rels,r->r in Centre(sub)) then return fail; fi;
  fi;
  isoP:=IsomorphismPcGroup(sub);
  f:=CompositionMapping(NaturalHomomorphismByNormalSubgroup(Image(isoP),NormalClosure(Image(isoP),Subgroup(Image(isoP),List(rels,r->Image(isoP,r))))),isoP);
  P:=Image(f); base:=Image(f,Image(y)); N:=ClosureGroup(base,Image(f,z));
  M:=ClosureGroup(base,[Image(f,p*z^2),Image(f,q)]);
  if variant="ext" then N:=ClosureGroup(N,Image(f,Image(s,cH))); base:=ClosureGroup(base,Image(f,Image(s,cH))); fi;
  if not (IsNormal(P,M) and IsNormal(P,N) and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2]) then return ["badmarking",Size(P)]; fi;
  return [P,M,N,Intersection(M,N),Size(Intersection(M,N))=Size(base)];
end;;
# candidate k's: involutions of Z(D) fixed by a,b,t
KList:=function(n,id,data)
  local D,g,A,e,u,a,b,t;
  D:=SmallGroup(n,id); g:=MinimalGeneratingSet(D); e:=AsList(D);
  u:=l->GroupHomomorphismByImages(D,D,g,e{l});
  a:=u(data[1]); b:=u(data[2]); t:=u(data[3]);
  return Filtered([1..n],i->Order(e[i])=2 and e[i] in Centre(D) and ForAll([a,b,t],x->Image(x,e[i])=e[i]));
end;;

