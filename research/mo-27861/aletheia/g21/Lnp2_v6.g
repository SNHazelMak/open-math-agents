Read("../screenlib.g");; Read("Lnp2_vlib.g");;
ScreenSelfTest();
SizeScreen([180,100]);;

# The four-copy example satisfies the fixed-centralizer condition; the
# one-copy example demonstrates why it cannot be dropped.
LnpControl:=function(good)
  local Q,xy,z,N,ng,zi,A,acts,x,y,i,j,aut,act,P,iso,U,S,emb,
        X,Y,F,c,nu,g,nn,images,a,b,base,img,h,w,rank,diagonal,extra;
  Q:=SmallGroup(8,3);
  xy:=First(Tuples(Filtered(AsList(Q),x->Order(x)=2),2),p->Size(Group(p))=8);
  z:=Comm(xy[1],xy[2]);
  if good then
    N:=DirectProduct(Q,Q,Q,Q);
    A:=[[0,1,0,1],[1,1,1,0],[0,1,0,1],[1,0,1,1]];
  else
    N:=DirectProduct(Q,CyclicGroup(2));
    A:=[[0],[1]];
  fi;
  ng:=List([1..Length(A[1])],i->List(xy,x->Image(Embedding(N,i),x)));
  zi:=List(ng,p->Comm(p[1],p[2]));
  extra:=[];
  if not good then
    Add(extra,Image(Embedding(N,2),GeneratorsOfGroup(Source(Embedding(N,2)))[1]));
    Add(zi,extra[1]);
  fi;
  nn:=Concatenation(Concatenation(ng),extra);
  acts:=[];
  for i in [1,2] do
    images:=ShallowCopy(nn);
    for j in [1..Length(ng)] do
      c:=Product([1..Length(A)],k->zi[k]^A[k][j]);
      images[2*j+1-i]:=images[2*j+1-i]*c;
    od;
    aut:=GroupHomomorphismByImages(N,N,nn,images);
    if aut=fail or not IsBijective(aut) then Error("action generator"); fi;
    Add(acts,aut);
  od;
  act:=GroupHomomorphismByImages(Q,Group(acts),xy,acts);
  if act=fail then Error("action"); fi;
  P:=SemidirectProduct(Q,act,N); iso:=IsomorphismPcGroup(P);
  S:=Embedding(P,1)*iso; emb:=Embedding(P,2)*iso; P:=Image(iso);
  U:=Image(emb); X:=List(xy,x->Image(S,x)); Y:=Image(S);
  F:=Centralizer(U,Y);
  if IsSubgroup(F,Centralizer(U,F))<>good then Error("fixed-centralizer test"); fi;
  if not IsSubgroup(Centre(P),Centre(U)) then Error("centre"); fi;
  diagonal:=List([1,2],k->Product(ng,p->Image(emb,p[k])));
  base:=Concatenation(X,List(nn,x->Image(emb,x)));
  if good then
    images:=Concatenation(ng{[2,3,4,1]});
  else
    images:=[nn[1],nn[2],nn[3]*zi[1]];
  fi;
  img:=Concatenation(List([1,2],k->X[k]*diagonal[k]),List(images,x->Image(emb,x)));
  g:=GroupHomomorphismByImages(P,P,base,img);
  if g=fail or not IsBijective(g) then Error("candidate map"); fi;
  if not ForAll(base,v->Image(g,v)*v^-1 in U) then Error("not over Q"); fi;
  if Image(g,Image(S,z))=Image(S,z) then Error("derived lift fixed"); fi;
  if ForAll(diagonal,v->v in F) then Error("no active displacement"); fi;
  h:=NaturalHomomorphismByNormalSubgroup(U,Centre(U));
  rank:=Length(Set(AsList(U),v->Image(h,Image(g,v)*v^-1)));
  if (rank>1)<>good then Error("rank test"); fi;
  VExtra(P,U,Image(S),F,g,good);
  Print("[hypothesis, order P, order N, size fixed subgroup, automorphism order, moved derived lift, r(g), r_J(g), lower rank for J=1] ",
        [good,Size(P),Size(U),Size(F),Order(g),true,rank,1,1],"\n");
end;;
VExtra := function(P,U,K,F,g,good)
  local js,cands,els,n,st,inn,k;
  if not good then return; fi;
  cands:=Filtered(NormalSubgroups(U),J->IsSubgroup(F,J));
  js:=[Filtered(cands,J->VCond1(U,F,J)),Filtered(cands,J->not VCond1(U,F,J))];
  Print("normal J<=F: ",Length(cands)," satisfying (1): ",List(js[1],Size),"\n");
  els:=[g,g^2,g^3,g^-1];
  for k in [1..40] do
    n:=Random(U);
    inn:=ConjugatorAutomorphism(P,n);
    Add(els,Random(els)*inn);
  od;
  st:=VLocal(P,U,K,js[1],js[2],els);
  Print("VLocal on check3 orbit elements ",st,"\n");
end;
LnpControl(true);
LnpControl(false);
Print("Lnp2 VER1 CHECK3-EXT PASS\n");
QUIT_GAP(0);
