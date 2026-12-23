Read("../screenlib.g");;
ScreenSelfTest();
SizeScreen([180,100]);;

# Construct R, psi and J directly in Aut(P); no need to compute Aut(T).
# The central lift of Q' moves in the twist example.
LnpEdge:=function(p,k,twist)
  local Q,xy,N,z,t,ng,i,j,acts,a,b,P,iso,S,U,A,B,h,R,psi,
        L,g,x,n,v,w,C,f,J,F,rank,fg,gen,tab,X,q,c,D;
  Q:=SmallGroup(p^3,k);
  xy:=MinimalGeneratingSet(Q); z:=Comm(xy[1],xy[2]);
  if twist then
    N:=DirectProduct(Q,CyclicGroup(p));
    ng:=List(xy,x->Image(Embedding(N,1),x));
    t:=Image(Embedding(N,2),GeneratorsOfGroup(Source(Embedding(N,2)))[1]);
    Add(ng,t);
    acts:=List([1,2],i->GroupHomomorphismByImages(N,N,ng,
             List([1..3],j->ng[j]*t^([ [0,1,0],[-1,0,0] ][i][j]))));
  else
    N:=CyclicGroup(p^2); ng:=MinimalGeneratingSet(N);
    acts:=[GroupHomomorphismByImages(N,N,ng,[ng[1]^(1+p)]),IdentityMapping(N)];
  fi;
  a:=GroupHomomorphismByImages(Q,Group(acts),xy,acts);
  if a=fail or not IsSubgroup(Kernel(a),Centre(Q)) then Error("action"); fi;
  P:=SemidirectProduct(Q,a,N); iso:=IsomorphismPcGroup(P);
  S:=Embedding(P,1)*iso; U:=Image(Embedding(P,2)*iso); P:=Image(iso);
  if not IsSubgroup(Centre(P),Centre(U)) and twist then Error("input centre"); fi;
  A:=AutomorphismGroup(P); B:=Stabilizer(A,U,function(V,f) return Image(f,V); end);
  h:=NaturalHomomorphismByNormalSubgroup(P,U);
  R:=Kernel(ActionHomomorphism(B,AsList(Image(h)),
    function(x,f) return Image(h,Image(f,PreImagesRepresentative(h,x))); end));
  J:=Subgroup(R,List(GeneratorsOfGroup(U),x->ConjugatorAutomorphism(P,x)));
  fg:=GeneratorsOfGroup(U); X:=List(xy,x->Image(S,x));
  psi:=List(X,q->GroupHomomorphismByImages(P,P,Concatenation(fg,X),
           Concatenation(fg,List(X,x->x^q))));
  L:=ClosureGroup(R,psi);
  F:=Centralizer(R,Subgroup(L,psi));
  if not IsSubgroup(F,J) or not IsNormal(R,J) then Error("J"); fi;
  if not IsSubgroup(F,Centre(R)) then Error("output centre"); fi;
  D:=NaturalHomomorphismByNormalSubgroup(R,J);
  if twist and not IsSubgroup(Image(D,F),Centralizer(Image(D),Image(D,F))) then
    Error("fixed-centralizer implication");
  fi;
  C:=NaturalHomomorphismByNormalSubgroup(U,Centre(U));
  tab:=[];
  for g in AsList(R) do
    if (g in F)<>(Image(g,Image(S,z))=Image(S,z)) then Error("active criterion"); fi;
    if g in F then continue; fi;
    rank:=Length(Set(AsList(U),n->Image(C,Image(g,n)*n^-1)));
    if twist and rank<>Index(J,Centralizer(J,g)) then Error("rank identity"); fi;
    Add(tab,rank);
  od;
  Print("edge ",[p,k,twist,Size(P),Size(R),Size(J),Size(F),Collected(tab)],"\n");
end;;
Print("[p, base id, central twist, P, R, J, F, active ranks with multiplicity]\n");
for LnpId in [3,4] do
  LnpEdge(2,LnpId,false);
  LnpEdge(2,LnpId,true);
  LnpEdge(3,LnpId,false);
od;
Print("Lnp2 CHECK6 PASS\n");
QUIT_GAP(0);
