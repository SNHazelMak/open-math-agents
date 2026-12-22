# Positive controls: split C2^2 module, rank-two centre, and a genuine
# nontrivial action on its involutions. Not asserted to occur on a tower.
SizeScreen([200,40]);;
T1Control := function(q)
  local K,a,y,z,m,u,alpha,H,iso,G,X,x,M,B,U,W,I,aut,inn,sa,sb,sc,rr,hom;
  K:=AbelianGroup(IsPermGroup,[q,q,2,2]);
  a:=GeneratorsOfGroup(K); y:=a[1]; z:=a[2]; m:=a[3]; u:=a[4];
  alpha:=GroupHomomorphismByImages(K,K,a,[y*z,z,m*u,u]);
  H:=Group(alpha); G:=SemidirectProduct(H,K);
  iso:=IsomorphismPcGroup(G); X:=Image(iso);
  x:=Image(iso,Image(Embedding(G,1),alpha));
  a:=List(a,b->Image(iso,Image(Embedding(G,2),b)));
  y:=a[1]; z:=a[2]; m:=a[3]; u:=a[4];
  B:=Group(x,y,z); M:=Group(m,u); W:=Centre(B); U:=Intersection(Centre(X),M);
  if Size(X)<>4*q^3 or Size(B)<>q^3 or Size(Intersection(M,B))<>1 or
     W<>Group(z) or U<>Group(u) or Centre(X)<>Group(u,z) then Error("split model"); fi;
  a:=[x,y,z,m,u];
  sa:=GroupHomomorphismByImages(X,X,a,[x,y,z,m*z^(q/2),u]);
  sb:=GroupHomomorphismByImages(X,X,a,[x,y,z,m*u,u]);
  sc:=GroupHomomorphismByImages(X,X,a,[x,y,z,m*y^(q/2),u*z^(q/2)]);
  if not ForAll([sa,sb,sc],IsBijective) then Error("bad shears"); fi;
  aut:=AutomorphismGroup(X); inn:=InnerAutomorphismsAutomorphismGroup(aut);
  rr:=ClosureGroup(inn,sa);
  if Size(rr)<>2*Size(inn) then Error("off diagonal"); fi;
  rr:=ClosureGroup(rr,sb);
  if Size(rr)<>4*Size(inn) then Error("module automorphism"); fi;
  rr:=ClosureGroup(rr,sc);
  if Size(rr)<8*Size(inn) then Error("extra action"); fi;
  hom:=Product(AbelianInvariants(X),i->Product([2,q],j->Minimum(i,j)));
  I:=X/Centre(X);
  if Size(aut)<2*hom*Index(I,Centre(I)) then Error("extra index"); fi;
  Print("q=",q," |X|=",Size(X)," |Aut X|=",Size(aut)," |Out X|=",Size(aut)/Size(inn),
        " explicit outer subgroup order=",Size(rr)/Size(inn),"\n");
end;;
for q in [4,8,16] do T1Control(q); od;
Print("T1 CHECK3 PASS\n");
QUIT;
