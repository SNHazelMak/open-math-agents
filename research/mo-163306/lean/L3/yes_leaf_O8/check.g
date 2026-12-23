# Run from this directory in GAP after setting O8file.
SizeScreen([4000,24]);;
Read(O8file);;
Read("../../../evolve/evaluate.g");;
O8diag:=function()
 local P,g,t,a,b,D,M,N,G,U,V,j,r,inv,diff,i,images;
 P:=Candidate(); g:=AsList(Pcgs(P));
 Assert(0,ForAll(Cartesian(g,g,g),v->(v[1]*v[2])*v[3]=v[1]*(v[2]*v[3])));
 if O8file="cand_3.g" then
  a:=[1,2,4,5,6,7,8,10,11,12,13]; b:=[3,4,6,5,9,8,7,11,10,12,13];
  M:=Subgroup(P,g{a}); N:=Subgroup(P,g{b}); D:=Intersection(M,N);
  r:=GroupHomomorphismByImages(M,N,g{a},g{b});
  Assert(0,r<>fail and IsBijective(r));
  G:=List([g[1],g[2],g[1]*g[2]],v->ClosureGroup(N,v));
 else
  t:=g[1]; a:=g[2]; b:=g[3];
  D:=Subgroup(P,Filtered(g{[4..Length(g)]},k->k<>t^2));
  M:=ClosureGroup(D,[a*t^2,b]); N:=ClosureGroup(D,t);
  G:=List([a,b,a*b],v->ClosureGroup(N,v));
  images:=ShallowCopy(g);
  for j in [2,Length(g)-8,Length(g)-1] do
   images[j]:=g[j+1]; images[j+1]:=g[j]*g[j+1];
  od;
  if Length(g)=14 then images[7]:=images[7]*g[14];fi;
  r:=GroupHomomorphismByImages(P,P,g,images);
  Assert(0,r<>fail and IsBijective(r) and Order(r)=3
    and Image(r,G[1])=G[2] and Image(r,G[2])=G[3]);
 fi;
 Assert(0,Size(D)*16=Size(P) and IsNormal(P,M) and IsNormal(P,N)
        and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2]);
 Print("P=",Size(P)," ab=",AbelianInvariants(P)," Z(P,D,M,N,G)=",List(Concatenation([P,D,M,N],G),Y->AbelianInvariants(Centre(Y))),"\n");
 Print("D generators=",MinimalGeneratingSet(D)," S=",MinimalGeneratingSet(Centre(D))," fixed indices=",List(G,Y->Index(Centre(D),Intersection(Centre(D),Centralizer(P,Intersection(M,Y))))),"\n");
 Print("F,H,J=", List([DerivedSubgroup(N),DerivedSubgroup(M),Intersection(DerivedSubgroup(M),DerivedSubgroup(N))],Size),
       " exterior moves=",List(G,Y->not IsSubset(DerivedSubgroup(N),CommutatorSubgroup(Y,N))),"\n");
 inv:=List(Concatenation([M,N],G),EvInv);
 for i in [1..5] do
  r:=inv[i]; Print(["M","N","G1","G2","G3"][i]," ab=",r[2]," lcs=",r[4]," phi=",r[9]," Ω=",r[11]," invol+1=",Sum(Filtered(r[14],k->k[1][1]<=2),k->k[1][2]*k[2]),"\n");
 od;
 for r in [[1,2],[3,4],[3,5],[4,5]] do
  U:=inv[r[1]]; V:=inv[r[2]]; diff:=Filtered([1..14],i->U[i]<>V[i]);
  Print("differ ",r," ",diff,"\n");
 od;
end;;
O8diag();;
QUIT;
