SizeScreen([4000,24]);;
Candidate:=fail;;
Read("evolve/evaluate.g");;
O7CD:=function(X,A)
 local b,onto,v,flat,wt,y,z,m,best;
 # A is abelian normal. Project commuting pairs to X/A, bounding
 # each kernel by the fixed subgroup of the opposite projection.
 b:=CommutatorSubgroup(A,X);
 onto:=NaturalHomomorphismByNormalSubgroup(X,A);
 v:=Image(onto);
 flat:=List(AllSubgroups(v),s->PreImage(onto,s));
 wt:=List(flat,g->Index(g,A)*Size(Centralizer(A,g)));
 best:=Size(X)*Size(Centre(X));
 m:=best;
 for y in [1..Length(flat)] do
  for z in [1..y] do
   if wt[y]*wt[z]>m and IsSubset(b,CommutatorSubgroup(flat[y],flat[z])) then
    m:=wt[y]*wt[z];
   fi;
  od;
 od;
 return [best,m];
end;;
O7ExactCD:=function(X)
 local z,pts,cs,c,t,lat,l,wt,m,small,large,mem,u;
 z:=Centre(X); pts:=AsList(RightTransversal(X,z));
 cs:=List(pts,x->List(pts,y->x*y=y*x));
 lat:=[List(pts,x->true)];
 for c in Set(cs) do
  lat:=Union(lat,Set(lat,l->IntersectionBlist(l,c)));
 od;
 # Common neighbours of l are precisely the centralizer of its preimage.
 wt:=List(lat,l->SizeBlist(l)*Number(cs,c->IsSubsetBlist(c,l)));
 m:=Maximum(wt); mem:=lat{Positions(wt,m)};
 small:=Minimum(List(mem,SizeBlist)); large:=Maximum(List(mem,SizeBlist));
 u:=First(mem,l->SizeBlist(l)=small);
 return [m*Size(z)^2,large*Size(z),small*Size(z),ClosureGroup(z,ListBlist(pts,u))];
end;;
O7Marks:=function(id)
 local P,tt,Ms,t,M,N,gg,W,U,S,R,b,d,good,matches,stat;
 Read(Concatenation("lean/L3/yes_leaf_O7/cand_",String(id),".g"));
 P:=Candidate();tt:=EvTriples(P);Ms:=EvKernelsToC4(P);
 b:=g->Omega(Centre(g),2,1);
 R:=b(P); matches:=[]; good:=0; stat:=[];
 for t in tt[2] do
  N:=t[1]; W:=b(N);
  if Size(W)<>2*Size(R) or not IsSubset(N,R) then continue; fi;
  gg:=tt[1]{t[2]};
  if ForAny(gg,g->b(g)<>R) then continue; fi;
  good:=good+1;
  for M in Ms do
   d:=Intersection(M,N);
   if Size(d)<>Size(P)/16 or not IsSubset(d,W) then continue;fi;
   U:=b(M); if Size(U)<>Size(W) or not IsSubset(d,U) then continue;fi;
   S:=b(d); if Size(S)<>2*Size(U) then continue;fi;
   Add(matches,[M,N]);
   Add(stat,[Size(DerivedSubgroup(M)),Size(DerivedSubgroup(N)),AbelianInvariants(M)=AbelianInvariants(N),List(gg,g->Size(DerivedSubgroup(g)))]);
  od;
 od;
 Print("id ",id," R ",Size(R)," W-lines ",good," O7 centre markings ",Length(matches)," stats ",Collected(stat),"\n");
end;;
O7Audit:=function(id)
 local P,a,M,N,D,phi,gps,gp,inv,gg,ii,rows,I,J,Ms,Ns;
 Read(Concatenation("lean/L3/yes_leaf_O7/cand_",String(id),".g"));
 P:=Candidate();a:=Pcgs(P);
 Ms:=Concatenation([1,2,4,5,6,7,8],[10..Length(a)]);
 Ns:=Concatenation([3,4,6,5,9,8,7,11,10],[12..Length(a)]);
 if id=7 then
  Ms:=Difference([1..Length(a)],[3,8]); Ns:=[3..Length(a)];
 fi;
 M:=Subgroup(P,a{Ms});N:=Subgroup(P,a{Ns});D:=Intersection(M,N);
 Assert(0,IsInternallyConsistent(a) and AbelianInvariants(P/M)=[4]
     and AbelianInvariants(P/N)=[2,2] and Size(P)=16*Size(D));
 if id in [6,8] then
  rows:=a{Ns}; rows[7]:=a[7]*a[11]; rows[9]:=a[10]*a[11];
  phi:=GroupHomomorphismByImages(M,N,a{Ms},rows);
 else
  phi:=GroupHomomorphismByImages(M,N,a{Ms},a{Ns});
 fi;
 gg:=List([a[1],a[2],a[1]*a[2]],v->ClosureGroup(N,v));
 Assert(0,ForAll(gg,g->Size(DerivedSubgroup(g))>Size(DerivedSubgroup(N))));
 Assert(0,IsSubset(Intersection(N,ClosureGroup(M,a[3]^2)),Reversed(UpperCentralSeries(P))[3]));
 gps:=Concatenation([P,D,M,N],gg);
 Print("ID ",id," kernel map ",phi<>fail and IsBijective(phi),"\n");
 for gp in gps do
  Print(Size(gp)," ",AbelianInvariants(gp)," Z=",GeneratorsOfGroup(Centre(gp))," der=",GeneratorsOfGroup(DerivedSubgroup(gp))," lcs=",List(LowerCentralSeries(gp),Size)," invol+1=",Number(AsList(gp),u->u^2=One(gp)),"\n");
 od;
 inv:=List(gps{[3..7]},EvInv);
 for ii in [[1,2],[3,4],[3,5],[4,5]] do
  I:=inv[ii[1]]; J:=inv[ii[2]];
  Print(ii," diff: ",Filtered([1..14],j->I[j]<>J[j]),"\n");
 od;
 if id in [3,4] then
  Print("CD full weight / upper bound ",List(gps{[3..7]},g->O7CD(g,Intersection(FrattiniSubgroup(P),g))),"\n");
  Print("line action images on N/Frattini: ",List(gg,g->Index(ClosureGroup(FrattiniSubgroup(N),CommutatorSubgroup(D,g)),FrattiniSubgroup(N))),"\n");
 fi;
end;;
