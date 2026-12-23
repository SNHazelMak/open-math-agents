# Marked evaluator above the full evaluator's order/rank cap. Run in this
# directory with O8file set. Use one representative per elementary-centre
# coset for class statistics; weight by the centre and divide by class size.
SizeScreen([4000,24]);;
Read(O8file);;
Read("../../../evolve/evaluate.g");;
O8inv:=function(Y)
 local Z,D,Q,t,gs,x,h,profile,order,sz,rows,phi,z,invol;
 Z:=Centre(Y); D:=DerivedSubgroup(Y); phi:=FrattiniSubgroup(Y);
 Assert(0,IsElementaryAbelian(Z));
 z:=Size(Z); Q:=NaturalHomomorphismByNormalSubgroup(Y,Z);
 gs:=MinimalGeneratingSet(Y); profile:=[]; invol:=Z;
 for t in Elements(Image(Q)) do
  x:=PreImagesRepresentative(Q,t);
  order:=Order(x);
  if order=1 then continue; fi;
  if order=2 and not x in invol then invol:=ClosureGroup(invol,x); fi;
  # On the derived elementary subgroup, only h can move. Its conjugation
  # differs by lambda, so computing the short commutator orbit is cheap.
  h:=List(gs,g->Comm(x,g));
  if ForAll(h,z0->z0 in Z) then sz:=Size(Subgroup(D,h));
  else sz:=Length(Orbit(Y,x,gs,gs,OnPoints)); fi;
  Add(profile,[order,sz]);
 od;
 rows:=Concatenation([[[1,1],1],[[2,1],z-1]],List(Collected(profile),r->[r[1],r[2]*z/r[1][2]]));
 Sort(rows); Assert(0,ForAll(rows,r->IsInt(r[2])) and Sum(rows,r->r[1][2]*r[2])=Size(Y));
 return [Size(Y),AbelianInvariants(Y),AbelianInvariants(Z),List(LowerCentralSeries(Y),Size),
   List(DerivedSeries(Y),Size),Maximum(List(rows,r->r[1][1])),RankPGroup(Y),AbelianInvariants(D),
   AbelianInvariants(phi),List(UpperCentralSeries(Y),Size),Size(invol),Size(phi),
   AbelianInvariants(Centralizer(Y,D)),rows];
end;;
O8large:=function()
 local P,g,D,M,N,G,inv,i,r,mn,gg,score,sections;
 P:=Candidate(); g:=AsList(Pcgs(P));
 Assert(0,ForAll(Cartesian(g,g,g),v->(v[1]*v[2])*v[3]=v[1]*(v[2]*v[3])));
 D:=Subgroup(P,g{Difference([4..Length(g)],[15])});
 M:=ClosureGroup(D,[g[2],g[3]]); N:=ClosureGroup(D,g[1]);
 G:=List([g[2],g[3],g[2]*g[3]],v->ClosureGroup(N,v));
 Assert(0,IsNormal(P,M) and IsNormal(P,N) and Intersection(M,N)=D and Size(P)=16*Size(D)
   and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2]);
 sections:=Concatenation([M,N],G);
 Print("P ",Size(P)," Z(P,D,M,N,Gs) ",List(Concatenation([P,D],sections),Y->Size(Centre(Y))),
   " ab ",List(sections,AbelianInvariants)," lower ",List(sections,Y->List(LowerCentralSeries(Y),Size)),"\n");
 Print("Derived intersection ",Size(Intersection(DerivedSubgroup(M),DerivedSubgroup(N))),
   " actions ",List(G,Y->not IsSubset(DerivedSubgroup(N),CommutatorSubgroup(D,Y))),"\n");
 inv:=List(sections,O8inv);
 for r in [[1,2],[3,4],[3,5],[4,5]] do
  Print("differ ",r," ",Filtered([1..14],i->inv[r[1]][i]<>inv[r[2]][i]),"\n");
 od;
 mn:=EvMatch(inv[1],inv[2]);
 gg:=Sum([[3,4],[3,5],[4,5]],v->EvMatch(inv[v[1]],inv[v[2]]))/3;
 score:=10+45*(mn+gg);
 if score=100 and not (EvIso(M,N) and EvIso(G[1],G[2]) and EvIso(G[1],G[3])) then score:=99;fi;
 Print("Marked MN=",mn," G=",gg," score=",Float(score),"\n");
end;;
if O8file="cand_1.g" then
 Assert(0,O8inv(Candidate())=EvInv(Candidate()));
 Print("Full invariant comparison passed.\n");
else O8large();fi;
QUIT;
