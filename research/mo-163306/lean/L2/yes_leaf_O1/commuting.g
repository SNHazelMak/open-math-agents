# Marked check for the diagonal central product; CD and profile transfer in the log.
O1Commuting := function(P)
  local a,C,A,D,M,N,G,X,Y,Z,T,HM,HN,b,im,iso,rot,counts,sec,mn,i,images,base;
  a:=Pcgs(P);
  Assert(0,ForAll(Cartesian(a,a,a),t->(t[1]*t[2])*t[3]=t[1]*(t[2]*t[3])));
  X:=Subgroup(P,a{Concatenation([1..14],[19..22])});
  Y:=Subgroup(P,a{[15..18]});
  Z:=Intersection(X,Y);
  Assert(0,Size(X)=2^18 and Size(Y)=64 and Size(Z)=4 and Z=Centre(Y)
    and IsTrivial(CommutatorSubgroup(X,Y)));
  Assert(0,Maximum(List(AllSubgroups(Y),u->Size(u)*Size(Centralizer(Y,u))))=256);
  C:=Subgroup(P,a{Concatenation([7..14],[19..22])});
  A:=ClosureGroup(C,Y);
  D:=ClosureGroup(A,Subgroup(P,a{[2,3]}));
  M:=ClosureGroup(D,Subgroup(P,a{[4,5]}));
  N:=ClosureGroup(D,a[1]);
  G:=List([a[4],a[5],a[4]*a[5]],x->ClosureGroup(N,x));
  Assert(0,IsNormal(P,M) and IsNormal(P,N) and AbelianInvariants(P/M)=[4]
    and AbelianInvariants(P/N)=[2,2] and Intersection(M,N)=D and ClosureGroup(M,N)=P);
  HM:=ClosureGroup(A,Subgroup(P,a{[4,5]}));
  HN:=ClosureGroup(A,Subgroup(P,a{[2,6]}));
  T:=ClosureGroup(C,Subgroup(P,a{[15,16]}));
  b:=a{Concatenation([4,5],[7..22])};
  im:=Concatenation(a{[17,18,11,12,15,16,9,10,13,14,7,8,6,2,21,22]},
    [a[19]*a[21],a[20]*a[22]]);
  iso:=GroupHomomorphismByImages(HM,HN,b,im);
  Assert(0,iso<>fail and Image(iso)=HN and Image(iso,T)=T and Image(iso,C)<>C
    and IsTrivial(CommutatorSubgroup(C,Image(iso,C))));
  images:=ShallowCopy(a);
  for i in [4,7,11,13,15,19,21] do
    images[i]:=a[i+1]; images[i+1]:=a[i]*a[i+1];
  od;
  rot:=GroupHomomorphismByImages(P,P,a,images);
  Assert(0,rot<>fail and Image(rot)=P and List(G,g->Image(rot,g))=G{[2,3,1]});
  Print("P D M N G=",List(Concatenation([P,D,M,N],G),Size),
    " C A HM HN T=",List([C,A,HM,HN,T],Size)," commuting atom swap and G cycle verified\n");
  Print("quotient abelianizations by stable T: ",List([M,N],g->AbelianInvariants(g/T)),"\n");
  # A central product does not change the derived subgroup here. A square-one
  # lift in g can only arise from a coset of X with square in Z.
  counts:=function(g)
    local totals,x,y,u;
    totals:=0;
    for x in RightTransversal(g,A) do
      u:=Subgroup(P,List(Pcgs(C),c->Comm(c,x)));
      for y in RightTransversal(Y,Z) do
        if (x*y)^2 in u then totals:=totals+Index(C,u); fi;
      od;
    od;
    return totals;
  end;
  sec:=[M,N];
  Print("square-one counts ",List(sec,counts),"\n");
  Assert(0,counts(M)<>counts(N));
  base:=List(sec,g->Intersection(X,g));
  Assert(0,ForAll(base,g->IsSubset(DerivedSubgroup(g),Z)));
  mn:=EvMatch(EvInv(base[1]),EvInv(base[2]));
  Print("base MN=",mn," marked score via central product transfer=",Float(55+45*mn),"\n");
end;
O1Commuting(Candidate());
