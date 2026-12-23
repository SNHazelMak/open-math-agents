# Start in this directory after reading evaluate.g and one cand_k.g.
O1Check := function(P)
  local a,C,D,M,N,G,J,R,U,W,S,sections,cd,stats,hm,hn,vals,diffs,mn,gg,score,actions,
    q,qs,f,subs,ok,deficit,basis,fixed,x,rows;
  a := Pcgs(P);
  Assert(0,ForAll(Cartesian(a,a,a),t->(t[1]*t[2])*t[3]=t[1]*(t[2]*t[3])));
  C := Subgroup(P,a{[O1Start..Length(a)]});
  D := ClosureGroup(C,Subgroup(P,a{Concatenation([2,3],[7..O1Start-1])}));
  M := ClosureGroup(D,Subgroup(P,a{[4,5]}));
  N := ClosureGroup(D,a[1]);
  G := List([a[4],a[5],a[4]*a[5]],x->ClosureGroup(N,x));
  Assert(0,IsElementaryAbelian(C) and IsNormal(P,C) and IsNormal(P,M) and IsNormal(P,N)
    and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2] and Intersection(M,N)=D
    and Size(ClosureGroup(M,N))=Size(P));
  sections := Concatenation([P,D,M,N],G);
  f := NaturalHomomorphismByNormalSubgroup(P,C);
  q := Image(f);
  basis := Pcgs(C);
  Assert(0,ForAll(Elements(q),g->IsOne(g) or
    ForAny(basis,c->not IsOne(Comm(c,PreImagesRepresentative(f,g))))));
  rows := lifts->List(basis,c->Concatenation(List(lifts,x->ExponentsOfPcElement(basis,Comm(c,x)))))*Z(2);
  fixed := function(X)
    local lifts,ker;
    lifts := List(GeneratorsOfGroup(Image(f,X)),g->PreImagesRepresentative(f,g));
    if IsEmpty(lifts) then return C; fi;
    ker := NullspaceMat(rows(lifts));
    return Subgroup(P,List(ker,v->PcElementByExponents(basis,List(v,IntFFE))));
  end;
  for x in sections do
    if not HasCentre(x) then SetCentre(x,fixed(x)); fi;
  od;
  Print("P D M N G1 G2 G3 (order, rank, class, derived, ab): ",
    List(sections,X->[Size(X),RankPGroup(X),NilpotencyClassOfGroup(X),Size(DerivedSubgroup(X)),AbelianInvariants(X)]),"\n");
  R := Omega(Centre(P),2,1); U := Omega(Centre(M),2,1);
  W := Omega(Centre(N),2,1); S := Omega(Centre(D),2,1);
  Print("R,U,W,S=",List([R,U,W,S],Size)," UW=S ",ClosureGroup(U,W)=S,
    " r,d,s=", [LogInt(Index(W,R),2),List(G,X->LogInt(Index(W,Centralizer(W,X)),2)),LogInt(Index(S,U),2)],"\n");
  J := Intersection(DerivedSubgroup(M),DerivedSubgroup(N));
  actions := List([DerivedSubgroup(N),FrattiniSubgroup(N)],F->List(G,X->
    Index(ClosureGroup(F,CommutatorSubgroup(D,X)),F)));
  Print("J=",Size(J)," C_P(N)=Z(N) ",Centralizer(P,N)=Centre(N)," actions D mod N',Phi(N) ",actions,
    " Phi index ",Index(FrattiniSubgroup(P),FrattiniSubgroup(N)),"\n");
  # For each projection J in P/C, use its full preimage and C-fixed subgroup.
  # If every deficit is >=0, their weight bounds all commuting pairs;
  # the join of zero-deficit preimages is the greatest CD member.
  deficit := function(j)
    local lifts;
    if Size(j)=1 then return 1; fi;
    lifts := List(GeneratorsOfGroup(j),x->PreImagesRepresentative(f,x));
    return 2^RankMat(rows(lifts))/Size(j);
  end;
  subs := AllSubgroups(q);
  qs := List(subs,deficit);
  Assert(0,Minimum(qs)=1);
  cd := function(X)
    local h,k,i;
    h:=C;
    for i in [1..Length(qs)] do
      if qs[i]=1 and IsSubset(Image(f,X),subs[i]) then h:=ClosureGroup(h,PreImage(f,subs[i])); fi;
    od;
    k:=fixed(h);
    Assert(0,Size(h)*Size(k)=Size(C)^2);
    return [h,k];
  end;
  stats := List(sections,cd);
  hm := stats[3][1]; hn := stats[4][1];
  Print("CD [H,K] ",List(stats,s->List(s,Size))," H_M.N=P ",ClosureGroup(hm,N)=P,
    " |H_N D/D| ",Index(hn,Intersection(hn,D))," b=1 ",ForAll(stats{[5..7]},x->x=stats[4]),
    " Phi(H) in R ",List([hm,hn],h->IsSubset(R,FrattiniSubgroup(h))),"\n");
  vals := List(Concatenation([M,N],G),EvInv);
  diffs := Filtered([1..14],i->vals[1][i]<>vals[2][i]);
  mn := EvMatch(vals[1],vals[2]);
  gg := Sum(Combinations([3..5],2),ij->EvMatch(vals[ij[1]],vals[ij[2]]))/3;
  score := 10+45*(mn+gg);
  if score=100 then
    ok:= EvIso(M,N) and EvIso(G[1],G[2]) and EvIso(G[1],G[3]);
    if not ok then score:=99; fi;
  fi;
  Print("MN differences ",diffs," values (except classes) ",
    List(Filtered(diffs,i->i<>14),i->[vals[1][i],vals[2][i]]),
    " G differences ",Filtered([1..14],i->Length(Set(vals{[3..5]},v->v[i]))>1),
    " mn=",mn," gg=",gg," marked score=",Float(score),"\n");
end;
O1Check(Candidate());
