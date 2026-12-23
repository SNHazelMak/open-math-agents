# Run from research\mo-163306.  Measure the intended marking, not just the evaluator's best one.
SizeScreen([4000,24]);;
Candidate:=fail;;
Read("evolve/evaluate.g");;

# If |Y/C| <= [C:C_C(Y)] for every C <= Y <= X, then m(X)=|C|^2:
# apply this inequality to both projections AC, BC of a commuting pair A, B,
# using A meet C <= C_C(BC) and B meet C <= C_C(AC).
O9CD := function(X,C)
  local p, Y, F, H;
  p := NaturalHomomorphismByNormalSubgroup(X,C);
  H := C;
  for Y in List(AllSubgroups(Image(p)), a -> PreImage(p,a)) do
    F := Centralizer(C,Y);
    Assert(0, Size(Y)*Size(F) <= Size(C)^2);
    if Size(Y)*Size(F) = Size(C)^2 then H := ClosureGroup(H,Y); fi;
  od;
  F := Centralizer(X,H);
  Assert(0, Size(H)*Size(F) = Size(C)^2);
  return [H,F];
end;;

O9Check := function(mark)
  local P,M,N,D,C,G,groups,cd,B,S,U,W,R,f,m,iv,diff,h,k,even;
  P:=mark[1]; M:=mark[2]; N:=mark[3]; D:=Intersection(M,N);
  C:=Subgroup(P,Pcgs(P){[6..Length(Pcgs(P))]});
  Assert(0,IsElementaryAbelian(C) and IsNormal(P,C));
  Assert(0,IsNormal(P,M) and IsNormal(P,N) and ClosureGroup(M,N)=P);
  Assert(0,AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2]);
  G:=List([Pcgs(P)[3],Pcgs(P)[4],Pcgs(P)[3]*Pcgs(P)[4]], a->ClosureGroup(N,a));
  groups:=Concatenation([D,M,N],G);
  B:=X->Omega(Centre(X),2,1);
  S:=B(D); U:=B(M); W:=B(N); R:=B(P);
  f:=DerivedSubgroup(N);
  Print("|P|, rank, centralizer ok, faithful: ",[Size(P),RankPGroup(P),Centralizer(P,N)=Centre(N),ForAll(G,X->not IsSubset(f,CommutatorSubgroup(N,X)))],"\n");
  Print("D M N G1 G2 G3 [derived, class, B]: ",List(groups,X->[Size(DerivedSubgroup(X)),NilpotencyClassOfGroup(X),Size(B(X))]),"\n");
  Print("M N [abelianization, exponent, lower central orders]: ",List([M,N],X->[AbelianInvariants(X),Exponent(X),List(LowerCentralSeries(X),Size)]),"\n");
  Print("|R|, U,W <= D, r,d_i,s: ",[Size(R),IsSubset(D,U),IsSubset(D,W),LogInt(Index(W,R),2),List(G,X->LogInt(Index(W,Centralizer(W,X)),2)),LogInt(Index(S,U),2)],"\n");
  iv:=List(groups,EvInv);
  diff:={i,j}->Filtered([1..14],k->iv[i][k]<>iv[j][k]);
  Print("EvInv unequal fields M/N; G12, G13, G23: ",[diff(2,3),diff(4,5),diff(4,6),diff(5,6)],"\n");
  m:=EvMatch(iv[2],iv[3]);
  Print("marked raw score: ",Float(10+45*m+15*(EvMatch(iv[4],iv[5])+EvMatch(iv[4],iv[6])+EvMatch(iv[5],iv[6]))),"\n");
  cd:=List(groups,X->O9CD(X,C)); h:=List(cd,c->c[1]); k:=List(cd,c->c[2]);
  Print("[H: C], [C: K] for D,M,N,G1,G2,G3: ",List(cd,c->[Index(c[1],C),Index(C,c[2])]),"\n");
  Print("q, imageN, b_i, #distinct K_G: ",[Index(h[2],h[1]),Index(ClosureGroup(h[3],D),D),List([4..6],i->Index(h[i],h[3])),Length(Set(k{[4..6]}))],"\n");
  even:=ClosureGroup(M,Pcgs(P)[5]);
  Print("G tops contained in even maximal: ",List(h{[4..6]},Y->IsSubset(even,Y)),"\n");
  Assert(0,IsSubset(k[3],S) and Index(S,U)=4 and Index(W,R)=2 and Index(U,R)=2);
  Assert(0,Index(h[2],h[1])=4 and Index(ClosureGroup(h[3],D),D)=2);
  Assert(0,Length(Set(k{[4..6]}))<>1 or ForAll([4..6],i->h[i]=h[3]));
end;;

Read("lean/L2/yes_leaf_O9/cand_1.g");;
O9Check(O9aMark());
Read("lean/L2/yes_leaf_O9/cand_2.g");;
O9Check(O9bMark());
Read("lean/L2/yes_leaf_O9/cand_3.g");;
O9Check(O9cMark());
Read("lean/L2/yes_leaf_O9/cand_4.g");;
O9Check(O9dMark());
QUIT;
