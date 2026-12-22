SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# --- Lemma 2: Aut orders of abelian 2-groups of order <= 8 ---
Print("AUT ");
for spec in [[2],[4],[2,2],[8],[4,2],[2,2,2]] do
  A:=AbelianGroup(spec);
  Print(spec, ":", Size(AutomorphismGroup(A)), " ");
od;
Print("\n");
G:=GL(3,2);
a4s:=Filtered(ConjugacyClassesSubgroups(G), c->Size(Representative(c))=12 and IsomorphismGroups(Representative(c), AlternatingGroup(4))<>fail);
Print("A4_IN_GL32 ", Length(a4s), "\n");

# --- Lemma 5b coset check on the chain models (Step 1 module) ---
Read("chain.g");;
Eof:=function(X)
  local f;
  f:=NaturalHomomorphismByNormalSubgroup(X, DerivedSubgroup(X));
  return PreImage(f, Omega(Image(f), 2, 1));
end;;
Lof:=function(X)
  local U;
  U:=DerivedSubgroup(Eof(X));
  return ClosureGroup(CommutatorSubgroup(U, X), Agemo(U, 2));
end;;
Rof:=function(X)
  local U;
  U:=DerivedSubgroup(X);
  return ClosureGroup(CommutatorSubgroup(U, X), Agemo(U, 2));
end;;

for mk in [[2,4],[4,4],[2,2]] do
  p:=Chain8(mk[1], mk[2]);
  P:=p[1]; M:=p[2]; N:=p[3]; D:=p[4];
  # recover c: the unique order-2 generator of M/D that squares into M' on the whole coset
  MD:=RightCosets(M, D);
  outside:=Filtered(MD, C->C<>D);
  # an element is a "c-type" coset if EVERY element squares into M'
  good:=[];
  bad:=[];
  for C in outside do
    rep:=Representative(C);
    allin:=ForAll(AsList(D), x->(x*rep)^2 in DerivedSubgroup(M));
    if allin then Add(good, C); else Add(bad, C); fi;
  od;
  EsubM:=Eof(M); EsubN:=Eof(N);
  # predicted E(M) is the union of D and the good cosets
  pred:=D;
  for C in good do pred:=ClosureGroup(pred, Representative(C)); od;
  Print("CHAIN ", mk,
        " nGood=", Length(good), " nBad=", Length(bad),
        " Eeq ", EsubM=pred,
        " |E(M)|=", Size(EsubM), " |pred|=", Size(pred),
        " |L|=", Size(Lof(M)), ",", Size(Lof(N)),
        " |R|=", Size(Rof(M)), ",", Size(Rof(N)),
        " Y ", AbelianInvariants(D/DerivedSubgroup(D)),
        "\n");
  if Length(good)<>1 or EsubM<>pred then Error("E(M) coset claim failed"); fi;
  # every element of a bad coset squares outside M'
  for C in bad do
    if not ForAll(AsList(D), x->not ((x*Representative(C))^2 in DerivedSubgroup(M))) then
      Error("bad coset has a square in M'");
    fi;
  od;
od;
Print("COSETS_OK\n");

# --- Lemma 3: [x,a]^2=1 whenever a^2=1 and [x,a] is central ---
nseen:=0; nfail:=0;
for nn in [32,64] do
  for id in [1..NrSmallGroups(nn)] do
    GG:=SmallGroup(nn,id);
    if IsAbelian(GG) then continue; fi;
    gens:=SmallGeneratingSet(GG);
    for aa in gens do
      if Order(aa)<>2 then continue; fi;
      for xx in gens do
        cc:=Comm(xx,aa);
        if cc in Centre(GG) then
          nseen:=nseen+1;
          if cc^2<>Identity(GG) then nfail:=nfail+1; fi;
        fi;
      od;
    od;
  od;
od;
Print("PAIR seen ", nseen, " fail ", nfail, "\n");
if nfail>0 or nseen=0 then Error("pairing identity failed"); fi;

# faithful abelian D=C2^3, alpha=1, d=1: |M'|<=4 and Z(M)<=D
D:=ElementaryAbelianGroup(8);
A:=AutomorphismGroup(D);
emb:=First(ConjugacyClassesSubgroups(A), c->Size(Representative(c))=12);
S:=Representative(emb);
isoA:=IsomorphismGroups(AlternatingGroup(4), S);
b:=Image(isoA, (1,2)(3,4));
t:=Image(isoA, (1,2,3));
# build via the same quotient convention as BuildOn8, alpha = id
gens:=MinimalGeneratingSet(D);
iddata:=List(gens, v->Position(AsList(D), v));
bdata:=List(gens, v->Position(AsList(D), Image(b, v)));
tdata:=List(gens, v->Position(AsList(D), Image(t, v)));
# alpha = identity, which commutes; alpha^4 = id = Inn(1)
adata:=iddata;
p:=BuildOn8(D, gens, [adata, bdata, tdata, Position(AsList(D), Identity(D))]);
M:=p[2]; N:=p[3]; DD:=p[4];
Print("ABEL |P|=", Size(p[1]), " |M'|=", Size(DerivedSubgroup(M)),
      " elem ", IsElementaryAbelian(DerivedSubgroup(M)),
      " Z(M)<=D ", IsSubgroup(DD, Centre(M)),
      " |N'|=", Size(DerivedSubgroup(N)), "\n");
if Size(DerivedSubgroup(M))>4 or not IsElementaryAbelian(DerivedSubgroup(M)) then
  Error("Lemma 3 bound failed");
fi;
if not IsSubgroup(DD, Centre(M)) then Error("Z(M) not in D"); fi;
Print("ALLDONE\n");
QUIT;
