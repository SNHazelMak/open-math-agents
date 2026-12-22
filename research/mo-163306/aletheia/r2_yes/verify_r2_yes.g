SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
LoadPackage("autpgrp");;
Read("amalgam.g");;

CheckR2 := function(ok, step)
  if not ok then
    Print("FAIL: ", step, "\n");
    QUIT_GAP(1);
  fi;
end;;

VerifyPairR2 := function(P, M, N)
  local Y, mu, nu, Da, Db, A, theta, m1, m2, beta, r, iso, h, mats, a, b, da, db, tt, u1, u2, rr, ginv;
  Y := N;
  mu := IsomorphismGroups(Y, M);
  nu := IdentityMapping(Y);
  Da := Intersection(M, N);
  Db := PreImage(mu, Da);
  theta := GroupHomomorphismByImages(Db, Da, GeneratorsOfGroup(Db), List(GeneratorsOfGroup(Db), x -> Image(mu, x)));
  A := AutomorphismGroup(Y);
  m1 := First(GeneratorsOfGroup(Y), x -> not x in Db);
  m2 := First(GeneratorsOfGroup(Y), x -> not x in ClosureGroup(Db, m1));
  beta := m -> GroupHomomorphismByImages(Y, Y, GeneratorsOfGroup(Y), List(GeneratorsOfGroup(Y), x -> x^Image(mu, m)));
  r := AmBuild(Y, A, Db, theta, m1, m2, beta(m1), beta(m2));
  CheckR2(r <> fail, "Lemma 1b: reconstructed data rejected");
  iso := IdGroup(P);
  ginv := SortedList(List(List([m1, m2, m1*m2], x -> ClosureGroup(N, Image(mu, x))), IdGroup));
  CheckR2(IdGroup(r.P) = iso and IsNormal(r.P, r.M) and IsNormal(r.P, r.N)
      and IdGroup(r.M) = IdGroup(M) and IdGroup(r.N) = IdGroup(N)
      and IdGroup(r.D) = IdGroup(Da) and Index(r.P, r.D) = 16
      and AbelianInvariants(FactorGroup(r.P,r.M)) = [4]
      and AbelianInvariants(FactorGroup(r.P,r.N)) = [2,2]
      and SortedList(List(r.G, IdGroup)) = ginv, "Lemma 1: wrong reconstructed tuple");
  mats := List(List([m1,m2,m1*m2], x -> ClosureGroup(N, Image(mu,x))), AmInvG);
  CheckR2(ForAll([1..3], i -> ForAll([1..3], j ->
      mats[i] = mats[j] or IdGroup(ClosureGroup(N, Image(mu,[m1,m2,m1*m2][i]))) <>
                            IdGroup(ClosureGroup(N, Image(mu,[m1,m2,m1*m2][j]))))),
      "non-invariant fingerprint");
  a := First(GeneratorsOfGroup(Y), x -> not x in Da);;
  b := First(GeneratorsOfGroup(Y), x -> not x in Db);;
  a := ConjugatorAutomorphismNC(Y,a);;
  b := ConjugatorAutomorphismNC(Y,b);;
  nu := a;;
  mu := b * mu;;
  da := PreImagesSet(nu, Da);;
  db := PreImagesSet(mu, Da);;
  tt := GroupHomomorphismByImages(db, da, GeneratorsOfGroup(db),
        List(GeneratorsOfGroup(db), x -> PreImagesRepresentative(nu, Image(mu,x))));;
  u1 := PreImagesRepresentative(b,m1);;
  u2 := PreImagesRepresentative(b,m2);;
  beta := m -> GroupHomomorphismByImages(Y, Y, GeneratorsOfGroup(Y),
      List(GeneratorsOfGroup(Y), x -> PreImagesRepresentative(nu, Image(nu,x)^Image(mu, m))));
  rr := AmBuild(Y,A,db,tt,u1,u2,beta(u1),beta(u2));;
  CheckR2(rr <> fail and IdGroup(rr.P)=iso and SortedList(List(rr.G, IdGroup))=ginv,
      "Lemma 3: relabelled data");
end;;

VerifyOrdersR2 := function(groups)
  local P, norms, Ms, Ns, n, nx, np, N, M, ids, first, ai;
  n := 0; np := 0; ids := [];
  for P in groups do
    ai := AbelianInvariants(P);
    if Length(ai)<3 or not ForAny(ai,k->k mod 4=0) then continue; fi;
    norms := Filtered(NormalSubgroups(P), X -> Index(P,X)=4 and not IsAbelian(X));
    Ms := Filtered(norms, X -> AbelianInvariants(FactorGroup(P,X))=[4]);
    Ns := Filtered(norms, X -> AbelianInvariants(FactorGroup(P,X))=[2,2]);
    first := true;
    for N in Ns do
      for M in Ms do
        if Index(N,Intersection(M,N))=4 and IdGroup(M)=IdGroup(N) then
          n := n + 1;
          if first then
            first := false; np := np + 1; Add(ids,IdGroup(P)[2]);
            VerifyPairR2(P,M,N);
          fi;
        fi;
      od;
    od;
  od;
  return [n,np,Set(ids)];
end;;

for n in [16,32,64] do
  Print("DIRECT ", n, " ", VerifyOrdersR2(AllSmallGroups(n)), "\n");
od;
ids128 := [302,303,304,305,306,462,463,465,466,468,469,470,471,473,474,475,
  486,489,531,543,545,551,555,556,559,560,630,631,696,841,842,1000,1001,1005,
  1006,1018,1020,1021,1023,1044,1045,1047,1048,1074,1076,1077,1603,1605,1647];;
Print("DIRECT SELECTED 128 ", VerifyOrdersR2(List(ids128, j -> SmallGroup(128,j))), "\n");
Print("DIRECT SELECTED 256 ", VerifyOrdersR2([
  DirectProduct(SmallGroup(64,111),CyclicGroup(4)), DirectProduct(SmallGroup(128,696),CyclicGroup(2)),
  DirectProduct(SmallGroup(128,1647),CyclicGroup(2)), DirectProduct(SmallGroup(64,111),SmallGroup(4,2))]), "\n");
for n in [4,8,16,32] do
  AmRecordIds := true;
  hits := [];
  for i in [1..NrSmallGroups(n)] do
    s := AmSearchY(SmallGroup(n,i),1000000,1000000);
    CheckR2(not s.capped and s.bigC=0, "validation cap");
    if IsBound(s.ids) then Append(hits,s.ids); fi;
  od;
  Print("BUILT ", 4*n, " ", Length(hits), " ", Set(List(hits,x->x[1][2])), "\n");
od;
QUIT;
