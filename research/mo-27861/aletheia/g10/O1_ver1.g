# Independent checks of the one-step results. Use the actual inner map, not
# graph edges or just the divisibility of the three indices.
counts := [0,0,0,0,0,0,0,0];;
CheckOne := function(G, label)
  local A, iso, B, I, inn, Z, F, R, FB, RB, T, U, O, eqF, eqR,
        p, x, y, z, img, badp, test, a, g, s, d, fixed;
  test := function(b, msg)
    if not b then Error(label, ": ", msg); fi;
  end;
  G := Image(IsomorphismPermGroup(G));
  A := AutomorphismGroup(G);
  iso := IsomorphismPermGroup(A);
  B := Image(iso);
  inn := GroupHomomorphismByImages(G,B,GeneratorsOfGroup(G),
      List(GeneratorsOfGroup(G), g -> Image(iso,InnerAutomorphism(G,g))));
  test(inn <> fail, "inner map");
  I := Image(inn);
  Z := Centre(G);
  test(Kernel(inn) = Z and IsNormal(B,I), "inner image/kernel");
  O := B/I;
  if IsTrivial(G) then F := G; R := G;
  else F := FittingSubgroup(G); R := RadicalGroup(G); fi;
  if IsTrivial(B) then FB := B; RB := B;
  else FB := FittingSubgroup(B); RB := RadicalGroup(B); fi;
  test(not fail in [F,R,FB,RB], "missing subgroup");
  eqF := Index(G,F) = Index(B,FB);
  eqR := Index(G,R) = Index(B,RB);
  for d in [[F,FB,eqF],[R,RB,eqR]] do
    test(IsSubgroup(d[1],Z) and Image(inn,d[1]) = Intersection(I,d[2]),
         "canonical image and central kernel");
    test((Index(I,Intersection(I,d[2])) = Index(B,d[2])) = d[3], "index criterion");
    test(IsSubgroup(Image(inn,d[1]),CommutatorSubgroup(I,d[2])),
         "action on the quotient");
  od;
  if eqR then
    test(IsSolvableGroup(O), "radical equality outer group");
    # Directly check the action on G/R of the generators above RB.
    for s in GeneratorsOfGroup(RB) do
      a := PreImagesRepresentative(iso,s);
      test(ForAll(GeneratorsOfGroup(G),g -> g^-1*Image(a,g) in R),
           "radical doesn't act trivially");
    od;
    test(IsTrivial(Centre(G/R)), "quotient centre");
    counts[2] := counts[2]+1;
  fi;
  T := PerfectResiduum(G); U := PerfectResiduum(B);
  img := Image(inn,T);
  test(IsSubgroup(U,img) and Size(img)*Size(Intersection(T,Z))=Size(T),
       "perfect image");
  if IsSolvableGroup(O) then
    test(img=U, "solvable outer");
    if not eqR then counts[3] := counts[3]+1; fi;
  fi;
  if eqF then
    test(eqR and IsNilpotentGroup(O), "Fitting equality outer group");
    counts[4] := counts[4]+1;
  fi;
  badp := [];
  for p in Filtered(Set(FactorsInt(Size(G)*Size(B))),IsPrimeInt) do
    x := PCore(G,p); y := PCore(B,p); z := Image(inn,x);
    test(z = Intersection(I,y), "p-core intersection");
    if eqF then
      test(Size(y) = Size(x)*Size(PCore(O,p))/Size(PCore(Z,p)),
           "local p-ratio");
      counts[5] := counts[5]+1;
    fi;
    if eqR and Index(y,z) <> Size(PCore(O,p)) then Add(badp,p); fi;
  od;
  if badp <> [] then
    counts[6] := counts[6]+1;
    if counts[6]=1 then Print("First radical p-core exception: ", label, " p=", badp,"\n"); fi;
  fi;
  fixed := Size(B) = Size(G) and IsomorphismGroups(G,B) <> fail;
  if fixed then
    counts[7] := counts[7]+1;
    test(eqF and eqR and IsTrivial(Intersection(T,Z)), "fixed-point obstruction");
  fi;
  if not IsSolvableGroup(G) then counts[8] := counts[8]+1; fi;
  counts[1] := counts[1]+1;
  if IsString(label) then
    Print(label, ": ", [Size(G), Size(B), eqF, eqR, Size(Intersection(T,Z)), fixed],"\n");
  fi;
end;;
for n in [1..80] do
  Print("Checking order ", n, "\n");
  for j in [1..NrSmallGroups(n)] do
    CheckOne(SmallGroup(n,j),[n,j]);
  od;
od;
Print("All groups through order 80: ",counts,"\n");
CheckOne(AlternatingGroup(4),"A4");
CheckOne(SL(2,5),"SL(2,5)");
CheckOne(GL(2,5),"GL(2,5)");
CheckOne(DirectProduct(AlternatingGroup(5),AlternatingGroup(5)),"A5 x A5");
CheckOne(DirectProduct(AlternatingGroup(5),CyclicGroup(IsPermGroup,4)),"A5 x C4");
CheckOne(DirectProduct(SymmetricGroup(5),CyclicGroup(IsPermGroup,2)),"S5 x C2");
CheckOne(DirectProduct(SymmetricGroup(6),CyclicGroup(IsPermGroup,2)),"S6 x C2");
CheckOne(DirectProduct(MathieuGroup(11),DihedralGroup(IsPermGroup,8)),"M11 x D8");
Print("All checks completed: ",counts,"\n");
QUIT;
