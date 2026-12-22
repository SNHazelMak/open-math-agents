SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

Check := function(test, label)
  if not test then Error(label); fi;
end;;
QKernels := function(G, Q)
  return Set(List(GQuotients(G, Q), Kernel));
end;;
ActualOvergroups := function(G, H)
  return Filtered(NormalSubgroups(G), U -> Index(G, U) = 2 and IsSubset(U, H));
end;;
Prod := function(A, U, B, V)
  local G, i, j;
  G := DirectProduct(A, B);
  i := Embedding(G, 1); j := Embedding(G, 2);
  return [G, ClosureGroup(Image(i, U), Image(j, V))];
end;;

V4 := ElementaryAbelianGroup(IsPcGroup, 4);;
C4 := CyclicGroup(IsPcGroup, 4);;
ReviewSmall := function()
  local nb, na, j, i, A, B, a, b, las, lbs, Bs, tri, P, m, n, gs, targets, rankb, tests,
        qs, nr, match, allover, witnesses, squares, squareIso, right;
  tests := 0; match := 0; witnesses := 0; squares := 0; squareIso := 0;
  for nb in [4,8,16,32] do
    for j in [1..NrSmallGroups(nb)] do
      B := SmallGroup(nb,j);
      lbs := QKernels(B,V4);
      Bs := List(lbs, b -> [b, ActualOvergroups(B,b)]);
      for na in [4,8,16] do
        if na*nb > 256 then continue; fi;
        for i in [1..NrSmallGroups(na)] do
          A := SmallGroup(na,i);
          las := QKernels(A, C4);
          if las = [] then continue; fi;
          for tri in Bs do
            b := tri[1];
            Check(Length(tri[2])=3, "B has wrong number of overgroups");
            right := Prod(A,A,B,b);
            P := right[1]; n := right[2];
            targets := Set(List(tri[2], U -> IdGroup(Prod(A,A,B,U)[2])));
            qs := NaturalHomomorphismByNormalSubgroup(P,n);
            gs := List(Filtered(AllSubgroups(Image(qs)), U -> Size(U)=2), U -> PreImage(qs,U));
            Check(targets = Set(List(gs,IdGroup)), "product overgroups disagree");
            allover := Length(targets)=1;
            Check(allover = (Length(Set(List(tri[2],IdGroup)))=1), "overgroup cancellation");
            for a in las do
              tests := tests+1;
              m := Prod(A,a,B,B)[2];
              nr := IdGroup(m)=IdGroup(n);
              if na=nb and i=j then
                squares := squares+1;
                if nr then squareIso := squareIso+1; fi;
                Check(nr = (IdGroup(a)=IdGroup(b)), "square cancellation");
              fi;
              if nr then
                match := match+1;
                if IsAbelian(A) or IsAbelian(B) then
                  Check(Size(DerivedSubgroup(m))=Size(DerivedSubgroup(P)), "derived group of abelian-factor match");
                fi;
                rankb := Length(AbelianInvariants(B));
                Check(rankb <= Length(AbelianInvariants(b))+1, "rank bound");
                if allover then witnesses := witnesses+1; fi;
              fi;
            od;
          od;
        od;
      od;
    od;
  od;
  Print("SMALL products=",tests," kernel matches=",match," square pairs=",squares,
        " square kernel matches=",squareIso," witnesses=",witnesses,"\n");
end;;

ReviewMixed := function()
  local B, A, P, f, i, j, a, b, H, I, KA, KB, Hprime, pa, pb, seen,
        spec, aIm, bIm, sizes;
  seen := [];
  for spec in [[8,4,4,1],[8,4,8,1],[8,4,16,3],[4,1,4,1],[4,1,8,1],[4,1,16,3],[16,3,4,1]] do
    B := SmallGroup(spec[1],spec[2]); A := SmallGroup(spec[3],spec[4]);
    P := DirectProduct(B,A);
    i := Embedding(P,1); j := Embedding(P,2);
    for f in GQuotients(P,C4) do
      b := i*f; a := j*f;
      aIm := Image(a); bIm := Image(b);
      if Size(aIm)=1 or Size(bIm)=1 then continue; fi;
      H := Kernel(f); I := Intersection(aIm,bIm);
      KA := PreImage(a,I); KB := PreImage(b,I);
      pa := Projection(P,1); pb := Projection(P,2);
      Check(Image(pa,H)=KB and Image(pb,H)=KA, "incorrect image of a mixed kernel");
      Hprime := ClosureGroup(Image(i,DerivedSubgroup(KB)),Image(j,DerivedSubgroup(KA)));
      Check(DerivedSubgroup(H)=Hprime, "incorrect mixed derived group");
      sizes := [Size(bIm),Size(aIm),Size(I)];
      Add(seen,sizes);
      if spec=[8,4,4,1] then Check(IdGroup(H)=[8,4], "quaternion by C4 graph"); fi;
      if spec=[8,4,8,1] then Check(Exponent(H)=4, "quaternion by C8 exponent"); fi;
    od;
  od;
  Print("MIXED ",Collected(seen),"\n");
end;;

ReviewRanks := function()
  local i, Y, ct;
  ct := 0;
  for i in [54631..56092] do
    Y := SmallGroup(256,i);
    if Size(DerivedSubgroup(Y))=4 and RankPGroup(Y)>=6 then
      Check(RankPGroup(Y)=6 and FrattiniSubgroup(Y)=DerivedSubgroup(Y)
            and not ForAny(AbelianInvariants(Y), x -> x mod 4=0), "high-rank base has a cyclic order-four quotient");
      ct := ct+1;
    fi;
  od;
  Print("RANK excluded without any C4 quotient=",ct,"\n");
end;;

ReviewRanks();;
ReviewMixed();;
ReviewSmall();;
QUIT;
