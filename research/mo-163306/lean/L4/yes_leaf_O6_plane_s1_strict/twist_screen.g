# Isoclinic twist screen: P_chi,z = {(x,c) in P x C4 : c = chi(x) mod 2} / <(z,c^2)>.
# Commutator structure is unchanged; squares outside ker chi pick up z.
# Usage: set TSFILE, TSFUNC (function returning [P,M,N,...]) and Read this file.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

TSCheap := function(G)
  local el, o;
  el := AsList(G);
  o := Collected(List(el, Order));
  return [AbelianInvariants(G), Size(Centre(G)), AbelianInvariants(Centre(G)), Size(DerivedSubgroup(G)),
          AbelianInvariants(DerivedSubgroup(G)), AbelianInvariants(FrattiniSubgroup(G)), o,
          Size(Omega(G,2,1)), Size(Agemo(G,2,1)), List(LowerCentralSeries(G), Size), RankPGroup(G)];
end;

TSMatch := function(a,b) return Number([1..Length(a)], i -> a[i]=b[i]); end;

TSTwist := function(P, X, z)
  local C4, c, Q, e1, e2, chi, lift, S, Z0, hom, T, sub;
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
  Q := DirectProduct(P, C4); e1 := Embedding(Q,1); e2 := Embedding(Q,2);
  chi := function(x) if x in X then return 0; else return 1; fi; end;
  lift := x -> Image(e1,x) * Image(e2, c^chi(x));
  S := Subgroup(Q, Concatenation(List(GeneratorsOfGroup(P), lift), [Image(e2,c^2)]));
  Z0 := Subgroup(Q, [Image(e1,z)*Image(e2,c^2)]);
  hom := NaturalHomomorphismByNormalSubgroup(S, Z0);
  T := Image(hom);
  sub := Y -> Image(hom, Subgroup(S, Concatenation(List(GeneratorsOfGroup(Y), lift), [Image(e2,c^2)])));
  return rec(T := T, sub := sub);
end;

TSScreen := function(data)
  local P, M, N, D, Gs, phi, V, Xs, zs, X, z, tw, Mt, Nt, Gt, iM, iN, iG, sMN, sG, res, best, r, iso, k;
  P := data[1]; M := data[2]; N := data[3];
  if not IsCyclic(P/M) then k := M; M := N; N := k; fi;
  Assert(0, IsCyclic(P/M) and Index(P,M)=4 and IsElementaryAbelian(P/N) and Index(P,N)=4);
  D := Intersection(M,N);
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi);
  Gs := List(Filtered(MaximalSubgroups(P), G -> IsSubset(G,N)), G -> G);
  Xs := Concatenation([P], MaximalSubgroups(P));
  zs := Filtered(AsList(Omega(Centre(P),2,1)), x -> x <> One(P) and x in D);
  Print("# |P|=", Size(P), " |D|=", Size(D), " #chi=", Length(Xs)-1, " #z=", Length(zs), "\n");
  res := [];
  for X in Xs do for z in zs do
    if X = P and z <> zs[1] then continue; fi;
    tw := TSTwist(P, X, z);
    Mt := tw.sub(M); Nt := tw.sub(N); Gt := List(Gs, tw.sub);
    iM := TSCheap(Mt); iN := TSCheap(Nt); iG := List(Gt, TSCheap);
    sMN := TSMatch(iM, iN);
    sG := TSMatch(iG[1],iG[2]) + TSMatch(iG[1],iG[3]) + TSMatch(iG[2],iG[3]);
    r := [sMN, sG, Position(Xs,X), Position(zs,z),
          Number(AsList(Mt), x -> Order(x)<=2), Number(AsList(Nt), x -> Order(x)<=2),
          List(Gt, G -> Number(AsList(G), x -> Order(x)<=2))];
    Add(res, r);
    Print("TW ", r, "\n");
  od; od;
  Sort(res, function(a,b) return a[1]*3+a[2] > b[1]*3+b[2]; end);
  Print("# best (max sMN=11, sG=33): ", res{[1..Minimum(5,Length(res))]}, "\n");
  return res;
end;
