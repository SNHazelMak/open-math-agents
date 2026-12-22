# Verifier library for O5: explicit construction of T_Q(P) = {(q,b) : pi b = c_q pi}
# Returns rec(T, R, Q, d) with R the kernel of T -> Q (as a subgroup of T).
O5vBuildT := function(P, N)
  local pi, Q, AP, APN, AQ, isoAQ, AQp, isoAP, APp, isoQ, Qp, gQ, ind, gens, f1, f2, T, prj, R, Im, Q1, A1, g1, g2;
  pi := NaturalHomomorphismByNormalSubgroup(P, N);
  Q := ImagesSource(pi);
  AP := AutomorphismGroup(P);
  APN := Stabilizer(AP, N, function(S,a) return Image(a,S); end);
  isoAP := IsomorphismPermGroup(APN);
  APp := Image(isoAP);
  if Size(Q) = 1 then
    return rec(T := APp, R := APp, Q := Q);
  fi;
  AQ := AutomorphismGroup(Q);
  isoAQ := IsomorphismPermGroup(AQ);
  AQp := Image(isoAQ);
  gQ := GeneratorsOfGroup(Q);
  ind := function(b)
    return GroupHomomorphismByImagesNC(Q, Q, gQ,
      List(gQ, g -> Image(pi, Image(b, PreImagesRepresentative(pi, g)))));
  end;
  gens := GeneratorsOfGroup(APp);
  if Length(gens) = 0 then gens := [One(APp)]; fi;
  f2 := GroupHomomorphismByImages(APp, AQp, gens,
          List(gens, x -> Image(isoAQ, ind(PreImagesRepresentative(isoAP, x)))));
  isoQ := IsomorphismPermGroup(Q);
  Qp := Image(isoQ);
  f1 := GroupHomomorphismByImages(Qp, AQp, GeneratorsOfGroup(Qp),
          List(GeneratorsOfGroup(Qp), x -> Image(isoAQ, InnerAutomorphism(Q, PreImagesRepresentative(isoQ, x)))));
  if f1 = fail or f2 = fail then Error("hom fail"); fi;
  # fibre product over the common image (GAP's SubdirectProduct wants equal images)
  Im := Intersection(Image(f1), Image(f2));
  Q1 := PreImage(f1, Im); A1 := PreImage(f2, Im);
  g1 := GeneratorsOfGroup(Q1); if Length(g1)=0 then g1:=[One(Q1)]; fi;
  g2 := GeneratorsOfGroup(A1); if Length(g2)=0 then g2:=[One(A1)]; fi;
  f1 := GroupHomomorphismByImages(Q1, Im, g1, List(g1, x -> Image(f1, x)));
  f2 := GroupHomomorphismByImages(A1, Im, g2, List(g2, x -> Image(f2, x)));
  T := SubdirectProduct(Q1, A1, f1, f2);
  if Size(Q1) <> Size(Qp) then Error("Q not covered"); fi;
  prj := Projection(T, 1);
  R := Kernel(prj);
  return rec(T := T, R := R, Q := Q, prj := prj);
end;;

O5vRankOmega := function(A) # A abelian p-group
  return Length(Filtered(AbelianInvariants(A), x -> x > 1));
end;;
