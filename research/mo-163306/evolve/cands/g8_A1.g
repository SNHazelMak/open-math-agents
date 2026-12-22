Candidate := function()
  local A, a, b, c, d, e, f, aut, T, alpha, P, z, iso;
  A := AbelianPcpGroup([8,4,4,4,2,2]);
  a := A.1; b := A.2; c := A.3; d := A.4; e := A.5; f := A.6;
  aut := GroupHomomorphismByImages(A, A, [a,b,c,d,e,f],
    [a*d,b^3,c^3,d*a^4,e*f,f*a^4]);
  T := Group((1,2,3,4,5,6,7,8));
  alpha := GroupHomomorphismByImages(T, Group(aut), [T.1], [aut]);
  P := SemidirectProduct(T, alpha, A);
  # Identify the fourth power of the acting generator with the common
  # terminal commutator of the two length-three chains.
  z := Image(Embedding(P,1),T.1^4)*Image(Embedding(P,2),a^4);
  iso := IsomorphismPcGroup(P);
  return Image(iso)/Subgroup(Image(iso),[Image(iso,z)]);
end;
