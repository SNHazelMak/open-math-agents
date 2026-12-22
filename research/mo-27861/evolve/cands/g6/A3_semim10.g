semi := function(q, which)
  local F, w, B, frob, bl, sl, gens, i, extra, G, n;
  F := GF(q); w := PrimitiveRoot(F); n := DegreeOverPrimeField(F);
  B := Basis(F, List([0..n-1], k -> w^k));
  bl := m -> BlownUpMat(B, m);
  frob := List(BasisVectors(B), b -> Coefficients(B, b^Characteristic(F)));
  frob := DirectSumMat(frob, frob);
  sl := List(GeneratorsOfGroup(SL(2,q)), bl);
  i := bl(w^((q-1)/4) * IdentityMat(2, F));
  if which = 1 then extra := frob;
  elif which = 2 then extra := bl([[w,0],[0,1]]*One(F));
  else extra := bl([[w,0],[0,1]]*One(F)) * frob; fi;
  G := Group(Concatenation(sl, [i, extra]));
  G := Image(IsomorphismPermGroup(G));
  return Image(SmallerDegreePermutationRepresentation(G));
end;
CAND := semi(9,3);

