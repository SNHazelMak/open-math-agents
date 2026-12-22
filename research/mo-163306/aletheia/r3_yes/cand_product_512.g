# Product-family near-miss (Lemma 3): P = (Q8 x C8) x Q8, |P| = 512.  B = Q8, B0 = Z(Q8): the three G_i = A x C4 are
# isomorphic, but A0 x Q8 is not isomorphic to A x C2 for any C4-kernel A0 of A = Q8 x C8.
Candidate := function()
  return DirectProduct(QuaternionGroup(8), CyclicGroup(8), QuaternionGroup(8));
end;
