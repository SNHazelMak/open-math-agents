R := Integers mod 8;
e := function(i, j)
  local M;
  M := IdentityMat(3, R);
  M[i][j] := M[i][j] + One(R);
  return M;
end;
H := Group([e(1, 2), e(1, 3), e(2, 3)]);
Print("order ", Size(H), " class ", NilpotencyClassOfGroup(H), " d ",
      Length(AbelianInvariants(H)), "\n");
A := AutomorphismGroup(H);
Print("aut order ", Size(A), "\n");
Print("aut element orders ", Collected(List(ConjugacyClasses(A), c -> Order(Representative(c)))), "\n");
QUIT;
