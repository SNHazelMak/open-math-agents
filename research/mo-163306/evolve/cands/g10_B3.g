# Index-two subgroup in the principal 2-subgroup of Sp(4,Z/4).
# The omitted congruence root is supplied by the square of the lifted GL2
# transvection, leaving abelianization (4,2,2,2) and nilpotency class four.
Candidate := function()
  local R, E, gens, x, z, i, j, H, Q;
  R := Integers mod 4;
  E := function(i,j,k)
    local a;
    a := IdentityMat(4,R);
    a[i][j] := a[i][j] + ZmodnZObj(k,4);
    return a;
  end;
  gens := [];
  x := IdentityMat(4,R);
  x[1][2] := One(R);
  x[4][3] := ZmodnZObj(3,4);
  Add(gens,x);
  Add(gens,E(2,4,1));
  for i in [1,2] do
    for j in [1,2] do
      if not (i=1 and j=2) then
        z := IdentityMat(4,R);
        z[i][j] := z[i][j] + ZmodnZObj(2,4);
        z[j+2][i+2] := z[j+2][i+2] + ZmodnZObj(2,4);
        Add(gens,z);
      fi;
    od;
  od;
  for i in [1,2] do
    Add(gens,E(i,i+2,2));
    Add(gens,E(i+2,i,2));
  od;
  z:=E(1,4,2); z[2][3]:=z[2][3]+ZmodnZObj(2,4); Add(gens,z);
  z:=E(3,2,2); z[4][1]:=z[4][1]+ZmodnZObj(2,4); Add(gens,z);
  H := Group(gens);
  Q := Image(IsomorphismPcGroup(H));
  return Representative(ConjugacyClassesMaximalSubgroups(Q)[10]);
end;
