SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;

Y := SmallGroup(256, 1139);;
Print("Y1139 ab ", AbelianInvariants(Y), " class ", NilpotencyClassOfGroup(Y),
      " exp ", Exponent(Y), " |Y'| ", Size(DerivedSubgroup(Y)),
      " |Z| ", Size(Centre(Y)), "\n");
Print("lcs ", List(LowerCentralSeries(Y), Size), "\n");
Print("ds ", List(DerivedSeries(Y), Size), "\n");
phi := NaturalHomomorphismByNormalSubgroup(Y, FrattiniSubgroup(Y));
Print("d ", Length(Pcgs(Image(phi))), " |Phi| ", Size(FrattiniSubgroup(Y)), "\n");

FindQ8 := function(n)
  local G, a, b, H, cnt;
  G := GL(n, 2);
  cnt := 0;
  repeat
    a := Random(G);
  until Order(a) = 4;
  while cnt < 400 do
    b := Random(G);
    if Order(b) = 4 and a^2 = b^2 and b^-1 * a * b = a^-1 then
      H := Group(a, b);
      Print("found size ", Size(H), " id ", IdGroup(H), " n ", n, "\n");
      return H;
    fi;
    cnt := cnt + 1;
  od;
  Print("no random Q8 in ", cnt, " trials n=", n, "\n");
  return fail;
end;
FindQ8(4);
FindQ8(5);
QUIT;
