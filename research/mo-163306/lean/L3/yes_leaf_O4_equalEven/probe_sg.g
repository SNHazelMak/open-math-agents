SizeScreen([4000, 24]);;
a := SmallGroup(64, 90);;
b := SmallGroup(64, 61);;
Inv := function(G)
  return [AbelianInvariants(G), AbelianInvariants(Centre(G)),
          List(LowerCentralSeries(G), Size), Exponent(G),
          Size(DerivedSubgroup(G)), Size(Omega(G, 2, 1)),
          NilpotencyClassOfGroup(G), RankPGroup(G)];
end;;
Print("90 ", Inv(a), "\n");
Print("61 ", Inv(b), "\n");
Print("id90 ", IdGroup(a), " id61 ", IdGroup(b), "\n");
# also the known Case-2 host
h := SmallGroup(128, 696);;
Print("696 ab ", AbelianInvariants(h), " class ", NilpotencyClassOfGroup(h),
      " |Z| ", Size(Centre(h)), " exp ", Exponent(h), "\n");
QUIT;
