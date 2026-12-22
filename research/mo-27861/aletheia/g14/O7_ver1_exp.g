# Verifier check of (2): exp Z(Aut Y) divides gcd(exp Z(Y), exp Y^ab) for noncyclic, non-elementary-abelian 2-groups Y.
# Orders 4..64 all; order 128 those with census |Aut| <= 4096.
SizeScreen([256,100]);;
ReadCensus := function(n)
  local res,lo,f,i,v;
  res := [];
  for lo in [1,401..1+400*QuoInt(NrSmallGroups(n)-1,400)] do
    f := InputTextFile(Concatenation("../../search/out/ag_",String(n),"_",String(lo),".txt"));
    for i in [lo..Minimum(lo+399,NrSmallGroups(n))] do
      v := SplitString(ReadLine(f)," \r\n");
      res[i] := Int(v[4]);
    od;
    CloseStream(f);
  od;
  return res;
end;;
O7ExpTest := function(Y)
  local A,e,g;
  A := AutomorphismGroup(Y);
  e := Exponent(Centre(Image(NiceMonomorphism(A))));
  g := Gcd(Exponent(Centre(Y)),Maximum(AbelianInvariants(Y)));
  return g mod e = 0;
end;;
for O7N in [4,8,16,32,64,128] do
  O7s := ReadCensus(O7N); O7c := 0;
  for O7i in [1..NrSmallGroups(O7N)] do
    O7Y := SmallGroup(O7N,O7i);
    if IsCyclic(O7Y) or IsElementaryAbelian(O7Y) then continue; fi;
    if O7N=128 and O7s[O7i]>4096 then continue; fi;
    O7c := O7c+1;
    if not O7ExpTest(O7Y) then Print("FAIL ",[O7N,O7i],"\n"); fi;
  od;
  Print(O7N," tested=",O7c,"\n");
od;
Print("DONE\n");
QUIT;
