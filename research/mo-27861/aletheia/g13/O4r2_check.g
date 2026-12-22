# Run in g13 using O4r2_check0.g and O4r2_check1.g.
SizeScreen([200,100]);;
DecideO4 := function(r)
  local G, A, P, Z, c, e, d, Q, hom, innerProduct, s;
  G := SmallGroup(256, r[1]);
  A := AutomorphismGroup(G);
  s := Size(A);
  if [s, Size(Centre(G)), Exponent(Centre(G)), Maximum(AbelianInvariants(G))]
      <> r{[2..5]} then Error("census mismatch ", r); fi;
  P := Image(IsomorphismPcGroup(A));
  Z := Centre(P);
  c := Size(Z);
  e := Exponent(Z);
  if s = c then return [c,e,"abelian",0]; fi;
  if e <> r[4] then return [c,e,"exp",0]; fi;
  if r[3] > r[4] and c > e then return [c,e,"role",0]; fi;
  if c * 128 < s then return [c,e,"outer",0]; fi;
  Q := P/Z;
  d := AbelianInvariants(Q);
  hom := Product(d, x -> Product(AbelianInvariants(Z), y -> Gcd(x,y)));
  innerProduct := Size(Q) * hom / Size(Centre(Q));
  if not IsInt(innerProduct) then Error("noninteger bound ", r); fi;
  if 256 mod innerProduct <> 0 then return [c,e,"I",innerProduct]; fi;
  return [c,e,"aut",Size(AutomorphismGroup(P))];
end;;
outO4 := Concatenation("O4r2_check",String(partO4),".out");;
doneO4 := [];;
if IsExistingFile(outO4) then
  for lineO4 in SplitString(StringFile(outO4),"\n") do
    if lineO4 <> "" and lineO4[1] <> '#' then
      Add(doneO4,Int(SplitString(lineO4," ")[1]));
    fi;
  od;
fi;
for lineO4 in SplitString(StringFile("O4r2_input.txt"),"\n") do
  if lineO4 = "" then continue; fi;
  rowO4 := List(SplitString(lineO4," "),Int);
  if rowO4[1] mod 2 <> partO4 or rowO4[1] in doneO4 then continue; fi;
  resultO4 := DecideO4(rowO4);
  AppendTo(outO4,rowO4[1]," ",rowO4[2]," ",resultO4[1]," ",resultO4[2]," ",
           resultO4[3]," ",resultO4[4],"\n");
od;
AppendTo(outO4,"# DONE\n");
QUIT;
