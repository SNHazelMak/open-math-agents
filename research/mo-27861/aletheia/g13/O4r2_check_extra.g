# Unrestricted two-cycle supplement. Zero input exponent means replay the Hom test.
SizeScreen([200,100]);;
HomO4 := function(Q,Z)
  local z;
  z := AbelianInvariants(Z);
  return Product(AbelianInvariants(Q), x -> Product(z, y -> Gcd(x,y)));
end;;
ExtraO4 := function(r)
  local n,G,A,P,Z,c,e,Q,b,s;
  n := r[1];
  G := SmallGroup(n,r[2]);
  if r[4] = 0 then return [0,0,"hom",HomO4(G,Centre(G))]; fi;
  A := AutomorphismGroup(G);
  s := Size(A);
  if s <> r[3] or Exponent(Centre(G)) <> r[4] then Error("mismatch ",r); fi;
  P := Image(IsomorphismPcGroup(A));
  Z := Centre(P);
  c := Size(Z);
  e := Exponent(Z);
  if s = c then return [c,e,"abelian",0]; fi;
  if e <> r[4] then return [c,e,"exp",0]; fi;
  if c * n < 2*s then return [c,e,"outer",0]; fi;
  Q := P/Z;
  b := Size(Q)*HomO4(Q,Z)/Size(Centre(Q));
  if not IsInt(b) then Error("noninteger bound ",r); fi;
  if n mod b <> 0 then return [c,e,"I",b]; fi;
  return [c,e,"aut",Size(AutomorphismGroup(P))];
end;;
outO4 := Concatenation("O4r2_check",String(partO4+2),".out");;
doneO4 := [];;
if IsExistingFile(outO4) then
  for lineO4 in SplitString(StringFile(outO4),"\n") do
    if lineO4 <> "" and lineO4[1] <> '#' then
      Add(doneO4,List(SplitString(lineO4," "){[1,2]},Int));
    fi;
  od;
fi;
for lineO4 in SplitString(StringFile("O4r2_extra.txt"),"\n") do
  if lineO4 = "" then continue; fi;
  rowO4 := List(SplitString(lineO4," "),Int);
  if rowO4[2] mod 2 <> partO4 or rowO4{[1,2]} in doneO4 then continue; fi;
  resultO4 := ExtraO4(rowO4);
  AppendTo(outO4,rowO4[1]," ",rowO4[2]," ",rowO4[3]," ",resultO4[1]," ",
           resultO4[2]," ",resultO4[3]," ",resultO4[4],"\n");
od;
AppendTo(outO4,"# DONE\n");
QUIT;
