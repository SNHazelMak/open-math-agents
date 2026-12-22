# Verifier check: bound (4) and Gaschuetz against census |Aut X| at orders 64,128,256 (class >= 3 X).
# Also reports the minimum slack, and every X with |Aut X| < |X| (there should be none).
SizeScreen([256,100]);;
ReadCensus := function(n)
  local res,lo,f,i,v;
  res := [];
  for lo in [1,401..1+400*QuoInt(NrSmallGroups(n)-1,400)] do
    f := InputTextFile(Concatenation("../../search/out/ag_",String(n),"_",String(lo),".txt"));
    for i in [lo..Minimum(lo+399,NrSmallGroups(n))] do
      v := SplitString(ReadLine(f)," \r\n");
      if Int(v[1])<>n or Int(v[2])<>i then Error("census row"); fi;
      res[i] := Int(v[4]);
    od;
    CloseStream(f);
  od;
  return res;
end;;
hom := function(v,y) return Product(v,b->Product(y,c->Gcd(b,c))); end;;
Run := function(N)
  local s,i,X,Z,I,B,zi,w,d,b,r,a,J,h,H,det,rk,tested,minr,cls,eq;
  s := ReadCensus(N); tested := 0; minr := infinity; eq := 0;
  for i in [1..NrSmallGroups(N)] do
    if s[i]=0 then continue; fi; # cyclic
    if s[i]<N then Print("DECREASE ",[N,i],"\n"); fi;
    X := SmallGroup(N,i);
    if IsAbelian(X) then continue; fi;
    if NilpotencyClassOfGroup(X)<3 then continue; fi;
    tested := tested+1;
    Z := Centre(X); I := X/Z; B := AbelianInvariants(X); zi := AbelianInvariants(Z);
    w := AbelianInvariants(I); d := Length(w); b := Length(B)-d; r := Length(zi);
    a := Maximum(zi); J := Index(I,Centre(I));
    h := hom(w,zi); H := hom(B,zi); det := H/2^b;
    if s[i] < 2*Size(I) then Print("GASCHUETZ ",[N,i],"\n"); fi;
    if s[i] < J*h then Print("SHIFT-h ",[N,i],"\n"); fi;
    if s[i] < J*det then Print("DET ",[N,i]," s=",s[i]," J*det=",J*det,"\n"); fi;
    if Maximum(B)>=a then
      rk := J*a*2^(r*d-1);
      if s[i] < rk then Print("RANK ",[N,i],"\n"); fi;
      if s[i]/Maximum(J*h,J*det,rk) < minr then minr := s[i]/Maximum(J*h,J*det,rk); fi;
      if s[i]=Maximum(J*h,J*det,rk) then eq := eq+1; fi;
    fi;
    if Exponent(Centre(I))>a then Print("EXPZI ",[N,i],"\n"); fi;
  od;
  Print(N," class>=3 tested=",tested," min ratio |Aut|/bound (expB>=expZ)=",minr," equalities=",eq,"\n");
end;;
for O7N in [16,32,64,128] do Run(O7N); od;
Run(256);
Print("DONE\n");
QUIT;
