SizeScreen([200,100]);;
Reset(GlobalMersenneTwister, 20261222);;
outf := "V1_lemma.out";; PrintTo(outf, "");;
dividend := function(Xg) local Zc,Q; Zc := Centre(Xg); Q := Xg/Zc;
  return Size(Q)*Product(AbelianInvariants(Q), Xg -> Product(AbelianInvariants(Zc), y -> Gcd(Xg,y)))/Size(Centre(Q)); end;;
bad := 0;; cnt := 0;;
for trial in [1..400] do
  i := Random([1..2328]);
  Xg := SmallGroup(128, i);
  if IsAbelian(Xg) then continue; fi;
  A := AutomorphismGroup(Xg); s := Size(A);
  if s > 2^22 then continue; fi;
  cnt := cnt + 1;
  P := Image(IsomorphismPcGroup(A));
  e := Exponent(Centre(P));
  Zc := Centre(Xg);
  if Gcd(Exponent(Zc), Maximum(AbelianInvariants(Xg))) mod e <> 0 then bad := bad+1; AppendTo(outf,"E fails ",i,"\n"); fi;
  if s mod dividend(Xg) <> 0 then bad := bad+1; AppendTo(outf,"I fails ",i,"\n"); fi;
  d := Length(AbelianInvariants(Xg)); t := Length(AbelianInvariants(Intersection(Zc, FrattiniSubgroup(Xg))));
  if NilpotencyClassOfGroup(Xg) >= 3 then
    if s < 2^(d*t+1)*e then bad := bad+1; AppendTo(outf,"R1 fails ",i,"\n"); fi;
    if 2^PValuation(s,2) = s then
      r := Length(AbelianInvariants(Zc));
      if d*t < Minimum(2*r,3*(r-1)) then bad := bad+1; AppendTo(outf,"R2 fails ",i,"\n"); fi;
    fi;
  fi;
od;
AppendTo(outf, "tested ", cnt, " bad ", bad, "\n# DONE\n");
QUIT;


