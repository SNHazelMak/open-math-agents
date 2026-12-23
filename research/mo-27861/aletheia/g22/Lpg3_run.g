Lpg3Run := function(n, ids, exact)
  local i, G, R, A, aA, nok, nstrict, ndrop, nexact, ndropex, line;
  nok := 0; nstrict := 0; ndrop := 0; nexact := 0; ndropex := 0;
  for i in ids do
    G := SmallGroup(n, i);
    R := Lpg3Data(G);
    if not R.ok then Print("FAIL ", [n, i], " ", R, "\n"); fi;
    if R.ok then nok := nok + 1; fi;
    if R.strict then nstrict := nstrict + 1; fi;
    if R.droplocus then ndrop := ndrop + 1; fi;
    line := Concatenation("CASE ", String([n, i]), " p=", String(R.p), " a=", String(R.a), " d=", String(R.d),
      " r=", String(R.r), " s=", String(R.s), " t=", String(R.t), " cl=", String(R.cl), " dimB=", String(R.dimB),
      " bound=", String(R.bound), " strict=", String(R.strict), " drop=", String(R.droplocus));
    if exact then
      A := AutSucc(G);
      aA := PRankExact(A);
      nexact := nexact + 1;
      if aA < R.bound then Print("EXACTFAIL ", [n, i], "\n"); fi;
      if aA < R.a then ndropex := ndropex + 1; fi;
      line := Concatenation(line, " aAut=", String(aA), " |Aut|=", String(Size(A)));
    fi;
    Print(line, "\n");
  od;
  Print("TOTAL n=", n, " groups=", Length(ids), " ok=", nok, " strict=", nstrict, " droplocus=", ndrop,
        " exact=", nexact, " exactdrops=", ndropex, "\n");
end;
