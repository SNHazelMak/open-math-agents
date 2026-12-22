# O3_ver2 theory-light return test, chunk 0. Uses only (F1) and the hypothesis that both centres are prime.
out := "O3_ver2_light_0.out";;
PrintTo(out, "GAP ", GAPInfo.Version, "\n");
stream := InputTextFile("O3_ver2_light_0.txt");;
c := rec(rows := 0, primeZ := 0, primeZA := 0, sizeOK := 0, returns := 0, qneqr := 0);;
line := ReadLine(stream);;
while line <> fail do
  row := List(SplitString(NormalizedWhitespace(line), " "), Int);
  n := row[1]; i := row[2]; s := row[3];
  c.rows := c.rows + 1;
  G := SmallGroup(n, i);
  q := Size(Centre(G));
  if IsPrimeInt(q) and not IsCyclic(G) then
    c.primeZ := c.primeZ + 1;
    A := AutomorphismGroup(G);
    if Size(A) <> s then Error("census mismatch ", row); fi;
    if IsSolvableGroup(A) then P := Image(IsomorphismPcGroup(A)); else P := Image(IsomorphismPermGroup(A)); fi;
    r := Size(Centre(P));
    if IsPrimeInt(r) then
      c.primeZA := c.primeZA + 1;
      if r <> q then c.qneqr := c.qneqr + 1; fi;
      if s <= r*n then
        c.sizeOK := c.sizeOK + 1;
        b := Size(AutomorphismGroup(P));
        AppendTo(out, n, " ", i, " s=", s, " q=", q, " r=", r, " |Aut2|=", b, "\n");
        if b = n then
          c.returns := c.returns + 1;
          AppendTo(out, "ORDER RETURN ", row, " iso=", IsomorphismGroups(Image(IsomorphismPermGroup(AutomorphismGroup(P))), G) <> fail, "\n");
        fi;
      fi;
    fi;
  fi;
  line := ReadLine(stream);
od;
CloseStream(stream);
AppendTo(out, c, "\nDONE\n");
QUIT;
