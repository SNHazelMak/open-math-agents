SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("../pk.g");;
Read("../../../../lean/L3/yes_leaf_O6/cand_10.g");;

vadd := function(a, b) return List([1..Length(a)], i -> (a[i] + b[i]) mod 2); end;
vsub := function(a, b) return List([1..Length(a)], i -> (a[i] - b[i]) mod 2); end;
classes := function(X)
  return ConjugacyClasses(X);
end;
ci := function(cs, g)
  return PositionProperty(cs, C -> g in C);
end;
deghist := function(chs)
  local h, q;
  h := List([1..12], i -> 0);
  for q in chs do h[LogInt(q[1], 2) + 1] := h[LogInt(q[1], 2) + 1] + 1; od;
  return h;
end;
lam := function(R, rb, v, r)
  if r in KerL(R, rb, v) then return 1; else return -1; fi;
end;
above := function(X, R, rb, v)
  local ix, cs, rs;
  ix := Irr(X); cs := ConjugacyClasses(X);
  rs := AsList(R);
  return Filtered(ix, q ->
    ForAll(rs, r -> q[ci(cs, r)] = q[1] * lam(R, rb, v, r)));
end;
invariantchars := function(X, x, R, rb, v)
  local ix, cs, reps, vals, q, got;
  ix := Irr(X); cs := ConjugacyClasses(X); reps := List(cs, Representative);
  got := [];
  for q in above(X, R, rb, v) do
    vals := List(reps, g -> q[ci(cs, g^x)]);
    if First(ix, p -> List(p) = vals) = q then Add(got, q); fi;
  od;
  return got;
end;
polyshift := function(f)
  local h, i;
  h := List([1..Length(f)], i -> 0);
  for i in [2..Length(h)] do h[i] := f[i-1]; od;
  return h;
end;
multiset := function(a)
  local b;
  b := ShallowCopy(a); Sort(b); return b;
end;

da := O6Mark11();;
P := da[1];; M := da[2];; N := da[3];;
G := List(da[4], x -> ClosureGroup(N, x));;
R := Omega(Centre(P), 2, 1);; W := Omega(Centre(N), 2, 1);;
rb := EBasis(R);; w := First(AsList(W), z -> not z in R);;
z := List(da[4], x -> Comm(w, x));;
fails := 0;;

if not (R = Subgroup(R, z) and ForAll(z, q -> q <> One(P))) then
  Print("FAIL L0 plane\n"); fails := fails + 1;
fi;
for i in [1..3] do
  if ForAny(AsList(N){[1..Minimum(20, Size(N))]}, n -> Comm(w, n * da[4][i]) <> z[i]) then
    Print("FAIL L0 lift ", i, "\n"); fails := fails + 1;
  fi;
od;
if not (ForAll(G, X -> Omega(Centre(X), 2, 1) = R)) then
  Print("FAIL L3 characteristic R\n"); fails := fails + 1;
fi;

for v in Vecs(Length(rb)) do
  fn := deghist(above(N, R, rb, v));
  for i in [1..3] do
    fg := deghist(above(G[i], R, rb, v));
    aa := deghist(invariantchars(N, da[4][i], R, rb, v));
    rhs := polyshift(fn) + 4 * aa - polyshift(aa);
    if 2 * fg <> rhs then
      Print("FAIL L1 v=", v, " i=", i, "\n"); fails := fails + 1;
    fi;
    if lam(R, rb, v, z[i]) = -1 and ForAny(aa, a -> a <> 0) then
      Print("FAIL L2 v=", v, " i=", i, "\n"); fails := fails + 1;
    fi;
  od;
od;

for i in [1..3] do
  cs := classes(N);
  cx := List(AsList(R), function(r)
    return Number(cs, function(C)
      return ci(cs, Representative(C)^da[4][i]) =
             ci(cs, r * Representative(C));
    end);
  end);
  for v in Vecs(Length(rb)) do
    lhs := Sum([1..Length(AsList(R))], function(j)
      return lam(R, rb, v, AsList(R)[j]) * cx[j];
    end) / Size(R);
    rhs := Length(invariantchars(N, da[4][i], R, rb, v));
    if lhs <> rhs then
      Print("FAIL L5 i=", i, " v=", v, " lhs=", lhs, " rhs=", rhs, "\n"); fails := fails + 1;
    fi;
  od;
  if cx <> List(cx, function(q) return cx[1]; end) and
     ForAll(Vecs(Length(rb)), function(v)
       return Length(invariantchars(N, da[4][i], R, rb, v)) = 0;
     end) then
    Print("FAIL L5 no-switch criterion i=", i, "\n"); fails := fails + 1;
  fi;
od;

combos := Tuples([0..2], 6);;
for q in combos do
  b := q{[1..3]};; c := q{[4..6]};;
  m1 := multiset([b[2], b[3], c[1]]);;
  m2 := multiset([b[1], b[3], c[2]]);;
  m3 := multiset([b[1], b[2], c[3]]);;
  if m1 = m2 and m2 = m3 then
    if not ((c = b) or (b[1] = b[2] and b[2] = b[3] and
                         c[1] = c[2] and c[2] = c[3])) then
      Print("FAIL L4 abstract ", q, "\n"); fails := fails + 1;
    fi;
  fi;
od;

pfN := PacketFn(N, R, rb);; pfG := List(G, X -> PacketFn(X, R, rb));;
for i in [1..3] do
  lamrow := First([1..3], j -> z[i] in KerL(R, rb, pfN.pts[j][1]));
  b := polyshift(pfN.pts[lamrow][2]);
  c := 2 * pfG[i].pts[lamrow][2];
  if b <> c then Print("cand switched i=", i, "\n"); fi;
od;

Print("REFEREE fail count=", fails, "\n");
QUIT;
