# Packet library for H3 (central-character packet switching).
# Polynomials in t are coefficient lists indexed by log2(degree), length PKLEN.
PKLEN := 12;
DegVec := function(X)
  local v, c;
  v := List([1..PKLEN], i -> 0);
  for c in CharacterDegrees(X) do v[LogInt(c[1],2)+1] := v[LogInt(c[1],2)+1] + c[2]; od;
  return v;
end;
# basis of elementary abelian R
EBasis := function(R) return MinimalGeneratingSet(R); end;
# kernel of lambda_v (v in GF(2)^k as 0/1 list) on R with basis rb
KerL := function(R, rb, v)
  local gens, i, j, k;
  k := Length(rb); gens := [];
  for i in [1..k] do
    if v[i] = 0 then Add(gens, rb[i]); fi;
  od;
  j := First([1..k], i -> v[i] = 1);
  for i in [1..k] do
    if v[i] = 1 and i <> j then Add(gens, rb[i]*rb[j]); fi;
  od;
  return Subgroup(R, Concatenation(gens, [One(R)]));
end;
Vecs := k -> Filtered(Tuples([0,1], k), v -> v <> List([1..k], i -> 0));
# packet function: record with zero := F_X(0), pts := list of [v, F_X(lambda_v)]
PacketFn := function(X, R, rb)
  local base, res, v, L;
  base := DegVec(X/R);
  res := rec(zero := base, pts := []);
  for v in Vecs(Length(rb)) do
    L := KerL(R, rb, v);
    Add(res.pts, [v, DegVec(X/L) - base]);
  od;
  return res;
end;
# A = (2F_G - t F_N)/(4 - t), returns fail if not a nonnegative integer polynomial
SwitchA := function(fg, fn)
  local c, a, e;
  c := 2*fg - Concatenation([0], fn{[1..PKLEN-1]});
  a := [];
  for e in [1..PKLEN] do
    if e = 1 then a[e] := c[1]/4; else a[e] := (c[e] + a[e-1])/4; fi;
    if not IsInt(a[e]) or a[e] < 0 then return fail; fi;
  od;
  if a[PKLEN] <> 0 then return fail; fi;
  return a;
end;
# find all sigma in GL(k,2) (as images of the unit vectors) with F2(sigma v) = F1(v) for all v
VecVal := function(pf, v)
  local p; p := First(pf.pts, x -> x[1] = v); return p[2];
end;
AddV := function(a, b) return List([1..Length(a)], i -> (a[i] + b[i]) mod 2); end;
PacketMatches := function(pf1, pf2, k, maxsol)
  local sols, rec1, imgs, cand, i, bt, val1, val2;
  if pf1.zero <> pf2.zero then return []; fi;
  val1 := v -> VecVal(pf1, v); val2 := v -> VecVal(pf2, v);
  sols := [];
  bt := function(imgs)
    local i, e, ok, vs, u, w, j, c;
    i := Length(imgs) + 1;
    if i > k then Add(sols, ShallowCopy(imgs)); return; fi;
    e := List([1..k], j -> 0); e[i] := 1;
    for c in Vecs(k) do
      if Length(sols) >= maxsol then return; fi;
      # c must be outside span of imgs; check all combos sum(S)+e_i
      ok := true;
      for vs in Tuples([0,1], i-1) do
        u := ShallowCopy(e); w := ShallowCopy(c);
        for j in [1..i-1] do if vs[j] = 1 then u[j] := 1; w := AddV(w, imgs[j]); fi; od;
        if ForAll(w, x -> x = 0) or val1(u) <> val2(w) then ok := false; break; fi;
      od;
      if ok then Add(imgs, c); bt(imgs); Remove(imgs); fi;
    od;
  end;
  bt([]);
  return sols;
end;
# packet invariant using R_X = Omega1 Z(X)
IntrinsicPF := function(X)
  local R, rb;
  R := Omega(Centre(X), 2, 1); rb := EBasis(R);
  return [Length(rb), PacketFn(X, R, rb)];
end;
PacketEquiv := function(X, Y)
  local a, b;
  a := IntrinsicPF(X); b := IntrinsicPF(Y);
  if a[1] <> b[1] then return false; fi;
  return Length(PacketMatches(a[2], b[2], a[1], 1)) > 0;
end;
