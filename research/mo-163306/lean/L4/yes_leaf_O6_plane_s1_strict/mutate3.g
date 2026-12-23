# Cocycle hill-climb on cand_10 (O6Mark11): multiply one relation tail by a central
# element (g12, g13, g12*g13) of the last layer; keep confluent presentations; score with
# TSCheap matches (M vs N, pairwise G_i).  Realises hint (i): central-cocycle changes.
Read("lean/L4/yes_leaf_O6_plane_s1_strict/twist_screen.g");
BaseRels := function()
  local R, i;
  R := [];
  Add(R, [[2,1],[2,8,9,11]]); Add(R, [[3,1],[3,8,11]]);
  Add(R, [[1],[10]]); Add(R, [[2],[8]]); Add(R, [[6],[12]]); Add(R, [[9],[12,13]]); Add(R, [[10],[12,13]]);
  Add(R, [[8,1],[8,12]]); Add(R, [[9,2],[9,13]]); Add(R, [[10,3],[10,12,13]]);
  Add(R, [[4,1],[4,8,10,11]]); Add(R, [[4,2],[4,11]]); Add(R, [[4,3],[4,8]]);
  Add(R, [[5,1],[5,12]]); Add(R, [[5,2],[5,13]]); Add(R, [[4],[5]]);
  Add(R, [[6,4],[6,7]]); Add(R, [[7,4],[7,12]]); Add(R, [[6,5],[6,12]]);
  Add(R, [[11,4],[11,13]]); Add(R, [[11,1],[11,13]]);
  return R;
end;
Build := function(R)
  local a, c, r, w;
  a := GeneratorsOfGroup(FreeGroup(13)); c := SingleCollector(a,2);
  for r in R do
    w := Product(List(r[2], k -> a[k]), One(a[1]));
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w); else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  return c;
end;
Mk := function(R)
  local c, p, g, u, m, n;
  c := Build(R);
  if not IsConfluent(c) then return fail; fi;
  p := GroupByRws(c); g := Pcgs(p);
  if Size(p) <> 8192 then return fail; fi;
  u := g{[6..13]};
  m := Subgroup(p, Concatenation(u,[g[1],g[2]*g[5],g[3]]));
  n := Subgroup(p, Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  if Index(p,m)<>4 or Index(p,n)<>4 or not IsCyclic(p/m) or not IsElementaryAbelian(p/n) then return fail; fi;
  if not (IsNormal(p,m) and IsNormal(p,n)) then return fail; fi;
  return [p,m,n];
end;
Score := function(d)
  local P,M,N,Gs,iM,iN,iG,sMN,sG;
  P:=d[1]; M:=d[2]; N:=d[3];
  Gs := Filtered(MaximalSubgroups(P), G -> IsSubset(G,N));
  iM := TSCheap(M); iN := TSCheap(N); iG := List(Gs, TSCheap);
  sMN := TSMatch(iM,iN);
  sG := TSMatch(iG[1],iG[2]) + TSMatch(iG[1],iG[3]) + TSMatch(iG[2],iG[3]);
  return [3*sMN+sG, sMN, sG, iM[7], iN[7], List(iG, x->x[7]), Size(DerivedSubgroup(M)), Size(DerivedSubgroup(N)), RankPGroup(P)];
end;
Mutants := function(R)
  local out, i, j, k, z, R2, slots, s;
  out := [];
  slots := [];
  for i in [1..11] do Add(slots, [i]); od;
  for i in [1..11] do for j in [i+1..12] do Add(slots, [j,i]); od; od;
  for s in slots do for z in Filtered(TAILS, zz -> Minimum(zz) > s[1]) do
    R2 := StructuralCopy(R);
    k := PositionProperty(R2, r -> r[1] = s);
    if k = fail then
      if Length(s)=1 then Add(R2, [s, z]); else Add(R2, [s, Concatenation([s[1]], z)]); fi;
    else
      R2[k][2] := Concatenation(R2[k][2], z);
    fi;
    Add(out, [s, z, R2]);
  od; od;
  return out;
end;
Climb := function(R, rounds)
  local cur, curS, r, best, bestS, mu, d, sc, t0;
  cur := R; d := Mk(cur); curS := Score(d);
  Print("BASE ", curS, "\n");
  for r in [1..rounds] do
    best := fail; bestS := curS;
    for mu in Mutants(cur) do
      d := Mk(mu[3]);
      if d = fail then continue; fi;
      sc := Score(d);
      if sc[1] >= 59 or sc[2]>=10 then Print("MU ", r, " ", mu[1], " ", mu[2], " ", sc{[1..3]}, " invM/N ", Number(AsList(d[2]),x->Order(x)<=2), "/", Number(AsList(d[3]),x->Order(x)<=2), " G ", List(sc[6], o -> Sum(Filtered(o, p->p[1]<=2), p->p[2])), " M'N' ", sc[7], " ", sc[8], " d ", sc[9], "\n"); fi;
      if sc[1] > bestS[1] or (best = fail and sc[1] = bestS[1] and mu[1] <> [6,3]) then best := mu; bestS := sc; fi;
    od;
    if best = fail then Print("# local max\n"); break; fi;
    cur := best[3]; curS := bestS;
    Print("STEP ", r, " ", best[1], " ", best[2], " -> ", curS{[1..3]}, "\nRELS ", cur, "\n");
  od;
  return cur;
end;
B1 := BaseRels(); Add(B1, [[6,3],[6,12]]);
d1 := Mk(B1); iM := TSCheap(d1[2]); iN := TSCheap(d1[3]);
Print("DIFF ", Filtered([1..11], i -> iM[i]<>iN[i]), "\nM ", iM, "\nN ", iN, "\n");
TAILS := [[7],[8],[9],[10],[11],[12],[13],[12,13]];; Climb(B1, 2);
QUIT;



