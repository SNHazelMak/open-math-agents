# cand_1 + g3^2 = g12: exterior involutions [0,0,64], inv(M)=64, inv(N)=192
Cand2Rels := function()
  local R, ch, k;
  R := [];
  Add(R, [[2,1],[2,8,9,11]]); Add(R, [[3,1],[3,8,11]]);
  Add(R, [[1],[10]]); Add(R, [[2],[8]]); Add(R, [[6],[12]]); Add(R, [[9],[12,13]]); Add(R, [[10],[12,13]]);
  Add(R, [[8,1],[8,12]]); Add(R, [[9,2],[9,13]]); Add(R, [[10,3],[10,12,13]]);
  Add(R, [[4,1],[4,8,10,11]]); Add(R, [[4,2],[4,11]]); Add(R, [[4,3],[4,8]]);
  Add(R, [[5,1],[5,12]]); Add(R, [[5,2],[5,13]]); Add(R, [[4],[5]]);
  Add(R, [[6,4],[6,7]]); Add(R, [[7,4],[7,12]]); Add(R, [[6,5],[6,12]]);
  Add(R, [[11,4],[11,13]]); Add(R, [[11,1],[11,13]]); Add(R, [[6,3],[6,12]]);
  for ch in [[[3],[12]]] do k := PositionProperty(R, r -> r[1] = ch[1]); if k = fail then Add(R, ch); else R[k] := ch; fi; od;
  return R;
end;
Candidate := function()
  local a, c, r, w;
  a := GeneratorsOfGroup(FreeGroup(13)); c := SingleCollector(a, 2);
  for r in Cand2Rels() do
    w := Product(List(r[2], k -> a[k]), One(a[1]));
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w); else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  return GroupByRws(c);
end;
