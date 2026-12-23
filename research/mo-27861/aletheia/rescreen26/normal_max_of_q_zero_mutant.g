Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# A largest commuting set of elements of order p is precisely a maximum
# with its identity removed. Enumerate maximal cliques by pivoting.
CheckNormalMax := function(G, p, id)
  local elts, vertices, adj, largest, cliques, visit, a, q, normal, c, M, N;
  elts := Filtered(Elements(G), x -> Order(x) = p);
  vertices := [1..Length(elts)];
  adj := List(vertices, i -> Filtered(vertices,
    j -> i <> j and elts[i]*elts[j] = elts[j]*elts[i]));
  largest := 0;
  cliques := [];
  visit := function(chosen, possible, excluded)
    local pivot, v;
    if Length(chosen) + Length(possible) < largest then return; fi;
    if IsEmpty(possible) then
      if IsEmpty(excluded) then
        if Length(chosen) > largest then
          largest := Length(chosen);
          cliques := [];
        fi;
        Add(cliques, chosen);
      fi;
      return;
    fi;
    pivot := possible[1];
    for v in Difference(possible, adj[pivot]) do
      visit(Concatenation(chosen, [v]), Intersection(possible, adj[v]),
            Intersection(excluded, adj[v]));
      RemoveSet(possible, v);
      AddSet(excluded, v);
    od;
  end;
  visit([], ShallowCopy(vertices), []);
  a := LogInt(largest + 1, p);
  q := infinity;
  normal := 0;
  for c in cliques do
    M := Subgroup(G, elts{c});
    if Size(M) <> largest + 1 or Size(M) <> p^a or not IsElementaryAbelian(M) then
      ScreenFail(Concatenation("invalid maximum: ", String(id)));
    fi;
    N := NormalClosure(G, M);
    q := Minimum(q, LogInt(Size(DerivedSubgroup(N)), p));
    if IsNormal(G, M) then normal := normal + 1; fi;
  od;
  if IsEmpty(cliques) then ScreenFail("no maximum found"); fi;
  if q = 0 and normal < Length(cliques) then
    ScreenFail(Concatenation("SmallGroup", String(id), " [p,a,q,normal,total]=",
                             String([p,a,q,normal,Length(cliques)])));
  fi;
  return [q, normal, Length(cliques)];
end;;

RunNormalMax := function()
  local spec, p, k, n, i, data, tested, zero, mixed;
  tested := 0;
  zero := 0;
  mixed := 0;
  for spec in [[2,7],[3,5]] do
    p := spec[1];
    for k in [0..spec[2]] do
      n := p^k;
      for i in [1..NumberSmallGroups(n)] do
        data := CheckNormalMax(SmallGroup(n,i), p, [n,i]);
        tested := tested + 1;
        if data[1] = 0 then
          zero := zero + 1;
          if data[2] < data[3] then mixed := mixed + 1; fi;
        fi;
      od;
      Print("order ", n, " cumulative [tested,q=0,mixed]=", [tested,zero,mixed], "\n");
    od;
  od;
  if zero = 0 or zero = tested or mixed = 0 then ScreenFail("insufficient coverage"); fi;
end;;

RunNormalMax();
ScreenPass();
