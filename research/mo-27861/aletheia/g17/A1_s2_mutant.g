Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# MUTANT: drops the 'nonconstant' hypothesis (constant periodic orbits included).
MODE := "mutant";;
# Builds the functional graph G -> Aut(G) on isomorphism types (IdGroup) of all groups
# of order <= MAXSTART plus everything reached while orders stay < CAP, then inspects all
# cycles of that graph. A periodic Aut-orbit lying entirely below CAP is exactly such a cycle.
MAXSTART := 127;; CAP := 1024;;
succ := NewDictionary([1,1], true);;
grp := NewDictionary([1,1], true);;
t0 := Runtime();;
Visit := function(id)
  local G, A, aid, cur;
  cur := id;
  while not KnowsDictionary(succ, cur) do
    G := SmallGroup(cur[1], cur[2]);
    A := AutSucc(G);
    if Size(A) >= CAP or not IdGroupsAvailable(Size(A)) then
      AddDictionary(succ, cur, "escape");
      return;
    fi;
    aid := IdGroup(A);
    AddDictionary(succ, cur, aid);
    cur := aid;
  od;
end;;
nodes := [];;
for n in [1..MAXSTART] do
  for k in [1..NumberSmallGroups(n)] do
    Visit([n,k]);
    if Runtime() - t0 > 780000 then ScreenFail("time budget exceeded during graph build"); fi;
  od;
od;
# collect all nodes reached
allnodes := Set(Concatenation(List([1..MAXSTART], n -> List([1..NumberSmallGroups(n)], k -> [n,k]))));;
frontier := ShallowCopy(allnodes);;
while frontier <> [] do
  new := [];
  for x in frontier do
    s := LookupDictionary(succ, x);
    if IsList(s) and not IsString(s) and not s in allnodes then Add(new, s); fi;
  od;
  new := Set(new);
  allnodes := Union(allnodes, new);
  frontier := new;
od;
Print("nodes in graph: ", Length(allnodes), "  time ", Runtime()-t0, " ms\n");
# find cycles
cycles := [];;
for x in allnodes do
  path := [x]; cur := x;
  while true do
    s := LookupDictionary(succ, cur);
    if s = fail or IsString(s) then break; fi;
    if s in path then
      cyc := path{[Position(path, s)..Length(path)]};
      if Minimum(cyc) = x then Add(cycles, cyc); fi;
      break;
    fi;
    Add(path, s); cur := s;
  od;
od;
Print("cycles found (length, members): ", List(cycles, c -> [Length(c), c]), "\n");
# Positive controls: harness must see the complete groups S3=[6,1], D8=[8,3], S4=[24,12]
# as fixed points (constant periodic orbits), and confirm with IsomorphismGroups.
for c in [[6,1],[8,3],[24,12],[1,1]] do
  if not [c] in cycles then ScreenFail(Concatenation("control: fixed point ", String(c), " not detected")); fi;
  G := SmallGroup(c[1], c[2]);
  if IsomorphismGroups(G, AutSucc(G)) = fail then ScreenFail("control: IsomorphismGroups disagrees"); fi;
od;
# Order-2 graph sanity: every group of order 2 has Aut trivial, 1 -> 1.
if LookupDictionary(succ, [2,1]) <> [1,1] then ScreenFail("control: Aut(C2)"); fi;
Is23 := function(id) local G; G := SmallGroup(id[1], id[2]);
  return id[1] = 1 or IsPGroup(G) and PrimePGroup(G) in [2,3]; end;;
# Claim tests (MODE: "claim" restricts to nonconstant orbits).
for c in cycles do
  if MODE = "claim" and Length(c) = 1 then continue; fi;
  for m in c do
    if m[1] < 1024 then
      ScreenFail(Concatenation("periodic orbit ", String(c), " has member of order < 1024"));
    fi;
    if m[1] < 18432 and not Is23(m) then
      ScreenFail(Concatenation("periodic orbit ", String(c), " has member of order < 18432 not a 2- or 3-group"));
    fi;
    if ForAll(c, y -> IsPGroup(SmallGroup(y[1],y[2])) and y[1] mod 2 = 0 or y[1] = 1)
       and m[1] mod 1024 <> 0 then
      ScreenFail(Concatenation("2-group periodic orbit ", String(c), " with order not divisible by 2^10"));
    fi;
  od;
od;
# Direct 2-cycle probe on 2-groups: no 2-group H of order < 1024 (orders 2..256 checked
# through the graph) with Aut(Aut H) = H but Aut H not = H.
for x in allnodes do
  s := LookupDictionary(succ, x);
  if IsList(s) and not IsString(s) and s <> x then
    s2 := LookupDictionary(succ, s);
    if s2 = x and MODE = "claim" then ScreenFail(Concatenation("nonconstant 2-cycle ", String([x,s]))); fi;
  fi;
od;
Print("total time ", Runtime()-t0, " ms\n");
ScreenPass();