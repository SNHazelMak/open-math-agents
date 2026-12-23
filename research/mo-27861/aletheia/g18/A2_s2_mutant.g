Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# A2 screen (independent). MODE "real": bounds apply only to NONCONSTANT periodic orbits.
# Search: follow Aut-chains from every group of small order while orders stay < CAP,
# detect every periodic orbit reached (fixed points and longer cycles), and test the
# claimed member bounds on each orbit to which the claim applies.
MODE := "mutant";;  # MUTANT: "nonconstant" hypothesis dropped -- bounds asserted for EVERY periodic Aut-orbit
CAP := 2048;;          # any periodic orbit with a member of order < 2048 contradicts A2
MAXSTEP := 12;;
ORDERS := Filtered([1..200], n -> not n in [128, 160, 192]);;

KeyOf := function(G)
  local id;
  id := SafeId(G);
  if id = fail then return fail; fi;
  return id;
end;;

fate := NewDictionary([1,1], true);;   # id -> true once processed
cycles := [];;
nostep := 0;;

SameIso := function(A, B)
  local ka, kb;
  if Size(A) <> Size(B) then return false; fi;
  ka := KeyOf(A); kb := KeyOf(B);
  if ka <> fail and kb <> fail then return ka = kb; fi;
  return IsomorphismGroups(A, B) <> fail;
end;;

RunChain := function(G)
  local chain, cur, A, j, k, step, found;
  chain := [G];
  cur := G;
  for step in [1..MAXSTEP] do
    A := AutSucc(cur);
    if Size(A) >= CAP then break; fi;
    found := 0;
    for j in [1..Length(chain)] do
      if SameIso(chain[j], A) then found := j; break; fi;
    od;
    if found > 0 then
      Add(cycles, chain{[found..Length(chain)]});
      break;
    fi;
    k := KeyOf(A);
    if k <> fail and KnowsDictionary(fate, k) then break; fi;
    Add(chain, A);
    cur := A;
    if step = MAXSTEP then nostep := nostep + 1; fi;
  od;
  for cur in chain do
    k := KeyOf(cur);
    if k <> fail then AddDictionary(fate, k, true); fi;
  od;
end;;

for n in ORDERS do
  for i in [1..NrSmallGroups(n)] do
    if KnowsDictionary(fate, [n, i]) then continue; fi;
    RunChain(SmallGroup(n, i));
  od;
od;
# Extra starts: non-solvable / larger seeds whose towers stay below 2048.
for G in [SymmetricGroup(5), AlternatingGroup(5), SymmetricGroup(6), PSL(2,7),
          AlternatingGroup(6), PGL(2,7), PSL(2,8), PSL(2,11), SymmetricGroup(4),
          DirectProduct(SymmetricGroup(3), SymmetricGroup(3)),
          DirectProduct(DihedralGroup(8), SymmetricGroup(3)),
          DirectProduct(SymmetricGroup(4), CyclicGroup(2))] do
  if Size(G) < CAP then
    if KeyOf(G) = fail or not KnowsDictionary(fate, KeyOf(G)) then RunChain(G); fi;
  fi;
od;
Print("periodic orbits found: ", Length(cycles), "\n");
Print("orbit lengths: ", Collected(List(cycles, Length)), "\n");
Print("orbits: ", List(cycles, c -> List(c, KeyOf)), "\n");

# Harness sanity: the search must detect the known constant orbits (complete groups),
# otherwise it cannot be trusted to detect longer cycles either.
fixedIds := List(Filtered(cycles, c -> Length(c) = 1), c -> KeyOf(c[1]));;
for id in [[1,1], [6,1], [8,3], [20,3], [24,12]] do
  if not id in fixedIds then ScreenFail(Concatenation("harness missed fixed point ", String(id))); fi;
od;

# Independent check that each detected cycle really is an Aut-cycle.
for c in cycles do
  for j in [1..Length(c)] do
    if not SameIso(AutSucc(c[j]), c[(j mod Length(c)) + 1]) then
      ScreenFail("harness produced a non-cycle");
    fi;
  od;
  for j in [1..Length(c)] do for k in [j+1..Length(c)] do
    if SameIso(c[j], c[k]) then ScreenFail("harness cycle not minimal"); fi;
  od; od;
od;

CheckMember := function(M, orbit)
  local n, p, Z;
  n := Size(M);
  if n < 2048 then return Concatenation("member of order ", String(n), " < 2048"); fi;
  if IsPGroup(M) then
    p := PrimePGroup(M);
    if p = 2 and n < 2048 then return "2-group < 2048"; fi;
    if p = 3 and n < 19683 then return "3-group < 19683"; fi;
    if p >= 5 and n < p^8 then return "p-group < p^8"; fi;
    Z := Centre(M);
    if IsElementaryAbelian(Z) and ForAll(orbit, IsPGroup) and n < p^11 then
      return "elem-ab centre p-group < p^11";
    fi;
  elif IsNilpotentGroup(M) then
    if n < 157464 then return "nilpotent non-p < 157464"; fi;
  else
    if n < 18432 then return "non-nilpotent < 18432"; fi;
  fi;
  if n < 18432 and not ForAll(orbit, o -> IsPGroup(o) and (Size(o) = 1 or PrimePGroup(o) = 2)) then
    return "order < 18432 but orbit not all 2-groups";
  fi;
  return true;
end;;

for c in cycles do
  if MODE = "real" and Length(c) = 1 then continue; fi;   # claim covers nonconstant orbits only
  for M in c do
    r := CheckMember(M, c);
    if r <> true then
      ScreenFail(Concatenation("orbit ", String(List(c, KeyOf)), ": ", r));
    fi;
  od;
od;
Print("chains truncated at MAXSTEP: ", nostep, "\n");
ScreenPass();
