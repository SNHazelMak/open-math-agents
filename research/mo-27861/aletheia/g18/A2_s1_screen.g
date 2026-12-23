Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# Independent screen for claim A2 (lower bounds on members of nonconstant periodic Aut-orbits).
# Strategy: for every group G of small order, iterate G -> Aut G -> Aut Aut G ... (AutSucc) while
# the orders stay below CAP, detect the eventual cycle (isomorphism of a later term with an earlier
# one) and check the claimed bounds against every member of every cycle found.
CONSTANT_ALLOWED := false;  # real claim: only NONCONSTANT periodic orbits are constrained
CAP := 4096;  MAXSTEPS := 10;
MEMO := rec();
KeyOf := function(H) local id; id := SafeId(H); if id = fail then return fail; fi;
  return Concatenation(String(id[1]), "_", String(id[2])); end;
Same := function(A, B)
  local a, b;
  if Size(A) <> Size(B) then return false; fi;
  a := SafeId(A); b := SafeId(B);
  if a <> fail and b <> fail then return a = b; fi;
  return IsomorphismGroups(A, B) <> fail;
end;
# outcome: rec(kind := "escape") or rec(kind := "cycle", members := [ rec(size, ispgroup, prime) ... ])
Describe := function(H) local p;
  p := fail; if Size(H) > 1 and IsPGroup(H) then p := PrimePGroup(H); fi;
  return rec(size := Size(H), prime := p, nilp := IsNilpotentGroup(H), id := SafeId(H)); end;
OrbitOutcome := function(G)
  local seq, H, j, k, out, key, keys;
  seq := [G]; keys := [KeyOf(G)];
  out := fail;
  for k in [1..MAXSTEPS] do
    if keys[Length(keys)] <> fail and IsBound(MEMO.(keys[Length(keys)])) then
      out := MEMO.(keys[Length(keys)]); break; fi;
    H := AutSucc(seq[Length(seq)]);
    if Size(H) > CAP then out := rec(kind := "escape"); break; fi;
    for j in [1..Length(seq)] do
      if Same(seq[j], H) then
        out := rec(kind := "cycle", members := List(seq{[j..Length(seq)]}, Describe));
        break;
      fi;
    od;
    if out <> fail then break; fi;
    Add(seq, H); Add(keys, KeyOf(H));
  od;
  if out = fail then out := rec(kind := "escape"); fi;
  for key in keys do if key <> fail then MEMO.(key) := out; fi; od;
  return out;
end;
CYCLES := [];
CheckCycle := function(out, src)
  local m, per, s;
  per := Length(out.members);
  if not ForAny(CYCLES, c -> c = out.members) then
    Add(CYCLES, out.members);
    Print("cycle found from ", src, ": period ", per, " ids ", List(out.members, m -> m.id), "\n");
  fi;
  if per = 1 and not CONSTANT_ALLOWED then return; fi;
  for m in out.members do
    s := m.size;
    if s < 2048 then ScreenFail(Concatenation("periodic orbit member of order ", String(s), " < 2048 from ", String(src))); fi;
    if s < 18432 and m.prime <> 2 then ScreenFail(Concatenation("member below 18432 not a 2-group, order ", String(s))); fi;
    if m.prime = 2 and s < 2048 then ScreenFail("2-group member below 2048"); fi;
    if m.prime = 3 and s < 19683 then ScreenFail("3-group member below 19683"); fi;
    if m.prime <> fail and m.prime >= 5 and s < m.prime^8 then ScreenFail("p-group member below p^8"); fi;
    if m.prime = fail and m.nilp and s < 157464 then ScreenFail("mixed nilpotent member below 157464"); fi;
    if m.prime = fail and not m.nilp and s < 18432 then ScreenFail("non-nilpotent member below 18432"); fi;
  od;
  if ForAny(out.members, m -> m.prime <> 2) then ScreenFail("periodic nonconstant orbit not consisting of 2-groups"); fi;
end;
# Control: the cycle detector must see known constant orbits (complete groups / Aut-fixed groups).
for pair in [[6,1],[8,3],[24,12],[20,3]] do
  o := OrbitOutcome(SmallGroup(pair));
  if o.kind <> "cycle" then ScreenFail(Concatenation("control: no cycle detected from ", String(pair))); fi;
  if not ForAny(o.members, m -> m.id = pair) then ScreenFail(Concatenation("control: ", String(pair), " not a fixed point")); fi;
od;
# Control: C8 -> C2^2 -> S3 -> S3 reaches the constant orbit {S3} after 2 pre-period steps.
o := OrbitOutcome(CyclicGroup(8));
if o.kind <> "cycle" or List(o.members, m -> m.id) <> [[6,1]] then ScreenFail("control C8 tower"); fi;
CheckCycle(OrbitOutcome(SmallGroup(6,1)), [6,1]);
t0 := Runtime(); nstart := 0; nesc := 0;
ORDERS := Filtered([1..200], n -> n <> 128 and n <> 192);
maxdone := 0;
for n in ORDERS do
  if Runtime() - t0 > 450000 then Print("time guard hit before order ", n, "\n"); break; fi;
  for i in [1..NrSmallGroups(n)] do
    nstart := nstart + 1;
    o := OrbitOutcome(SmallGroup(n, i));
    if o.kind = "cycle" then CheckCycle(o, [n, i]); else nesc := nesc + 1; fi;
  od;
  maxdone := n;
od;
Print("starts ", nstart, " escaped ", nesc, " distinct cycles ", Length(CYCLES), " time ", Runtime() - t0, "\n");
Print("orders completed up to ", maxdone, "\n");
if maxdone < 64 then ScreenFail("coverage too small (orders < 64 not all done)"); fi;
if Length(CYCLES) < 3 then ScreenFail("too few cycles detected; harness not exercising orbits"); fi;
ScreenPass();

