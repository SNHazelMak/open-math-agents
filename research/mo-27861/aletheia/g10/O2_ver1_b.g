# O2 verifier check B: brute-force search for Aut-cycles among p-groups satisfying the hypothesis
# (noncyclic, and class<=2 or |Z|=p). Also checks |Aut|>=|P| and the prime-centre equality conclusion,
# and Helleloid 5.1 (Aut nilpotent & P noncyclic => Aut a p-group) on the same groups.
SizeScreen([200,30]);;
Print("GAP ", GAPInfo.Version, "\n");
Hyp := function(g)
  local p;
  p := FactorsInt(Size(g))[1];
  return not IsCyclic(g) and (NilpotencyClassOfGroup(g) <= 2 or Size(Centre(g)) = p);
end;;
edges := [];;
Scan := function(n)
  local p, i, g, A, pc, tested, small, eqs, hel, id;
  p := FactorsInt(n)[1]; tested := 0; small := []; eqs := []; hel := [];
  for i in [1..NrSmallGroups(n)] do
    g := SmallGroup(n,i);
    if IsCyclic(g) then continue; fi;
    A := AutomorphismGroup(g);
    if IsNilpotentGroup(A) and not IsPGroup(A) then Add(hel, i); fi;
    if not Hyp(g) then continue; fi;
    tested := tested + 1;
    if Size(A) < n then Add(small, i); fi;
    if Size(A) = n and IsPGroup(A) then
      pc := Image(IsomorphismPcGroup(A));
      id := IdGroup(pc);
      Add(eqs, [i, id[2], Hyp(pc), AbelianInvariants(Centre(pc)), NilpotencyClassOfGroup(g)]);
      if Hyp(pc) then Add(edges, [[n,i], id]); fi;
      if NilpotencyClassOfGroup(g) >= 3 and IsCyclic(Centre(pc)) then
        Print("  PRIME-CENTRE EQUALITY WITH CYCLIC Z(A): ", [n,i], "\n");
      fi;
    fi;
  od;
  Print("n=", n, " hyp-groups=", tested, " |Aut|<|P|: ", small,
        " Helleloid violations: ", hel, "\n   equality [i, Aut id, Hyp(Aut), Z(Aut), cl(P)]: ", eqs, "\n");
end;;
for n in [4,8,16,32,64,128,9,27,81,243,729,25,125,625,3125,49,343,2401] do
  Scan(n);
od;
# cycles in the functional graph of hypothesis groups
nodes := Set(List(edges, e -> e[1]));;
succ := function(v) local e; for e in edges do if e[1] = v then return e[2]; fi; od; return fail; end;;
cycles := [];;
for v in nodes do
  w := v; seen := [v];
  for k in [1..Length(nodes)+1] do
    w := succ(w);
    if w = fail then break; fi;
    if w = v then AddSet(cycles, Set(seen)); break; fi;
    if w in seen then break; fi;
    Add(seen, w);
  od;
od;
Print("edges among hypothesis groups: ", edges, "\n");
Print("cycles: ", cycles, "\n");
Print("DONE\n");
QUIT;
