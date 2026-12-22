SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r4_yes/sym_body.g");
Hs := function(n)
  local res, i, H, Q, c, F;
  res := [];
  for i in [1..NumberSmallGroups(n)] do
    H := SmallGroup(n, i);
    Q := SylowSubgroup(H, 2);
    if not IsNormal(H, Q) then continue; fi;
    c := First(GeneratorsOfGroup(SylowSubgroup(H,3)), x -> Order(x)=3);
    F := FrattiniSubgroup(Q);
    # c must act nontrivially on Q/Phi(Q)
    if ForAll(GeneratorsOfGroup(Q), q -> q^c/q in F) then continue; fi;
    Add(res, i);
  od;
  return res;
end;
for n in [12, 24, 48, 96, 192] do Print(n, " ", Hs(n), "\n"); od;
t:=Runtime();
H := Image(IsomorphismPcGroup(DirectProduct(CyclicGroup(4), AlternatingGroup(4))));
Print(IdGroup(H), "\n");
RunFamily(H, "C4xA4", 64, [1..20], 10^7, 60);
Print("time ", Runtime()-t, "\n");
QUIT;
