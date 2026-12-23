Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# A cyclic central quotient forces commutativity, so nonabelian is
# equivalent to having center index at least four.
checked := 0;;
for n in [1..200] do
  for inputGroup in AllSmallGroups(n, IsAbelian, true) do
    if not IsCyclic(inputGroup) then
      A := AutSucc(inputGroup);
      centerIndex := Index(A, Center(A));
      if IsAbelian(A) or centerIndex < 4 then
        ScreenFail(Concatenation("X = SmallGroup", String(IdGroup(inputGroup)),
            ", |Aut(X)| = ", String(Size(A)), ", center index = ", String(centerIndex)));
      fi;
      checked := checked + 1;
    fi;
  od;
od;
if checked = 0 then ScreenFail("no eligible groups"); fi;
Print("Checked ", checked, " noncyclic abelian groups\n");
ScreenPass();
