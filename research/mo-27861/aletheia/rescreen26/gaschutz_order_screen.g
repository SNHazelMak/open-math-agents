Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

CheckGaschutzOrder := function(p, maxExponent)
  local n, order, id, G, A, checked, zsize;
  checked := 0;
  for n in [3..maxExponent] do
    order := p ^ n;
    for id in [1..NumberSmallGroups(order)] do
      G := SmallGroup(order, id);
      if not IsAbelian(G) then
        zsize := Size(Center(G));
        if zsize <= p then
          if IsomorphismGroups(G, SmallGroup(order, id)) = fail then
            ScreenFail(Concatenation("SmallGroup lookup mismatch at ", String(order), ":", String(id)));
          fi;
          if IdGroup(G) <> [order, id] then
            ScreenFail(Concatenation("IdGroup mismatch at ", String(order), ":", String(id)));
          fi;
          A := AutSucc(G);
          if Size(A) < order then
            ScreenFail(Concatenation("p=", String(p), " G=[",
              String(order), ",", String(id), "] |Z|=", String(zsize),
              " |G|=", String(order), " |Aut|=", String(Size(A))));
          fi;
          checked := checked + 1;
        fi;
      fi;
    od;
  od;
  Print("SCREEN RANGE p=", p, " checked=", checked, "\n");
  return checked;
end;

if CheckGaschutzOrder(2, 7) = 0 then ScreenFail("no nonabelian 2-groups checked"); fi;
if CheckGaschutzOrder(3, 6) = 0 then ScreenFail("no nonabelian 3-groups checked"); fi;
if CheckGaschutzOrder(5, 5) = 0 then ScreenFail("no nonabelian 5-groups checked"); fi;
ScreenPass();
