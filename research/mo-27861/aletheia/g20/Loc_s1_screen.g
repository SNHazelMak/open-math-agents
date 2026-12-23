Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();

HasInvolution := function(G)
  return ForAny(Elements(G), x -> Order(x) = 2);
end;

HasElementaryAbelianSubgroup := function(G, p, rank)
  local cc, c, H;
  if Size(G) < p^rank then
    return false;
  fi;
  cc := ConjugacyClassesSubgroups(G);
  for c in cc do
    H := Representative(c);
    if Size(H) = p^rank and IsElementaryAbelian(H) then
      return true;
    fi;
  od;
  return false;
end;

KernelOnFrattiniAndOmega := function(T)
  local p, raw, phi, zed, omega, elems, a, fixesPhi, fixesOmega, x;
  p := PrimePGroup(T);
  raw := AutomorphismGroup(T);
  phi := FrattiniSubgroup(T);
  zed := Center(T);
  omega := Filtered(Elements(zed), x -> x^p = One(T));
  elems := [];
  for a in Elements(raw) do
    fixesPhi := ForAll(GeneratorsOfGroup(T),
                       x -> Image(a, x) * x^-1 in phi);
    fixesOmega := ForAll(omega, x -> Image(a, x) = x);
    if fixesPhi and fixesOmega then
      Add(elems, a);
    fi;
  od;
  return Group(elems);
end;

IsMetacyclicByDefinition := function(G)
  local cc, c, H;
  cc := ConjugacyClassesSubgroups(G);
  for c in cc do
    H := Representative(c);
    if IsCyclic(H) and IsNormal(G, H) and IsCyclic(FactorGroup(G, H)) then
      return true;
    fi;
  od;
  return false;
end;

cases := Concatenation(
  AllSmallGroups(Size, 9),
  AllSmallGroups(Size, 27),
  Filtered(AllSmallGroups(Size, 81), G -> IdGroup(G)[2] <= 14),
  AllSmallGroups(Size, 25),
  Filtered(AllSmallGroups(Size, 125), G -> IdGroup(G)[2] <= 4),
  AllSmallGroups(Size, 49),
  Filtered(AllSmallGroups(Size, 343), G -> IdGroup(G)[2] <= 4)
);

smallKernelCases := 0;
largeKernelCases := 0;

for T in cases do
  id := IdGroup(T);
  p := PrimePGroup(T);
  A := AutSucc(T);
  if not IsomorphismGroups(A, AutSucc(T)) <> fail then
    ScreenFail(Concatenation("AutSucc repeat mismatch ", String(id)));
  fi;
  K := KernelOnFrattiniAndOmega(T);
  noInvolution := not HasInvolution(A);
  hasCP3 := HasElementaryAbelianSubgroup(K, p, 3);

  if not (not noInvolution or hasCP3) then
    ScreenFail(Concatenation("counterexample to implication ", String(id)));
  fi;
  if hasCP3 then
    largeKernelCases := largeKernelCases + 1;
  else
    smallKernelCases := smallKernelCases + 1;
  fi;

  if IsPGroup(A) and IsomorphismGroups(A, T) <> fail then
    if not HasElementaryAbelianSubgroup(T, p, 3) then
      ScreenFail(Concatenation("fixed periodic member lacks C_p^3 ", String(id)));
    fi;
    if IsMetacyclicByDefinition(T) then
      ScreenFail(Concatenation("fixed periodic member is metacyclic ", String(id)));
    fi;
  fi;

  if HasElementaryAbelianSubgroup(T, p, 3) and
     IsMetacyclicByDefinition(T) then
    ScreenFail(Concatenation("metacyclic control with C_p^3 ", String(id)));
  fi;
od;

if smallKernelCases < 10 then
  ScreenFail("too few cases with kernel below C_p^3");
fi;
if largeKernelCases < 5 then
  ScreenFail("too few cases with a C_p^3 kernel subgroup");
fi;

ScreenPass();
