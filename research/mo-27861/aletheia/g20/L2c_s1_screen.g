Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

L2cCheckRow := function(factors, count, order, predicted)
  local base, aut, iso, pc, classes, gens, candidates, cls, action, norm,
        bound, pair, complement, hom, group, actual, best, tested;
  base := AbelianGroup(IsPcGroup, factors);
  aut := AutomorphismGroup(base);
  iso := IsomorphismPcGroup(aut);
  pc := Image(iso);
  # A generator of C2 may map to the identity as well as to an involution.
  classes := Filtered(ConjugacyClasses(pc), c -> Order(Representative(c)) <= 2);
  if Length(classes) <> count or 2 * Size(base) <> order then
    ScreenFail(Concatenation("wrong class count or order for ", String(factors)));
  fi;

  gens := GeneratorsOfGroup(base);
  candidates := [];
  for cls in classes do
    action := PreImagesRepresentative(iso, Representative(cls));
    # Every commuting base automorphism extends by t -> x*t for any
    # x with x*action(x)=1. These extensions are all distinct.
    norm := GroupHomomorphismByImages(base, base, gens,
                                      List(gens, g -> g * Image(action, g)));
    bound := Size(Kernel(norm)) * Size(pc) / Size(cls);
    Add(candidates, [bound, action]);
  od;
  Sort(candidates, function(x, y) return x[1] < y[1]; end);

  complement := CyclicGroup(IsPcGroup, 2);
  best := infinity;
  tested := 0;
  for pair in candidates do
    # Skip only when the bound exceeds an already measured automorphism
    # order, not the prediction. Test every possible tie as well.
    if pair[1] > best then break; fi;
    hom := GroupHomomorphismByImages(complement, aut,
                                     GeneratorsOfGroup(complement), [pair[2]]);
    group := SemidirectProduct(complement, hom, base);
    group := Image(IsomorphismPcGroup(group));
    actual := Size(AutSucc(group));
    if Size(group) <> order or actual <= Size(group) or actual mod pair[1] <> 0 then
      ScreenFail(Concatenation("order or stabilizer check for ", String(factors)));
    fi;
    best := Minimum(best, actual);
    tested := tested + 1;
  od;
  Print(factors, ": classes=", Length(classes), ", direct tests=", tested,
        ", order=", 2 * Size(base), ", minimum=", best, "\n");
  if best <> predicted then
    ScreenFail(Concatenation("minimum for ", String(factors), " expected ",
                             String(predicted), " got ", String(best)));
  fi;
end;;

L2cCheckRow([128,4,2], 60, 2048, 16384);
L2cCheckRow([256,4,2], 60, 4096, 32768);
L2cCheckRow([64,8,2], 100, 2048, 32768);
L2cCheckRow([128,8,2], 100, 4096, 65536);
L2cCheckRow([128,4,4], 72, 4096, 65536);
ScreenPass();
