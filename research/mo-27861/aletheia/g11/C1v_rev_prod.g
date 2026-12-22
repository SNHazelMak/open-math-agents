# C1v_rev_prod.g : extra product checks Aut(Hol(C_n) x K) = Hol(C_n) x F_{U(n)}(K) (Lemma 5), incl. K=(16,3).
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/C1_lib.g");
OUTF := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g11/C1v_rev_prod.out";
PrintTo(OUTF, "");
Out := function(arg) AppendTo(OUTF, Concatenation(List(arg, String)), "\n"); end;
Hol := function(n)
  local U;
  U := Filtered([1 .. n - 1], u -> Gcd(u, n) = 1);
  return Group(Concatenation([PermList(List([0 .. n - 1], x -> (x + 1) mod n + 1))],
    List(U, u -> PermList(List([0 .. n - 1], x -> (u * x) mod n + 1)))));
end;
PPList := function(G) return SortedList(Flat(List(AbelianInvariants(G), x -> List(Collected(Factors(x)), c -> c[1]^c[2])))); end;
for n in [3, 5, 7] do
  H := Hol(n); inv := PPList(H);
  for id in [[16, 3], [8, 3], [16, 4], [12, 2], [18, 3], [16, 13]] do
    K := SmallGroup(id);
    G := DirectProduct(H, K);
    A := AutomorphismGroup(G);
    A := Image(IsomorphismPcGroup(TwSmall(A)));
    F := TwFMap(TwAutData(K), inv);
    B := Image(IsomorphismPcGroup(TwSmall(DirectProduct(H, TwSmall(F)))));
    Out("n=", n, " T=", inv, " K=", id, " |Aut(HxK)|=", Size(A), " |H x F_T(K)|=", Size(B),
        " iso=", IsomorphismGroups(A, B) <> fail);
  od;
od;
Out("DONE");
QUIT;
