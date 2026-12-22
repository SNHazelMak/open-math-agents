# C1_check1c.g : the n = 35 cases of (b) only (run separately because K = (16,3) is slow in C1_check1b.g).
#  Original header: verification of the lemmas behind claim C1 (twisted-cycle reduction).
#  (a) Hol(C_n), n odd squarefree with p_i not dividing p_j - 1, is complete with abelianisation U(n).
#  (b) Aut(Hol(C_n) x K) = Hol(C_n) x F_T(K), T = U(n) (BCM + Hol complete), checked by IsomorphismGroups.
#  (c) C1_lib.g TwFMap agrees with the pipeline's FAMap (evolve/tower.g) on samples.
#  (d) Dirichlet realisation: primes p_j with gcd(p_j - 1, E) = t_j, pairwise p_i !| p_j - 1, and the
#      resulting Hol(C_n) has abelianisation (tensor Z/E) equal to the requested T.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/C1_lib.g");
OUTF := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/C1_check1c_out.txt";
PrintTo(OUTF, "");
Out := function(arg) AppendTo(OUTF, Concatenation(List(arg, String)), "\n"); end;

Hol := function(n)
  local U;
  U := Filtered([1 .. n - 1], u -> Gcd(u, n) = 1);
  return Group(Concatenation([PermList(List([0 .. n - 1], x -> (x + 1) mod n + 1))],
    List(U, u -> PermList(List([0 .. n - 1], x -> (u * x) mod n + 1)))));
end;

CondOK := function(n)
  local ps;
  ps := Set(Factors(n));
  return ForAll(ps, p -> ForAll(ps, q -> p = q or (q - 1) mod p <> 0));
end;

# (b, continued) remaining cases of (b), most expensive last
Out("(b) Aut(Hol(C_n) x K) vs Hol(C_n) x F_T(K) -- remaining cases");
PPInv := function(G) return Collected(Flat(List(AbelianInvariants(G), x -> List(Collected(Factors(x)), c -> c[1]^c[2])))); end;
PPList := function(G) return Flat(List(PPInv(G), c -> ListWithIdenticalEntries(c[2], c[1]))); end;
for c in [[35, [4, 1]], [35, [6, 2]], [35, [8, 3]]] do
  n := c[1]; id := c[2];
  H := Hol(n);
  inv := PPList(H);
  K := SmallGroup(id);
  G := DirectProduct(H, K);
  A := TwSmall(AutomorphismGroup(G));
  F := TwFMap(TwAutData(K), inv);
  B := TwSmall(DirectProduct(H, TwSmall(F)));
  Out("n=", n, " T=", inv, " K=", id, " |Aut(HxK)|=", Size(A), " |H x F_T(K)|=", Size(B),
      " iso=", IsomorphismGroups(A, B) <> fail);
od;
Out("DONE");
QUIT;