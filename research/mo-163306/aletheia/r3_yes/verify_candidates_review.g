SizeScreen([4000,24]);;
root := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/";;
Read(Concatenation(root,"evolve/evaluate.g"));;
safeEvIso := EvIso;;
EvIso := function(A,B)
  if Size(A) > 256 or Size(B) > 256 then
    Error("large exact isomorphism comparison deliberately not entered");
  fi;
  return safeEvIso(A,B);
end;;
Read(Concatenation(root,"aletheia/r3_yes/cand_amalgam_1024_1139.g"));;
P1 := Candidate();;
r := AmFirst;;
Print("MARKED ", [Size(P1), RankPGroup(P1), NilpotencyClassOfGroup(P1),
                   Size(r.D), List([r.M,r.N,P1],G->Size(DerivedSubgroup(G))),
                   List([r.M,r.N],IdGroup)], "\n");
Print("OVERGROUPS abelian=",List(r.G,AbelianInvariants)," c1=",List(r.G,G->Number(G,x->x^2=One(G))),
      " c2=",List(r.G,G->Number(G,x->x^4=One(G))),"\n");
Candidate := function() return P1; end;;
EvMain();;
Read(Concatenation(root,"aletheia/r3_yes/cand_product_512.g"));;
EvMain();;
QUIT;
