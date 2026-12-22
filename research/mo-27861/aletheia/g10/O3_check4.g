# Sanity checks for the prime-centre lemmas.
# (1) The only order-ratio |G|/|Aut| prime hit at order <=511.
# (2) C_2 is Out-trivial; a nonabelian p-group is not.
# (3) On one gap survivor, Hom(-,C_p) has order p and Z lies in the unique index-p subgroup.
out := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/O3_check4.out";
PrintTo(out, "GAP ", GAPInfo.Version, "\n");

G := SmallGroup(336, 210);
A := AutomorphismGroup(G);
AppendTo(out, "336,210 |Z|=", Size(Centre(G)), " |Aut|=", Size(A),
  " |ZAut|=", Size(Centre(A)), " nilp=", IsNilpotentGroup(G), "\n");

C2 := CyclicGroup(2);
AppendTo(out, "C2 |Aut|=", Size(AutomorphismGroup(C2)), " |Out|=",
  Size(AutomorphismGroup(C2)), "\n");
Q8 := SmallGroup(8, 4);
AQ := AutomorphismGroup(Q8);
AppendTo(out, "Q8 |Aut|=", Size(AQ), " |Inn|=", Size(InnerAutomorphismsAutomorphismGroup(AQ)),
  " |Out|>1=", Size(AQ) > 4, "\n");

H := SmallGroup(384, 569);
z := Centre(H);
p := Size(z);
nq := GQuotients(H, CyclicGroup(p));
N := Kernel(nq[1]);
AppendTo(out, "384,569 p=", p, " nquot=", Length(nq), " Z<=N=", IsSubset(N, z),
  " |ZcapG'|=", Size(Intersection(z, DerivedSubgroup(H))),
  " |Z2/Z|=", Size(Centre(FactorGroup(H, z))), "\n");
QUIT;
