SizeScreen([5000, 20]);
F := FreeGroup("a","b","u");
fa := F.1;; fb := F.2;; fu := F.3;;
sg := function(w) return MappedWord(w, [fa,fb,fu], [fb, (fa*fb)^-1, fu*fa^2]); end;
orb := function(w) return [w, sg(w), sg(sg(w))]; end;
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;
rels := Concatenation(orb(Comm(fa^2, fb)), orb(Comm(fa, fu)^2), orb(fa^8),
  [fu^4*fa^2*fb^2], orb(Comm(fa, fb)^4), [fu^16], orb(fa^2*fb^-2));
Q := F / rels;
ep := EpimorphismPGroup(Q, 2, 4);
P := Image(ep);
Print("a2b2 |P|=", Size(P), " cls=", NilpotencyClassOfGroup(P), " Pab=", AbelianInvariants(P), "\n");
pa := Image(ep, Q.1); pb := Image(ep, Q.2); pu := Image(ep, Q.3);
phi := GroupHomomorphismByImages(P, C4, [pa,pb,pu], [c4^2, One(C4), c4]);
nu := GroupHomomorphismByImages(P, V4, [pa,pb,pu], [v4[1], v4[2], One(V4)]);
if phi <> fail and nu <> fail and Size(Image(phi)) = 4 and Size(Image(nu)) = 4 then
  M := Kernel(phi); N := Kernel(nu);
  Print("Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
        " |M'|=", Size(DerivedSubgroup(M)), " |N'|=", Size(DerivedSubgroup(N)),
        " dM=", Length(AbelianInvariants(M)), " dN=", Length(AbelianInvariants(N)), "\n");
else
  Print("BADQUOT\n");
fi;

# module of cand_1
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O2/cand_1.g");
P1 := Candidate();
Print("cand1 |P|=", Size(P1), " |Z|=", Size(Centre(P1)), " OZ=", Size(Omega(Centre(P1),2,1)), "\n");
# find N = a V4-kernel with d>=4
phi1 := NaturalHomomorphismByNormalSubgroup(P1, FrattiniSubgroup(P1));
V := Image(phi1); pc := Pcgs(V); d := Length(pc);
funcs := Filtered(Tuples([0,1]*Z(2), d), v -> not IsZero(v));
maxsub := [];
for f in funcs do
  kb := NullspaceMat(TransposedMat([f]));
  K := Subgroup(V, List(kb, v -> Product([1..d], t -> pc[t]^IntFFE(v[t]))));
  Add(maxsub, PreImage(phi1, K));
od;
for i1 in [1..Length(funcs)] do
  for i2 in [i1+1..Length(funcs)] do
    i3 := Position(funcs, funcs[i1]+funcs[i2]);
    if i3 = fail or i3 <= i2 then continue; fi;
    N := Intersection(maxsub[i1], maxsub[i2]);
    if Length(AbelianInvariants(N)) < 4 then continue; fi;
    W := Omega(Centre(N), 2, 1);
    R := Omega(Centre(P1), 2, 1);
    Print("N ab=", AbelianInvariants(N), " |W|=", Size(W), " |R|=", Size(R),
          " R<=W ", IsSubset(W, R), " |W cap R|=", Size(Intersection(W, R)), "\n");
    # line action: generators of the three maxsub outside N
    for idx in [i1, i2, i3] do
      g := First(GeneratorsOfGroup(maxsub[idx]), x -> not x in N);
      if g = fail then Print("  no lift\n"); continue; fi;
      moved := Number(GeneratorsOfGroup(W), w -> Comm(w, g) <> One(P1));
      Print("  line ord ", Order(g), " moved gens ", moved, "\n");
    od;
  od;
od;
QUIT;
