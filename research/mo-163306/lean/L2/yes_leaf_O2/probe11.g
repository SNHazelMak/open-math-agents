SizeScreen([4000, 24]);
F := FreeGroup("a","b","u");
a := F.1;; b := F.2;; u := F.3;;
sigF := GroupHomomorphismByImages(F, F, [a,b,u], [b, (a*b)^-1, u]);
orb := function(w) return [w, Image(sigF, w), Image(sigF, Image(sigF, w))]; end;
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;

rels := Concatenation(orb(a^16), [u^8], orb(u^-1*a*u*a*b^-2));
Q0 := F / rels;
ep := EpimorphismPGroup(Q0, 2, 4);
P := Image(ep);
pa := Image(ep, Q0.1); pb := Image(ep, Q0.2); pu := Image(ep, Q0.3);
sg := GroupHomomorphismByImages(P, P, [pa,pb,pu], [pb, (pa*pb)^-1, pu]);
OZ := Omega(Centre(P), 2, 1);
# pick an orbit of size 8 whose quotient has class(N)>=3 and |N'|>=16
saved := 0;
for z in Filtered(Elements(OZ), x -> x <> One(P)) do
  L := Subgroup(P, [z, Image(sg,z), Image(sg, Image(sg,z))]);
  if Size(L) <> 8 then continue; fi;
  hom := NaturalHomomorphismByNormalSubgroup(P, L);
  QQ := Image(hom);
  if Size(QQ) <> 16384 then continue; fi;
  qa := Image(hom, pa); qb := Image(hom, pb); qu := Image(hom, pu);
  phi := GroupHomomorphismByImages(QQ, C4, [qa,qb,qu], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(QQ, V4, [qa,qb,qu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then continue; fi;
  M := Kernel(phi); N := Kernel(nu);
  if Size(DerivedSubgroup(N)) < 16 or NilpotencyClassOfGroup(N) < 3 then continue; fi;
  if Size(Centralizer(QQ, N)) <> Size(Centre(N)) then
    Print("skip C_P(N)\n"); continue;
  fi;
  saved := saved + 1;
  name := Concatenation("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O2/cand_", String(saved), ".g");
  PrintTo(name, "Candidate:=function() return PcGroupCode(", CodePcGroup(QQ), ",", Size(QQ), "); end;\n");
  Print("saved ", saved, " |N'|=", Size(DerivedSubgroup(N)), " cN=", NilpotencyClassOfGroup(N),
        " Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
        " dP=", Length(AbelianInvariants(QQ)), "\n");
  if saved >= 2 then break; fi;
od;
Print("done saved=", saved, "\n");
QUIT;
