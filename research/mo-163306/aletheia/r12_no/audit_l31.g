SizeScreen([4000,24]);;
# Lift the regular F2-action on Y/Phi(Y) to Aut(Y), Y = C4^2 x C2^2.
# Compare image orders of eta = sigma - 1. Also record Prop 33 type facts.

Y := AbelianGroup(IsPcGroup, [4,4,2,2]);
g := GeneratorsOfGroup(Y);
t := g[1]; u := g[2]; e := g[3]; f := g[4];
Print("orders ", List(g, Order), " |Y| ", Size(Y), "\n");
Fr := FrattiniSubgroup(Y);
ph := AsList(Fr);
Print("Fr size ", Size(Fr), " inv ", AbelianInvariants(Fr), "\n");

TryLift := function(imgs)
  local hom;
  hom := GroupHomomorphismByImages(Y, Y, g, imgs);
  if hom = fail or not IsBijective(hom) or Order(hom) <> 2 then
    return fail;
  fi;
  return hom;
end;

EtaSize := function(hom)
  return Size(Subgroup(Y, List(AsList(Y), x -> x^-1 * Image(hom, x))));
end;

Lifts := function(base)
  local out, a, b, c, d, hom;
  out := [];
  for a in ph do
    for b in ph do
      for c in ph do
        for d in ph do
          hom := TryLift([base[1]*a, base[2]*b, base[3]*c, base[4]*d]);
          if hom <> fail then
            Add(out, hom);
          fi;
        od;
      od;
    od;
  od;
  return out;
end;

# sigma_x: t->t*u, u->u, e->e, f->f*e   (delta: t->u=a, f->e=h)
# sigma_y: t->t*f, u->u*e, e->e, f->f   (delta: t->f=b, u->e=h)
Print("lifting\n");
Lx := Lifts([t*u, u, e, f*e]);
Ly := Lifts([t*f, u*e, e, f]);
Print("|Lx| ", Length(Lx), " |Ly| ", Length(Ly), "\n");
Print("eta Lx ", Collected(List(Lx, EtaSize)), "\n");
Print("eta Ly ", Collected(List(Ly, EtaSize)), "\n");

pairs := 0;
eq := 0;
uneq := 0;
examples := [];
for x in Lx do
  for y in Ly do
    if x*y <> y*x then continue; fi;
    z := x*y;
    if Order(z) <> 2 then continue; fi;
    pairs := pairs + 1;
    sx := EtaSize(x);
    sy := EtaSize(y);
    sz := EtaSize(z);
    if sx = sy and sy = sz then
      eq := eq + 1;
    else
      uneq := uneq + 1;
    fi;
    if Length(examples) < 8 then
      Add(examples, [sx, sy, sz]);
    fi;
  od;
od;
Print("commuting regular lifts ", pairs, " equal ", eq, " unequal ", uneq, "\n");
Print("examples ", examples, "\n");

Print("---- rank-two noncyclic Phi, order 16 ----\n");
for id in [1..NrSmallGroups(16)] do
  G := SmallGroup(16, id);
  if Length(MinimalGeneratingSet(G)) <> 2 then continue; fi;
  if IsCyclic(FrattiniSubgroup(G)) then continue; fi;
  Print(id, " ", StructureDescription(G), " Phi ", StructureDescription(FrattiniSubgroup(G)),
        " abelian ", IsAbelian(G), "\n");
od;

G := SmallGroup(16, 2);
Print("SG(16,2) ", StructureDescription(G), "\n");
for N in NormalSubgroups(G) do
  if Size(N) = 2 then
    Print("  quot ", StructureDescription(G/N), "\n");
  fi;
od;

# Elementary quotients of order >= 8 of 2-generator groups of order 16 and 32.
bad := 0;
tot := 0;
for ord in [16, 32] do
  for id in [1..NrSmallGroups(ord)] do
    G := SmallGroup(ord, id);
    if Length(MinimalGeneratingSet(G)) > 2 then continue; fi;
    for N in NormalSubgroups(G) do
      if Size(G/N) < 8 then continue; fi;
      tot := tot + 1;
      if IsElementaryAbelian(G/N) then bad := bad + 1; fi;
    od;
  od;
od;
Print("elementary quotients order>=8 : ", bad, " / ", tot, "\n");
Print("AUDIT_L31 DONE\n");
QUIT;
