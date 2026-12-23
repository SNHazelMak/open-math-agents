# Boundary repairs for Lnd4a (verifier findings 1, 4, 5).
# (1) k=0: the extracted factor p*|V|^{d-1} is too big; the single product is p.
# (2) central p-divisibility does not pass to the successor.
# (3) lap count must be an integer when |N| is not a p-power.
# (4) (H) and (H*) are incomparable.

Q := ElementaryAbelianGroup(4);
P := DirectProduct(Q, CyclicGroup(2));
pi := Projection(P, 1);
K := Kernel(pi);
V := Intersection(K, Center(P));
d := Length(MinimalGeneratingSet(Q));
old := 2 * Size(V)^(d - 1);
newb := 2;
Print("k0 C2^3->C2^2 |N|=", Size(K), " |V|=", Size(V), " d=", d,
      " old=", old, " corrected=", newb, "\n");
if Size(K) <> 2 or Size(V) <> 2 or d <> 2 or old <= Size(K) or newb > Size(K) then
  Error("k0 product");
fi;

Q := ElementaryAbelianGroup(9);
P := DirectProduct(Q, CyclicGroup(3));
pi := Projection(P, 1);
K := Kernel(pi);
A := AutomorphismGroup(P);
gens := GeneratorsOfGroup(P);
R := Filtered(Elements(A), a -> ForAll(gens, x -> Image(pi, Image(a, x)) = Image(pi, x)));
t := Group(R);
Print("prop C3^3->C3^2 |V0|=", Size(K), " |R|=", Size(t), " |Z(R)|=", Size(Center(t)), "\n");
if Size(K) <> 3 or Size(t) <> 18 or Size(Center(t)) <> 1 then
  Error("propagation");
fi;
# Q abelian => T = Q x R, so ker rho cap Z(T) = Z(R) = 1, hence V1 = 1.

P := DirectProduct(ElementaryAbelianGroup(4), CyclicGroup(6));
pi := Projection(P, 1);
n := Size(Kernel(pi));
p := 2;
m := 0;
while p^(m + 1) <= n do m := m + 1; od;
Print("nonint |N|=", n, " floor(log2 |N|)=", m, " p^(m+1)=", p^(m + 1),
      " p^(|N|+1)=", p^(n + 1), "\n");
if n <> 6 or m <> 2 or p^(m + 1) <= n or p^(n + 1) <= n then
  Error("lap count");
fi;

D8 := DihedralGroup(8);
D16 := DihedralGroup(16);
cen := Center(D16);
fq := FactorGroup(D16, cen);
comps := Filtered(AllSubgroups(D16), H -> Size(H) = 8 and Size(Intersection(H, cen)) = 1);
idx2 := Filtered(MaximalSubgroups(D16), H -> Index(D16, H) = 2);
Print("id D8 order ", Size(D8), " Id ", IdGroup(D8), "\n");
Print("D16/cen Id ", IdGroup(fq), " |cen|=", Size(cen), " complements ", Length(comps),
      " index2 ", Length(idx2), " all contain cen ", ForAll(idx2, H -> IsSubset(H, cen)), "\n");
if IdGroup(D8) <> [8, 3] or IdGroup(fq) <> [8, 3] or Size(cen) <> 2
   or Length(comps) <> 0 or not ForAll(idx2, H -> IsSubset(H, cen)) then
  Error("H versus H*");
fi;

Print("REV BOUNDARY PASS\n");
QUIT;
