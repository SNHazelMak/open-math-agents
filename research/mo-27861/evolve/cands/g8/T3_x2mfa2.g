# 2^{1+4}_- : F20 is a plain-Aut fixed point of order 640 with stem centre C2. F_2 doubles it, aiming to break the period-1 point.
FA := [2];
N := ExtraspecialGroup(32, "-");
A := AutomorphismGroup(N);
iso := IsomorphismPermGroup(A);
P := Image(iso);
I := Image(iso, InnerAutomorphismsAutomorphismGroup(A));
cls := List(Filtered(ConjugacyClassesSubgroups(P), c -> Size(Representative(c)) = 20), Representative);
cls := Filtered(cls, b -> Size(Intersection(b, I)) = 1 and AbelianInvariants(b) = [4]);
B := Group(List(GeneratorsOfGroup(cls[1]), x -> PreImagesRepresentative(iso, x)));
CAND := SemidirectProduct(B, IdentityMapping(B), N);
