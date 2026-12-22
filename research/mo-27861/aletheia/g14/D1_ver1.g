# Independent D1 cross-checks. Does not read the census or the generator's scripts.
SizeScreen([180,40]);;

CheckTowerBoundary := function()
    local S, G, H, J, mins;
    S := SymmetricGroup(4);
    G := DirectProduct(S, ElementaryAbelianGroup(IsPermGroup,4));
    H := Image(IsomorphismPermGroup(AutomorphismGroup(G)));
    if IdGroup(H) <> IdGroup(DirectProduct(S,S)) then Error("unexpected level 1"); fi;
    J := Image(IsomorphismPermGroup(AutomorphismGroup(H)));
    mins := List(MinimalNormalSubgroups(J),Size);
    Print("S4 x V4: Aut = ", IdGroup(H), " = S4^2, |Aut^2| = ", Size(J), ", minimal normal orders = ", mins, "\n");
    if Size(J) <> 1152 or mins <> [16] then Error("unexpected level 2"); fi;
end;;
CheckTowerBoundary();

# Full permutation image on the dual, including examples where the exponent
# condition is violated and the kernel should be nontrivial.
CheckDual := function(inv,m)
    local A, B, C, gens, tuples, dual, perms, g, f, q, image, index;
    A := AbelianGroup(IsPermGroup,inv);
    gens := GeneratorsOfGroup(A);
    B := AutomorphismGroup(A);
    C := CyclicGroup(m);
    if Product(List(gens,Order)) <> Size(A) then Error("nonstandard generators"); fi;
    tuples := Cartesian(List(gens,x -> Filtered(AsList(C),c -> IsOne(c^Order(x)))));
    dual := List(tuples,t -> GroupHomomorphismByImages(A,C,gens,t));
    perms := [];
    for g in GeneratorsOfGroup(B) do
        q := List(dual,f -> Position(tuples,List(gens,x -> Image(f,Image(g,x)))));
        Add(perms,PermList(q));
    od;
    image := Group(perms,());
    index := Size(B)/Size(image);
    if m >= Exponent(A) and index <> 1 then Error("nonfaithful dual"); fi;
    Print("dual ", inv, " -> C",m," : image ", Size(image), " kernel ",index,"\n");
end;;
for inv in [[2],[2,2],[2,4],[4,4],[2,2,2],[2,4,8],[4,8],[8,8]] do
    CheckDual(inv, Lcm(inv));
    if Lcm(inv) > 2 then CheckDual(inv,2); fi;
od;

# Build F_C2 without SemidirectProduct: act on two disjoint sets N and Z[2].
# On the first set retain the full automorphism; translate only on the second.
AffineSuccessor := function(N,B)
    local pts, V, perms, n, a, t, Y;
    pts := AsList(N);
    n := Length(pts);
    V := Filtered(AsList(Centre(N)),x -> x^2=One(N));
    perms := [];
    for a in GeneratorsOfGroup(B) do
        Add(perms,PermList(Concatenation(List(pts,x -> Position(pts,Image(a,x))),
                                        List(V,x -> n+Position(V,Image(a,x))))));
    od;
    for t in V do
        Add(perms,PermList(Concatenation([1..n],List(V,x -> n+Position(V,x*t)))));
    od;
    Y := Group(perms);
    if Size(Y) <> Length(V)*Size(B) then Error("wrong affine order"); fi;
    return Image(IsomorphismPcGroup(Y));
end;;

# Compute the pointwise kernel by an action on the entire 2-torsion set.
WExp := function(N,B)
    local V, ker;
    V := Filtered(AsList(Centre(N)),x -> x^2=One(N));
    ker := Kernel(ActionHomomorphism(Centre(B),V,function(x,a) return Image(a,x); end));
    return Exponent(ker);
end;;

Audit := function()
    local n,i,N,Z,B,Y,BY,odd,low,cand,good,seen,e;
    seen := 0; odd := []; low := [];
    for n in [1,2,4,8,16,32,64,128] do
        cand := 0; good := [];
        for i in [1..NrSmallGroups(n)] do
            seen := seen+1;
            N := SmallGroup(n,i); Z := Centre(N);
            if Exponent(Z) < 4 or Exponent(Z)=Size(Z) then continue; fi;
            B := AutomorphismGroup(N);
            if 2^LogInt(Size(B),2) <> Size(B) then continue; fi;
            cand := cand+1;
            if WExp(N,B) < Exponent(Z) then continue; fi;
            Add(good,i);
            if n <> 128 or AbelianInvariants(Z) <> [2,4] then Error("unexpected member"); fi;
            Y := AffineSuccessor(N,B);
            if Exponent(Centre(Y)) <> 4 then Error("unexpected exponent"); fi;
            BY := AutomorphismGroup(Y);
            if 2^LogInt(Size(BY),2) <> Size(BY) then
                Add(odd,i);
            else
                e := WExp(Y,BY);
                if e >= 4 then Error("survives ",i); fi;
                Add(low,[i,e]);
            fi;
        od;
        Print(n, ": candidates ",cand,", survivors ",good,"\n");
    od;
    Print("scanned ",seen,"; odd divisor ",odd,"; small W exponent ",low,"\n");
    if Length(odd) <> 4 or Length(low) <> 7 then Error("unexpected breakdown"); fi;
end;;
Audit();
Print("VER1 PASS\n");
QUIT;
