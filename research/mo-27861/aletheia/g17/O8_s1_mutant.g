Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Twist the two generator lifts by a cube root of the central generator.
# For W = C3 x C3 the nine choices run through the abelian extension terms.
O8Twists := function(P)
    local Z, q, lifts, C, D, z, t, a, b, K, i, j, H, Q, orders;
    Z := Center(P);
    q := NaturalHomomorphismByNormalSubgroup(P,Z);
    if SortedList(AbelianInvariants(Image(q))) <> [3,3] then
        ScreenFail("unexpected abelianization for 243,28");
    fi;
    lifts := List(MinimalGeneratingSet(Image(q)), x -> PreImagesRepresentative(q,x));
    C := CyclicGroup(3*Size(Z));
    D := DirectProduct(P,C);
    z := Image(Embedding(D,1),First(Z,x -> Order(x)=Size(Z)));
    t := Image(Embedding(D,2),First(C,x -> Order(x)=Size(C)));
    a := Image(Embedding(D,1),lifts[1]);
    b := Image(Embedding(D,1),lifts[2]);
    K := Subgroup(D,[t^3/z]);
    orders := [];
    for i in [0..2] do
        for j in [0..2] do
            H := Subgroup(D,[a*t^i,b*t^j,z,t^3]);
            Q := H/K;
            if Size(Q) <> Size(P) or Size(Center(Q)) <> Size(Z)
               or not IsCyclic(Center(Q)) or IdGroup(Q/Center(Q)) <> [243,28] then
                ScreenFail("bad twist for 243,28");
            fi;
            Add(orders,Size(AutomorphismGroup(Q)));
            if Last(orders)=3^8 then ScreenFail("243,28 C27 twist has |Aut|=3^8"); fi;
        od;
    od;
    Print("243,28 C27 twists: ",Collected(orders),"\n");
end;;

O8Check := function(id,k,expectedR,allowed)
    local G,Z,e,iso,S,M,q,B,omega,rows,maps,good,lhs,D,u,v,chi,N,P,A,orders,
          base,valid,tag;
    tag := Concatenation(String(id)," C",String(k));
    G := SmallGroup(id[1],id[2]);
    Z := CyclicGroup(k);
    e := EpimorphismSchurCover(G);
    iso := IsomorphismPcGroup(Source(e));
    S := Image(iso);
    M := Image(iso,Kernel(e));
    q := NaturalHomomorphismByNormalSubgroup(S,M);
    B := Image(q);
    if IdGroup(B) <> id or not IsSubgroup(Center(S),M)
       or not IsSubgroup(DerivedSubgroup(S),M) then ScreenFail(Concatenation(tag," cover")); fi;

    # Injectivity can be checked on all order-three central elements:
    # each lift must have a nontrivial commutator image on some generator.
    omega := Filtered(Elements(Center(B)),x -> Order(x)=3);
    rows := List(omega,b -> List(GeneratorsOfGroup(S),
              x -> Comm(PreImagesRepresentative(q,b),x)));
    maps := AllHomomorphisms(M,Z);
    good := Filtered(maps,f -> ForAll(rows,r -> ForAny(r,x -> Image(f,x)<>One(Z))));
    lhs := Size(AutomorphismGroup(G))*Size(AutomorphismGroup(Z));
    Print(tag," M=",AbelianInvariants(M)," maps=",Length(maps),
          " R=",Length(good)," Aut product=",lhs,"\n");
    if Length(good) <> expectedR then
        ScreenFail(Concatenation(tag," expected R=",String(expectedR),
                                 " got ",String(Length(good))));
    fi;
    if allowed <> fail and lhs <> 3^8*Length(good) then
        ScreenFail(Concatenation(tag," not a counting equality"));
    fi;

    D := DirectProduct(S,Z);
    u := Embedding(D,1);
    v := Embedding(D,2);
    orders := [];
    base := fail;
    for chi in maps do
        N := Subgroup(D,List(GeneratorsOfGroup(M),x -> Image(u,x)/Image(v,Image(chi,x))));
        P := D/N;
        valid := Size(Center(P))=k;
        if Size(P) <> Size(G)*k or valid <> (chi in good) then
            ScreenFail(Concatenation(tag," commutator criterion disagrees with center"));
        fi;
        if valid then
            if not IsCyclic(Center(P)) or IdGroup(P/Center(P)) <> id then
                ScreenFail(Concatenation(tag," wrong pushout invariants"));
            fi;
            A := Size(AutomorphismGroup(P));
            Add(orders,A);
            if A=3^8 or (allowed<>fail and not A in allowed) then
                ScreenFail(Concatenation(tag," unexpected |Aut|=",String(A)));
            fi;
            if base=fail then base := P; fi;
        fi;
    od;
    Print(tag," pushout |Aut| counts: ",Collected(orders),"\n");
    if id=[243,28] then
        # All good maps differ by a change of generator of the cyclic target.
        if not IsCyclic(M) or not ForAll(good,f -> IsInjective(f)) then
            ScreenFail("243,28 maps do not form the expected unit orbit");
        fi;
        O8Twists(base);
    fi;
end;;

O8Check([729,87],9,11,[3^11,3^12,1062882]);
O8Check([243,26],27,24,[78732,354294,708588]);
O8Check([243,28],27,6,fail);
O8Check([729,178],9,0,fail);
ScreenPass();
