SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Q4 := CyclicGroup(IsPcGroup, 4);;
Qv := ElementaryAbelianGroup(IsPcGroup, 4);;
AssertReview := function(ok, tag)
    if not ok then Error(tag); fi;
end;;
PairCheck := function(orders, lo, hi)
    local n, d, k, i, j, B, B0, dec, gs, ct, decomps, v, q, H, T,
          bad, good, ns, different;
    for n in orders do
        dec := [];
        for d in [2,4,8] do
            if d*d > n then continue; fi;
            k := n/d;
            for i in [1..NrSmallGroups(d)] do for j in [1..NrSmallGroups(k)] do
                AddSet(dec, IdGroup(DirectProduct(SmallGroup(d,i),SmallGroup(k,j)))[2]);
            od; od;
        od;
        ct := 0; decomps := []; bad := 0; good := 0; different := []; ns := 0;
        for j in [lo..Minimum(hi,NrSmallGroups(n))] do
            B := SmallGroup(n,j);
            if IsAbelian(B) then continue; fi;
            gs := MaximalSubgroups(B);
            for B0 in Set(List(GQuotients(B,Qv), Kernel)) do
                if Length(AbelianInvariants(B)) > 1 + Length(AbelianInvariants(B0)) then continue; fi;
                if DerivedSubgroup(B0) = DerivedSubgroup(B) then continue; fi;
                v := Filtered(gs, U -> IsSubset(U,B0));
                AssertReview(Length(v)=3, "wrong number of overgroups");
                if Length(Set(List(v, IdGroup)))<>1 then continue; fi;
                ct := ct+1;
                if j in dec then Add(decomps,j); fi;
                for q in GQuotients(B,Q4) do
                    H := PreImage(q, Subgroup(Q4,[GeneratorsOfGroup(Q4)[1]^2]));
                    T := DirectProduct(B0,SmallGroup(2,1));
                    ns := ns+1;
                    if Size(DerivedSubgroup(H))<>Size(DerivedSubgroup(T)) then
                        bad := bad+1;
                    else
                        good := good+1;
                        if IdGroup(H)=IdGroup(T) then Add(different, [j,IdGroup(B0)]); fi;
                    fi;
                od;
            od;
        od;
        Print("PAIRS ", n, " ids=", [lo,Minimum(hi,NrSmallGroups(n))],
              " total=", ct, " decomposable=",decomps,
              " c2_tests=",ns," c2_derived_reject=",bad," c2_compared=",good,
              " c2_hits=",different,"\n");
    od;
end;;

ShearCheck := function()
    local s, B, A, P, i, j, f, g, h, z, gb, ga, sig,
          C, U, V, R, H, K, counts, code, lift;
    counts := rec(test := 0, shear24 := 0, shear42 := 0, blocked24 := 0, blocked42 := 0);
    for s in [[4,1,2,1],[4,1,4,2],[4,1,8,1],[8,1,2,1],[8,3,4,1],[8,4,4,1],
              [8,4,8,1],[8,4,16,3],[16,3,8,2],[16,3,16,3]] do
        B := SmallGroup(s[1],s[2]); A := SmallGroup(s[3],s[4]);
        P := DirectProduct(B,A);
        i := Embedding(P,1); j := Embedding(P,2);
        gb := GeneratorsOfGroup(B); ga := GeneratorsOfGroup(A);
        for f in GQuotients(P,Q4) do
            g := i*f; h := j*f;
            if Size(Image(g))=1 or Size(Image(h))=1 then continue; fi;
            H := Kernel(f);
            R := Intersection(Image(g),Image(h));
            U := PreImage(g,R); V := PreImage(h,R);
            C := ClosureGroup(Image(i,DerivedSubgroup(U)),Image(j,DerivedSubgroup(V)));
            AssertReview(DerivedSubgroup(H)=C, "wrong mixed derived subgroup");
            AssertReview(Image(Projection(P,1),H)=U and Image(Projection(P,2),H)=V,
                         "wrong mixed projections");
            counts.test := counts.test+1;
            code := [Size(Image(g)),Size(Image(h))];
            if code=[2,4] then
                z := First(Centre(A), w -> Order(w)=2 and not IsOne(Image(h,w)));
                if z=fail then counts.blocked24 := counts.blocked24+1; continue; fi;
                lift := List(gb, function(b)
                    if IsOne(Image(g,b)) then return Image(i,b); fi;
                    return Image(i,b)*Image(j,z);
                end);
                sig := GroupHomomorphismByImages(P,P,Concatenation(List(gb,b->Image(i,b)),List(ga,a->Image(j,a))),
                                                 Concatenation(lift,List(ga,a->Image(j,a))));
                K := ClosureGroup(Image(i,B),Image(j,Kernel(h)));
                counts.shear24 := counts.shear24+1;
            elif code=[4,2] then
                z := First(Centre(B), w -> Order(w)=2 and not IsOne(Image(g,w)));
                if z=fail then counts.blocked42 := counts.blocked42+1; continue; fi;
                lift := List(ga,function(a)
                    if IsOne(Image(h,a)) then return Image(j,a); fi;
                    return Image(i,z)*Image(j,a);
                end);
                sig := GroupHomomorphismByImages(P,P,Concatenation(List(gb,b->Image(i,b)),List(ga,a->Image(j,a))),
                                                 Concatenation(List(gb,b->Image(i,b)),lift));
                K := ClosureGroup(Image(i,Kernel(g)),Image(j,A));
                counts.shear42 := counts.shear42+1;
            else
                continue;
            fi;
            AssertReview(sig<>fail and IsBijective(sig) and Image(sig,K)=H, "central shear failed");
        od;
    od;
    Print("MIXED ",counts,"\n");
end;;
# Set ReviewSlice := [[64], lo, hi] before Read to check an order-64 chunk.
if not IsBound(ReviewSlice) then ReviewSlice := [[8,16,32],1,51]; fi;
PairCheck(ReviewSlice[1],ReviewSlice[2],ReviewSlice[3]);;
ShearCheck();;
QUIT;
