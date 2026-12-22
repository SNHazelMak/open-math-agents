# The other two local cases; and modular groups beyond the small catalogue.
SizeScreen([180,30]);;
Print("GAP ", GAPInfo.Version, "\n");
for n in [4,8,16,32,64,9,27,81,243,25,125,625] do
    p := FactorsInt(n)[1];
    tested := 0; nil := 0; eq := [];
    for i in [1..NrSmallGroups(n)] do
        g := SmallGroup(n,i);
        if IsCyclic(g) or not (IsAbelian(g) or
         (NilpotencyClassOfGroup(g)>2 and Size(Centre(g))=p)) then continue; fi;
        tested := tested+1;
        a := AutomorphismGroup(g);
        if not IsNilpotentGroup(a) then continue; fi;
        nil := nil+1;
        if not IsPGroup(a) or Size(a) mod p<>0 or Size(a)<n then Error([n,i]); fi;
        if Size(a)=n then
            if not IsAbelian(g) and IsCyclic(Centre(a)) then Error([n,i]); fi;
            Add(eq,i);
        fi;
    od;
    Print("n=",n," eligible=",tested," nilAut=",nil," equality IDs=",eq,"\n");
od;
for k in [2..11] do
    xg := CyclicGroup(2^(k+1)); yg := CyclicGroup(2);
    x := GeneratorsOfGroup(xg)[1]; y := GeneratorsOfGroup(yg)[1];
    aut := GroupHomomorphismByImages(xg,xg,[x],[x^(1+2^k)]);
    action := GroupHomomorphismByImages(yg,Group(aut),[y],[aut]);
    g := SemidirectProduct(yg,action,xg);
    a := AutomorphismGroup(g);
    pc := Image(IsomorphismPcGroup(a));
    if Size(pc)<>Size(g) or NilpotencyClassOfGroup(pc)<>2
      or SortedList(AbelianInvariants(Centre(pc))) <> [2,2^(k-1)] then Error(k); fi;
    Print("modular n=",Size(g)," |Aut|=",Size(pc)," Z(Aut)=",AbelianInvariants(Centre(pc)),"\n");
od;
Print("PASS\n");
QUIT;
