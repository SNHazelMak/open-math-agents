# GAP 4.16.1. Test the class-two equality criterion and the successor.
SizeScreen([180, 30]);;
Print("GAP ", GAPInfo.Version, "\n");
CheckClassTwo := function(n)
    local i, g, a, z, tested, nc, eq, cl, pc, b;
    tested := 0; nc := 0; eq := [];
    for i in [1..NrSmallGroups(n)] do
        g := SmallGroup(n,i);
        if NilpotencyClassOfGroup(g) <> 2 then continue; fi;
        tested := tested + 1;
        z := Centre(g);
        if not IsCyclic(z) then nc := nc+1; fi;
        a := AutomorphismGroup(g);
        if Size(a) < n then Error("order drop ", [n,i]); fi;
        if Size(a) = n then
            if not IsCyclic(z) or not IsPowerOfTwo(n) or Index(g,z) <> 4 or Exponent(g) <> n/2 then
                Error("unexpected equality ", [n,i]);
            fi;
            pc := Image(IsomorphismPcGroup(a));
            cl := NilpotencyClassOfGroup(pc);
            b := Size(AutomorphismGroup(pc));
            if n=8 then
                if IdGroup(pc) <> [8,3] then Error("D8"); fi;
            elif IsCyclic(Centre(pc)) or b <= n or cl <> 2 then
                Error("bad successor ", [n,i]);
            fi;
            Add(eq,[i,AbelianInvariants(Centre(pc)),cl,b]);
        fi;
    od;
    Print("n=",n," class2=",tested," noncyclicZ=",nc," equality [id,Z(A),class(A),|Aut A|]=",eq,"\n");
end;;
for n in [8,16,32,64,128,27,81,243,729,125,625,343] do
    CheckClassTwo(n);
od;
Print("PASS\n");
QUIT;
