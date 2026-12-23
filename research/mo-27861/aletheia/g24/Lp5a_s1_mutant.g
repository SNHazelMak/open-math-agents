Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

LP5Omega := function(H,p)
    return Subgroup(H,Filtered(AsList(Center(H)),x -> x^p=One(H)));
end;;

# A maximum elementary subgroup of a Sylow subgroup T contains its central
# p-torsion U. A clique of commuting lifts spans an elementary subgroup with
# U, and an elementary subgroup containing U gives a clique of all its cosets.
LP5Rank := function(H,p)
    local T,U,candidates,best,visit;
    T:=SylowSubgroup(H,p);
    U:=LP5Omega(T,p);
    candidates:=Filtered(AsList(RightTransversal(T,U)),
                         x -> x^p=One(T) and not x in U);
    best:=1;
    visit:=function(left,k)
        local y,near;
        # The next attainable maximum is at least p*best cosets.
        if k>best then best:=p*best; fi;
        while Length(left)>0 and k+Length(left)>=p*best do
            y:=Remove(left);
            near:=Filtered(left,x -> x*y=y*x);
            if Length(near)=Length(left) then
                k:=k+1;
                if k>best then best:=p*best; fi;
            else
                visit(near,k+1);
            fi;
        od;
    end;
    visit(candidates,1);
    return LogInt(best*Size(U),p);
end;;

LP5Shifts := function(P,p,S,SPhi,T,rankC,check)
    local proj,basis,gens,C,I,J,i,t,imgs,h;
    proj:=NaturalHomomorphismByNormalSubgroup(P,SPhi);
    basis:=Pcgs(Image(proj));
    gens:=GeneratorsOfGroup(P);
    C:=Group(IdentityMapping(P));
    for i in [1..Length(basis)] do
        for t in Pcgs(S) do
            imgs:=List(gens,x -> x*t^ExponentsOfPcElement(basis,Image(proj,x))[i]);
            h:=GroupHomomorphismByImages(P,P,gens,imgs);
            check(h<>fail and IsBijective(h),"shift not an automorphism");
            C:=ClosureGroup(C,h);
        od;
    od;
    I:=InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(P));
    J:=Group(IdentityMapping(P));
    for t in GeneratorsOfGroup(T) do J:=ClosureGroup(J,InnerAutomorphism(P,t)); od;
    check(IsElementaryAbelian(C) and Size(C)=p^rankC,"shift group");
    check(ForAll(GeneratorsOfGroup(C),h ->
          ForAll(GeneratorsOfGroup(I),t -> h*t=t*h)),"shifts vs inner");
    check(Intersection(C,I)=J,"shift intersection");
end;;

LP5Case := function(P,p,listed,exact,shifts)
    local check,ZP,Phi,S,SPhi,d,r,s,pi,Q,R,T,rq,aq,a,delta,rho,zdim,
          bound,A,aa,weak,eq;
    check:=function(ok,why)
        if not ok then ScreenFail(Concatenation(String(IdGroup(P))," ",why)); fi;
    end;
    ZP:=Center(P);
    Phi:=FrattiniSubgroup(P);
    S:=LP5Omega(P,p);
    SPhi:=ClosureGroup(Phi,S);
    d:=LogInt(Index(P,Phi),p);
    r:=LogInt(Size(S),p);
    s:=LogInt(Index(SPhi,Phi),p);
    pi:=NaturalHomomorphismByNormalSubgroup(P,ZP);
    Q:=Image(pi);
    R:=LP5Omega(Q,p);
    T:=Subgroup(P,Filtered(AsList(P),g ->
           ForAll(GeneratorsOfGroup(P),x -> Comm(g,x) in S)));
    check(T=PreImage(pi,R),"Z_2^S preimage");
    rq:=LogInt(Size(R),p);
    aq:=LP5Rank(Q,p);
    a:=LP5Rank(P,p);
    delta:=aq-a+r;
    check(delta>=0 and aq>=rq,"quotient ranks");
    bound:=aq+(d-s)*r-rq+1;
    weak:=bound<=a;
    if shifts then LP5Shifts(P,p,S,SPhi,T,(d-s)*r,check); fi;
    # Exhaust the source-side count. Compute exact successor ranks on all
    # weak cases, all smaller orders, and a spread of strong order-128 cases.
    if not exact and not weak then return [1,1,0,0]; fi;
    A:=AutSucc(P);
    aa:=LP5Rank(A,p);
    check(aa>=bound,Concatenation("A: rank ",String(aa)," vs RHS ",String(bound)));
    rho:=LogInt(Index(ClosureGroup(Phi,Centralizer(P,T)),Phi),p);
    zdim:=LogInt(Index(ClosureGroup(Phi,ZP),Phi),p);
    if s=0 and aa<=a then
        check(rq>=(d-1)*r+delta,"B1");
        check(rho<=1 and (rho<>1 or (delta=0 and rq=(d-1)*r)),"B2");
        check(zdim<=1,"B3 centre dimension");
        if not IsSubgroup(Phi,ZP) then
            check(delta=0 and rq=(d-1)*r and
                  IsSubgroup(ClosureGroup(Phi,ZP),Centralizer(P,T)),"B3");
        fi;
        check(a>=d*r,"B4");
        if not IsAbelian(P) then check(rq>=(d-1)*r and (d-1)*r>=1,"C"); fi;
    fi;
    eq:=0;
    if listed then
        check(IsPGroup(A) and Size(A) mod p=0,"successor not p-group");
        if IdGroup(P)=[8,3] then
            check(aa=a and delta=1 and rq=2 and rq=(d-1)*r+delta,"D8 sharpness");
            eq:=1;
        else
            check(aa>a,"D unexpected non-growth");
        fi;
    fi;
    if weak then return [1,0,1,eq]; fi;
    return [1,1,1,eq];
end;;

LP5Run := function()
    local p,total,n,i,P,aut,exact,shifts,id;
    for p in [2,3] do
        total:=[0,0,0,0];
        for n in Filtered([8,16,32,64,128,729],m -> m mod p=0) do
            for i in [1..NrSmallGroups(n)] do
                P:=SmallGroup(n,i);
                if IsAbelian(P) then continue; fi;
                # The order-729 class >= 3 stratum is identified from GAP,
                # without importing a list of identifiers.
                if n=729 and NilpotencyClassOfGroup(P)<3 then continue; fi;
                aut:=AutomorphismGroup(P);
                if not IsPGroup(aut) or Size(aut) mod p<>0 then continue; fi;
                exact:=n<>128 or (i mod 41=0 and Size(aut)<=16384);
                shifts:=n<=32 or [n,i] in [[64,31],[128,117],[729,41],[729,92]];
                total:=total+LP5Case(P,p,true,exact,shifts);
            od;
            Print("through ",n," [eligible,strict RHS,exact,equality] ",total,"\n");
        od;
        if (p=2 and total{[1,2,4]}<>[2310,2257,1]) or
           (p=3 and total{[1,2,4]}<>[28,23,0]) then
            ScreenFail(Concatenation("D counts ",String(total)));
        fi;
    od;
    # Mixed-order successors, nonzero s, and cyclic p^2 with rho=zdim=1.
    for id in [[2,1],[4,1],[4,2],[8,4],[8,5],[9,1],[9,2],[25,1],
               [27,3],[27,4],[125,3],[729,135],[729,467]] do
        LP5Case(SmallGroup(id),FactorsInt(id[1])[1],false,true,true);
    od;
end;;
LP5Run();
ScreenPass();
