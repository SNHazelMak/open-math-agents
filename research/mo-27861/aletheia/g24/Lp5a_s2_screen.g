Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# A noncentral element of an elementary abelian subgroup puts the
# whole subgroup inside a proper centralizer, up to conjugacy.
LpRank := function(H,p)
    local visit, seen, best;
    seen := [];
    best := 0;
    visit := function(K)
        local Z, cls, x;
        if Size(K) <= p^best or K in seen then return; fi;
        Add(seen,K);
        Z := Center(K);
        best := Maximum(best,LogInt(Number(Elements(Z),y->y^p=One(K)),p));
        if Z=K then return; fi;
        for cls in ConjugacyClasses(K) do
            x := Representative(cls);
            if Size(cls)>1 and Order(x)=p then
                visit(Centralizer(K,x));
            fi;
        od;
    end;
    visit(SylowSubgroup(H,p));
    return best;
end;;

LpGraph := [];;
LpTest := function(G,p)
    local id, check, gen, Z, S, phi, proj, Q, d, r, s, rq, Z2, cent, rho,
          zdim, a, aq, aut, aa, b, delta, hyp, A, iso, H, shifts, C, inn,
          overlap, maxima, M, T, E, EC, K, rk, ranks, fixes, extends, pa;
    id := IdGroup(G);
    check := function(ok,why)
        if not ok then ScreenFail(Concatenation(String(id)," ",why)); fi;
    end;
    gen := GeneratorsOfGroup(G);
    Z := Center(G);
    S := Subgroup(G,Filtered(Elements(Z),x->x^p=One(G)));
    phi := FrattiniSubgroup(G);
    proj := NaturalHomomorphismByNormalSubgroup(G,Z);
    Q := Image(proj);
    d := LogInt(Index(G,phi),p);
    r := LogInt(Size(S),p);
    s := LogInt(Index(S,Intersection(S,phi)),p);
    rq := LogInt(Number(Elements(Center(Q)),x->x^p=One(Q)),p);
    Z2 := Subgroup(G,Filtered(Elements(G),x->ForAll(gen,y->Comm(x,y) in S)));
    check(Set(Elements(Image(proj,Z2)))=
          Set(Filtered(Elements(Center(Q)),x->x^p=One(Q))),"A: Z2 image");
    cent := Centralizer(G,Z2);
    rho := LogInt(Index(cent,Intersection(cent,phi)),p);
    zdim := LogInt(Index(Z,Intersection(Z,phi)),p);
    a := LpRank(G,p);
    aq := LpRank(Q,p);
    aut := AutSucc(G);
    aa := LpRank(aut,p);
    b := aq+(d-s)*r-rq;
    delta := aq-a+r;
    if id in [[8,3],[64,32],[128,52],[128,117],[64,46],[729,92],[16,11],[81,7]] then
        Print(id," [d,r,s,rQ,rho,a,aQ,b,aAut]=", [d,r,s,rq,rho,a,aq,b,aa],"\n");
    fi;
    check(aa+rq >= aq+(d-s)*r,"A: automorphism rank bound");
    if id=[2,1] then check(aa+rq < aq+d*r,"A: C2 control"); fi;
    hyp := IsSubgroup(phi,S) and aa<=a;
    if Size(aut) in [1,2,3,4,8,9,16,27,32,64,81,128,729] and
       (Size(aut)=1 or SmallestRootInt(Size(aut))=p) then
        Add(LpGraph,rec(id:=id,succ:=IdGroup(aut),ok:=not IsAbelian(G) and s=0 and hyp));
    fi;
    if hyp then
        check(delta>=0 and rq>=(d-1)*r+delta,"B1");
        check(rho<=1 and (rho<>1 or (delta=0 and rq=(d-1)*r)),"B2");
        if IsTrivial(G) then check([d,r,s,delta,rq,rho]=[0,0,0,0,0,0],"B2: 1"); fi;
        check(zdim<=1,"B3: center image");
        if not IsSubgroup(phi,Z) then
            check(delta=0 and rq=(d-1)*r and IsSubgroup(ClosureGroup(Z,phi),cent),"B3");
        fi;
        check(aq>=rq and a>=d*r,"B4");
    fi;
    if p=2 and not IsAbelian(G) and IsPGroup(aut) and IsEvenInt(Size(aut)) then
        check((aa<=a)=(id=[8,3]),"D: nongrowth in sampled 2-groups");
        if aa<=a then check(NilpotencyClassOfGroup(G)=2,"D: class"); fi;
    fi;

    # Identify shifts by their action, without counting Hom spaces or
    # assuming any formula for their intersection with Inn.
    A := AutomorphismGroup(G);
    if IsSolvableGroup(A) then iso := IsomorphismPcGroup(A);
    else iso := IsomorphismPermGroup(A); fi;
    H := Image(iso);
    check(Size(H)=Size(aut),"Aut representation");
    fixes := f->ForAll(GeneratorsOfGroup(S),x->Image(f,x)=x);
    shifts := Filtered(Elements(A),f->fixes(f) and
              ForAll(gen,x->x^-1*Image(f,x) in S));
    C := Subgroup(H,List(shifts,f->Image(iso,f)));
    check(Size(C)=Length(shifts) and Size(C)=p^((d-s)*r),"E: shifts");
    inn := x->Image(iso,InnerAutomorphism(G,x));
    overlap := Intersection(C,Subgroup(H,List(gen,inn)));
    check(Size(overlap)=p^rq,"E: inner shifts");
    if s=0 and Size(G)>1 then
        pa := Size(SylowSubgroup(H,p));
        check(ForAll(Filtered(Elements(Centralizer(H,C)),x->pa mod Order(x)=0),
              function(x)
                  local f;
                  f := PreImagesRepresentative(iso,x);
                  return fixes(f) and ForAll(gen,y->y^-1*Image(f,y) in phi);
              end),"E: action on V,S");
    fi;
    maxima := Filtered(AllSubgroups(Q),M->Size(M)=p^aq and
                      (IsTrivial(M) or IsElementaryAbelian(M)));
    check(Length(maxima)>0,"no quotient maximum found");
    ranks := [];
    for M in maxima do
        T := PreImage(proj,M);
        E := Subgroup(H,List(GeneratorsOfGroup(T),inn));
        check(Size(E)=Size(M) and IsSubgroup(E,overlap),"E: inner containment");
        EC := ClosureGroup(E,C);
        check(Size(EC)=p^b and (IsTrivial(EC) or IsElementaryAbelian(EC)),"E: EC");
        check(ForAll(GeneratorsOfGroup(Centralizer(H,E)),function(x)
            local f;
            f := PreImagesRepresentative(iso,x);
            return ForAll(GeneratorsOfGroup(T),y->y^-1*Image(f,y) in Z);
        end),"E: central displacement on T");
        K := Centralizer(H,EC);
        rk := LpRank(K,p);
        AddSet(ranks,rk);
        extends := ForAny(Elements(K),x->Order(x)=p and not x in EC);
        check(extends=(rk>b) and rk>=b and rk<=aa,"F: extension test");
        check(rk<a+1 or aa>a,"F: growth");
    od;
    if id in [[64,32],[128,52],[128,117],[64,46],[729,92]] then
        Print("  maxima=",Length(maxima)," centralizer ranks=",ranks,"\n");
    fi;
    if id in [[64,32],[128,52]] then
        check([b,a,aa]=[4,4,5] and ranks=[4,5],"F: maximal vs maximum");
    fi;
    if id=[128,117] then check([b,a,aa]=[2,3,5],"F: two directions needed"); fi;
    if id=[64,32] then
        check(s=0 and a>=d*r and delta>=0 and rq>=(d-1)*r+delta and
              rho<=1 and zdim=0 and (rho=0 or delta=0 and rq=(d-1)*r)
              and aq>=rq and aa>a,"F: B conclusions insufficient");
    fi;
end;;

for lpId in [[8,3],[64,32],[128,52],[128,117],[64,46],[729,92]] do
    LpTest(SmallGroup(lpId[1],lpId[2]),SmallestRootInt(lpId[1]));
od;
for lpN in [16,32,8,4,1,2,3,9,27,81] do
    for lpG in AllSmallGroups(lpN) do
        if IdGroup(lpG)<>[8,3] and (lpN in [1,2,3,4,8,9] or
           not IsAbelian(lpG) or IdGroup(lpG) in [[16,1],[16,2],[27,2]]) then
            if lpN in [3,9,27,81] then LpTest(lpG,3);
            else LpTest(lpG,2); fi;
        fi;
    od;
od;

# Check C only for cycles contained entirely in the sampled graph.
for lpStart in LpGraph do
    lpNode := lpStart;
    lpPath := [];
    while lpNode<>fail and not lpNode in lpPath do
        Add(lpPath,lpNode);
        lpNode := First(LpGraph,x->x.id=lpNode.succ);
    od;
    if lpNode=lpStart and Length(lpPath)>1 and not lpStart.ok then
        ScreenFail(Concatenation("C: periodic member ",String(lpStart.id)));
    fi;
od;
ScreenPass();
