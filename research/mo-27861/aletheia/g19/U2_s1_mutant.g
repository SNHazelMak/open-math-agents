Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Compute the liftable subgroup afresh from each total group's automorphisms.
U2Lifts := function(f)
    local A,S,Q;
    Q := Image(f);
    A := AutomorphismGroup(Source(f));
    S := Stabilizer(A,Kernel(f),function(N,a) return Image(a,N); end);
    return Group(List(GeneratorsOfGroup(S),a -> InducedAutomorphism(f,a)),
                 IdentityMapping(Q));
end;;

# A normal complement to N must centralize N. Conversely a complement
# to Z(N) inside C_H(N) works provided the centralizer maps onto H/N.
U2Direct := function(H,N)
    local C;
    C := Centralizer(H,N);
    return Size(C)*Size(N)=Size(H)*Size(Center(N)) and
           Length(ComplementClassesRepresentatives(C,Center(N)))>0;
end;;

U2Fiber := function(r,f)
    local K,H,D,e,d,F;
    K := Source(r); H := Source(f);
    D := DirectProduct(K,H);
    e := Embedding(D,1); d := Embedding(D,2);
    F := Subgroup(D,Concatenation(
        List(GeneratorsOfGroup(K),k -> Image(e,k)*Image(d,PreImagesRepresentative(f,Image(r,k)))),
        List(GeneratorsOfGroup(Kernel(f)),n -> Image(d,n))));
    if Size(F)<>Size(K)*Size(Kernel(f)) then ScreenFail("fiber size"); fi;
    return F;
end;;

U2Transfer := function(f,t,direct,label)
    local K,r,G,F,A,Z;
    K := SmallGroup(144,182);
    r := NaturalHomomorphismByNormalSubgroup(K,Last(LowerCentralSeriesOfGroup(K)));
    if Size(Center(K))<>1 or Size(AutomorphismGroup(K))<>Size(K) or
       IdGroup(Image(r))<>IdGroup(Image(f)) then ScreenFail("complete K control"); fi;
    r := r * IsomorphismGroups(Image(r),Image(f));
    G := U2Fiber(r,f);
    F := U2Fiber(r,t);
    A := AutSucc(G);
    if Size(A)<>Size(F) or
       (IdGroupsAvailable(Size(A)) and IdGroup(A)<>IdGroup(F)) or
       (not IdGroupsAvailable(Size(A)) and IsomorphismGroups(A,F)=fail) then
        ScreenFail(Concatenation("Aut of fiber ",label));
    fi;
    Z := UpperCentralSeriesOfGroup(G)[1];
    if IsNilpotentGroup(G) or Size(Z)<>Size(Kernel(f)) or
       IdGroup(G/Z)<>IdGroup(K) or U2Direct(G,Z)<>direct then
        ScreenFail(Concatenation("fiber decomposition ",label));
    fi;
end;;

U2Stats := rec(total:=0, central:=0, direct:=0, nondirectNext:=0,
               strict:=0, missingCenter:=0, missingLift:=0, fibers:=0);;

U2Check := function(P,N)
    local f,Q,A,ac,D,e,d,u,v,gs,xs,ys,as,signatures,pairs,q,s,i,T,t,R,Z,
          Y,C,central,inn,allowed,L,M,b,phi,origZ,direct,nextDirect,label;
    f := NaturalHomomorphismByNormalSubgroup(P,N); Q := Image(f);
    label := Concatenation(String(IdGroup(P))," -> ",String(IdGroup(Q)),
                           " kernel ",String(GeneratorsOfGroup(N)));
    Print("Testing ",label,"\n");
    A := AutomorphismGroup(P);
    ac := IsomorphismPcGroup(A);
    D := DirectProduct(Q,Image(ac));
    e := Embedding(D,1); d := Embedding(D,2);
    u := Projection(D,1); v := Projection(D,2);
    gs := GeneratorsOfGroup(P);
    xs := List(gs,x -> Image(f,x));
    as := AsList(A);
    signatures := List(as,a -> List(gs,x -> Image(f,Image(a,x))));
    pairs := [];
    for q in AsList(Q) do
        s := List(xs,x -> q*x*q^-1);
        for i in Positions(signatures,s) do
            # GAP multiplies mappings left to right; store beta^-1 to
            # represent ordinary composition with c_q(x) = q*x*q^-1.
            Add(pairs,Image(e,q)*Image(d,Image(ac,as[i]^-1)));
        od;
    od;
    T := Subgroup(D,pairs);
    t := RestrictedMapping(u,T);
    R := Filtered(as,a -> ForAll(gs,x -> Image(f,Image(a,x))=Image(f,x)));
    if Size(T)<>Length(pairs) or not IsSurjective(t) or
       Size(T)<>Size(Q)*Length(R) or
       Set(AsList(Kernel(t)))<>Set(R,a -> Image(d,Image(ac,a^-1))) then
        ScreenFail(Concatenation("A1 ",label));
    fi;
    Z := Center(Q); Y := Image(e,Z);
    if not IsSubgroup(Center(T),Y) or Image(t,Y)<>Z or Size(Y)<>Size(Z) then
        ScreenFail(Concatenation("A2 ",label));
    fi;

    C := Filtered(AsList(AutomorphismGroup(Q)),
                  a -> ForAll(AsList(Q),x -> x^-1*Image(a,x) in Z));
    inn := List(GeneratorsOfGroup(Q),x -> InnerAutomorphism(Q,x));
    allowed := Group(Concatenation(inn,C));
    L := U2Lifts(f); M := U2Lifts(t);
    if not IsSubgroup(M,allowed) then ScreenFail(Concatenation("A3 ",label)); fi;
    if not IsSubgroup(M,L) then ScreenFail(Concatenation("lost lift ",label)); fi;
    if Size(M)>Size(L) then U2Stats.strict := U2Stats.strict+1; fi;
    ys := GeneratorsOfGroup(T);
    for b in C do
        phi := GroupHomomorphismByImages(T,T,ys,
            List(ys,y -> Image(e,Image(b,Image(t,y)))*Image(d,Image(v,y))));
        if phi=fail or not IsBijective(phi) or
           not ForAll(ys,y -> Image(t,Image(phi,y))=Image(b,Image(t,y)) and
                              Image(v,Image(phi,y))=Image(v,y)) then
            ScreenFail(Concatenation("explicit A3 map ",label));
        fi;
    od;

    if Size(P)=16 and IdGroup(Q)=[8,3] then
        origZ := Center(P);
        if Image(f,origZ)<>Z or
           IsEmpty(ComplementClassesRepresentatives(origZ,Intersection(origZ,N))) then
            U2Stats.missingCenter := U2Stats.missingCenter+1;
        fi;
    fi;
    if Size(P)=32 and IdGroup(Q)=[16,3] and not IsSubgroup(L,allowed) then
        U2Stats.missingLift := U2Stats.missingLift+1;
    fi;
    central := IsSubgroup(Center(P),N);
    direct := U2Direct(P,N); nextDirect := U2Direct(T,Kernel(t));
    if central then U2Stats.central := U2Stats.central+1; fi;
    if direct then U2Stats.direct := U2Stats.direct+1; fi;
    if not nextDirect then U2Stats.nondirectNext := U2Stats.nondirectNext+1; fi;
    if IsAbelian(N) and not nextDirect then
        ScreenFail(Concatenation("abelian kernel implies direct successor ",label));
    fi;
    if direct and not nextDirect then ScreenFail(Concatenation("direct successor ",label)); fi;
    if IdGroup(Q)=[16,8] and IsPGroup(T) then
        U2Transfer(f,t,direct,label);
        U2Stats.fibers := U2Stats.fibers+1;
    fi;
    U2Stats.total := U2Stats.total+1;
end;;

U2Run := function()
    local n,H,N,id,classes,key;
    classes := [];
    for n in [16,32,81] do
        for H in AllSmallGroups(n,IsAbelian,false) do
            for N in NormalSubgroups(H) do
                if Size(N) in [2,3,4] and not IsAbelian(H/N) then
                    id := IdGroup(H/N);
                    key := [n,id,IsSubgroup(Center(H),N)];
                    if n=16 or Number(classes,k -> k=key)<2 or
                       (id=[16,3] and U2Stats.missingLift=0) then
                        Add(classes,key);
                        U2Check(H,N);
                    fi;
                fi;
            od;
        od;
        Print("Through order ",n,": ",U2Stats,"\n");
    od;
    if Length(Set(classes))<17 or U2Stats.missingCenter=0 or U2Stats.missingLift=0 then
        ScreenFail("sample count or claimed A2/A3 counterexamples missing");
    fi;
    for id in [8,9] do
        H := SmallGroup(64,id);
        N := First(NormalSubgroups(H),n -> Size(n)=4 and
                   not IsSubgroup(Center(H),n) and IdGroup(H/n)=[16,8]);
        if N<>fail then U2Check(H,N); fi;
    od;
    # Also exercise the unrestricted assertions away from p-group covers.
    for id in [[6,1],[12,3],[12,4],[24,12]] do
        H := SmallGroup(id);
        for N in NormalSubgroups(H) do
            if Size(N)<Size(H) then U2Check(H,N); fi;
        od;
    od;
    Print("Final cases: ",U2Stats,"\n");
    if U2Stats.strict=0 or U2Stats.direct=0 or U2Stats.nondirectNext=0 or
       U2Stats.fibers=0 then ScreenFail("missing coverage control"); fi;
end;;
U2Run();
ScreenPass();
