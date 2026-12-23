baseV := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia";;
Read(Concatenation(baseV, "/screenlib.g"));;
ScreenSelfTest();
bitV := x->Position([false,true],x)-1;;

# A maximum elementary abelian subgroup is central or lies in the
# centralizer of a noncentral order-p element. Conjugates give equal ranks.
rankV := function(T,p)
    local visit,best;
    best := 0;
    visit := function(C)
        local s,classes,c,x,D,seen;
        if Size(C) < p^(best+1) then return; fi;
        s := Number(Elements(Centre(C)), x->x^p=One(C));
        best := Maximum(best,LogInt(s,p));
        if IsAbelian(C) or Size(C) < p^(best+2) then return; fi;
        classes := Filtered(ConjugacyClasses(C),
            c->Size(c)>1 and Order(Representative(c))=p);
        SortBy(classes,Size);
        seen := [];
        for c in classes do
            if Size(C) < p^(best+1)*Size(c) then break; fi;
            x := Representative(c);
            D := Centralizer(C,x);
            if not ForAny(seen,H->IsSubgroup(H,D)) then
                Add(seen,D);
                visit(D);
            fi;
        od;
    end;
    visit(T);
    return best;
end;;

checkV := function(id)
    local P,p,Z,F,S,W,d,r,s,A,T,ap,isp,ea,a,maxima,tvals,M,t,u,drop,delta,strict,cl;
    P := SmallGroup(id[1],id[2]);
    p := PrimePGroup(P);
    Z := Centre(P);
    F := FrattiniSubgroup(P);
    S := Subgroup(P,Filtered(Elements(Z),x->x^p=One(P)));
    W := ClosureGroup(F,S);
    d := LogInt(Index(P,F),p);
    r := LogInt(Size(S),p);
    s := LogInt(Index(W,F),p);
    A := AutSucc(P);
    T := SylowSubgroup(A,p);
    ap := rankV(T,p);
    isp := Size(A)=Size(T);
    ea := Filtered(AllSubgroups(P),IsElementaryAbelian);
    a := LogInt(Maximum(List(ea,Size)),p);
    if a <> rankV(P,p) then ScreenFail("rank comparison"); fi;
    maxima := Filtered(ea,M->Size(M)=p^a);
    tvals := [];
    for M in maxima do
        t := LogInt(Index(M,Intersection(M,F)),p);
        AddSet(tvals,t);
        # Inner shifts from M correspond exactly to m with [m,P] <= S, modulo S.
        u := Number(Elements(M),m->ForAll(GeneratorsOfGroup(P),x->Comm(m,x) in S));
        if not IsSubgroup(M,S) or u>p^(r+(d-t)*r) or
           ap<a+(t-s-1)*r or ap<(d-s)*r or ap<a+(d-s)*r-LogInt(u,p) then
            ScreenFail(Concatenation("A ",String(id)));
        fi;
    od;
    if isp and s>bitV(p=2) then ScreenFail(Concatenation("B ",String(id))); fi;
    cl := NilpotencyClassOfGroup(P);
    drop := ap<a;
    delta := ForAll(maxima,M->IsSubgroup(W,M)) and a>(d-s)*r and
             (cl>=3 or IsCyclic(Z));
    strict := Maximum(tvals)>=s+2 or (d-s)*r>a;
    if (drop and (Maximum(tvals)>s or a<=(d-s)*r or (isp and not delta)))
       or (strict and ap<=a) or (cl<=2 and a>d+r) then
        ScreenFail(Concatenation("C/D ",String(id)));
    fi;
    if delta or drop or id=[8,3] then
        Print(id," a=",a," ap=",ap," t=",tvals," s=",s," isp=",isp," Delta=",delta,"\n");
    fi;
    return [1,Length(maxima),bitV(Length(tvals)>1),bitV(drop),bitV(delta),bitV(strict),
            bitV(isp and s=1),bitV(isp and cl<=2 and r>=2),bitV(isp and drop)];
end;;

batchV := function(n,ids)
    Print("n=",n," counts ",Sum(List(ids,i->checkV([n,i]))),"\n");
end;;
Print("counts = groups,maxima,mixed,drop,Delta,strict,pAut_s1,pAut_class<=2_r>=2,pAut_drop\n");
for n in [2,3,4,5,7,8,9,11,16,25,27,49,121,125] do
    batchV(n,[1..NumberSmallGroups(n)]);
od;
batchV(32,[1..45]);
batchV(64,[18,25,33,35]);
batchV(128,[59,74,110,116,146,60,72,117,120,123,141,144,121,124,127,136,139]);
batchV(729,[90,46,31,69]);
ScreenPass();
