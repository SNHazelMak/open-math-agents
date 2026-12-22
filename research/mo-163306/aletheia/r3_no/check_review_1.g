SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

AssertR3 := function(ok, label)
    if not ok then Error("R3 reviewer check failed: ", label); fi;
end;;
ThirdR3 := g -> CommutatorSubgroup(DerivedSubgroup(g),g);;
RankR3 := function(x, k)
    local r;
    r := Filtered(AsList(x), a -> ForAll(GeneratorsOfGroup(x), b -> Comm(a,b) in k));
    return LogInt(Size(x)/Length(r),2);
end;;
LinesR3 := function(f)
    return Set(List(Filtered(AsList(f), x -> not IsOne(x)), x -> Group(x)));
end;;
StatsR3 := rec(case2:=0, central:=0, trap:=0, common:=0, commonNoncentral:=0,
    class3:=0, class3Controls:=[], class2:=0, stronger:=0, highRankControls:=0);;

PairR3 := function(p,m,n,gs,d)
    local pd,h,f,k,j,r,u,t,q,hs,g,i,x,zz,g3,b,s,z,alpha,cc,v,rankN,rankM,delta,isom;
    StatsR3.case2 := StatsR3.case2+1;
    pd := DerivedSubgroup(p);
    h := DerivedSubgroup(m);
    f := DerivedSubgroup(n);
    r := ClosureGroup(h,f);
    k := First(MaximalSubgroups(p), x->IsSubgroup(x,m));
    t := First(AsList(n), x->not x in k);
    u := List(gs,g->First(AsList(Intersection(m,g)), x->not x in d));
    AssertR3(u[1]*u[2] in gs[3], "third line");
    q := List(u, x->Comm(t,x));
    hs := List(gs,DerivedSubgroup);
    if IsSubgroup(Centre(p),r) and Exponent(r)<=2 then
        StatsR3.central := StatsR3.central+1;
        s := Filtered(AsList(k), x->x^4=One(p));
        AssertR3(Length(s)=Size(Group(s)), "Lemma 1 S subgroup");
        cc := x->Number(AsList(x), y->y^2=One(p));
        if cc(m)=cc(n) and Length(Set(List(gs,cc)))=1
           and Number(AsList(m), x->x^4=One(p))=Number(AsList(n), x->x^4=One(p))
           and ForAny(AsList(p), x->not x in n and x^2=One(p)) then
            AssertR3(Size(ClosureGroup(d,Group(s)))=Size(k), "Lemma 1 SD=K");
            z := Filtered(AsList(n), x->not x in k and Order(x)=4);
            AssertR3(Length(z)>0, "Lemma 1 odd fourth root");
            if ForAny(z, x->x^2 in Centre(p)) then
                StatsR3.trap := StatsR3.trap+1;
                alpha := List(u, x->Number(AsList(d), y->(x*y)^2=One(p)));
                AssertR3(Length(Set(alpha))=1 and cc(d)=3*alpha[1] and not IsAbelian(d), "Lemma 1 trap");
            fi;
        fi;
    fi;
    if Size(h)<>4 or Size(f)<>4 or not IsElementaryAbelian(h) or not IsElementaryAbelian(f) then return; fi;
    if h=f and IsSubgroup(Centre(p),f) and IsElementaryAbelian(pd)
       and ForAll([1..3], i->Size(hs[i])=8 and hs[i]=ClosureGroup(f,q[i])) then
        StatsR3.common := StatsR3.common+1;
        AssertR3(IsOne(Comm(q[1],q[2])), "Remark 4: polar term identically zero");
        b := List([1..3],i->Comm(q[i],u[i]));
        AssertR3(b[3]=b[1]*b[2], "Remark 4: B additive with independently chosen lifts");
        AssertR3(Comm(q[3],t)=Comm(q[1],t)*Comm(q[2],t), "Remark 4: A additive");
        for i in [1..3] do
            g := gs[i]; g3 := ThirdR3(g); zz := Intersection(Centre(g),hs[i]);
            AssertR3(g3=Group(List(GeneratorsOfGroup(g),x->Comm(q[i],x))), "Remark 4: third term");
            if IsTrivial(g3) then
                AssertR3(zz=hs[i], "Theorem 3 central case");
                AssertR3(RankR3(g,f)=2 and ForAll(AsList(ClosureGroup(d,Group(t^2))),a->
                    ForAll(GeneratorsOfGroup(g), b->Comm(a,b) in f)), "Lemma 5(1) rank/radical");
                for x in MaximalSubgroups(hs[i]) do
                    if x<>f and RankR3(g,x)=2 then
                        AssertR3(RankR3(d,Intersection(f,x))<=2 and RankR3(n,Intersection(f,x))=2, "Lemma 5(2) extra rank-two form");
                    fi;
                od;
            else
                StatsR3.commonNoncentral := StatsR3.commonNoncentral+1;
                AssertR3(zz=f, "Theorem 3 noncentral case");
            fi;
        od;
    fi;
    j := Intersection(h,f);
    if Size(pd)<>8 or h=f or not IsElementaryAbelian(pd) or not IsTrivial(ThirdR3(m))
       or not IsTrivial(ThirdR3(n)) then return; fi;
    if CommutatorSubgroup(h,n)=j and ForAll(hs, x->x=pd) then
        StatsR3.class3 := StatsR3.class3+1;
        AssertR3(Centralizer(h,t)=j, "Theorem 6 transvection");
        x := First(AsList(f), x->not x in j);
        AssertR3(Comm(x,u[3])=Comm(x,u[1])*Comm(x,u[2]), "Theorem 6 linear map");
        zz := List(gs,g->Intersection(Centre(g),pd));
        for i in [1..3] do
            if IsOne(Comm(x,u[i])) then
                AssertR3(zz[i]=f, "Theorem 6 center F");
            else
                AssertR3(zz[i]=j, "Theorem 6 center J");
            fi;
        od;
        AssertR3(Length(Set(List(zz,Size)))=2, "class-three exclusion: mixed center sizes");
        b := Filtered(LinesR3(h), x->x<>j);
        AssertR3(RankR3(m,b[1])=RankR3(m,b[2]), "Proposition 7 repeated ranks");
        AddSet(StatsR3.class3Controls,[IdGroup(p),IdGroup(m),IdGroup(n),Collected(List(zz,Size))]);
    fi;
    if not IsSubgroup(Centre(p),pd) then return; fi;
    StatsR3.class2 := StatsR3.class2+1;
    if ForAll(hs, x->x=f) then
        AssertR3(CommutatorSubgroup(d,m)=Intersection(CommutatorSubgroup(d,m),j)
            and ForAll(q,x->x in f) and ClosureGroup(j,Group(Comm(u[1],u[2])))=h, "Proposition 8(3)");
    fi;
    if DerivedSubgroup(d)<>j then return; fi;
    if RankR3(d,TrivialSubgroup(d))<4 then return; fi;
    StatsR3.highRankControls := StatsR3.highRankControls+1;
    AssertR3(RankR3(n,j)=2 and ForAll(Filtered(LinesR3(f),x->x<>j),x->RankR3(n,x)>=4), "class-two rank exclusion in N");
    if IdGroup(m)<>IdGroup(n) then return; fi;
    StatsR3.stronger := StatsR3.stronger+1;
    AssertR3(RankR3(m,j)=2, "class-two rank exclusion in M");
    v := First([1..3],i->ForAll(GeneratorsOfGroup(d), x->Comm(x,u[i]) in j));
    AssertR3(v<>fail, "class-two line centralizing D modulo J");
    for x in MaximalSubgroups(hs[v]) do
        if IsSubgroup(x,j) then
            AssertR3(RankR3(gs[v],x)=2, "class-two exact annihilator");
        else
            AssertR3(RankR3(gs[v],x)>=4, "class-two higher rank off annihilator");
        fi;
    od;
end;;

ScanR3 := function(order,ids,filter)
    local p,m,n,gs,d,ab,a,ms,ns,i;
    for i in ids do
        p := SmallGroup(order,i);
        if not filter(p) then continue; fi;
        ab := NaturalHomomorphismByNormalSubgroup(p,DerivedSubgroup(p)); a := Image(ab);
        if Exponent(a)<4 or Length(AbelianInvariants(a))<3 then continue; fi;
        ms := Set(List(GQuotients(a,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
        ns := Set(List(GQuotients(a,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
        for n in ns do
            gs := Filtered(MaximalSubgroups(p),x->IsSubgroup(x,n));
            for m in ms do
                d := Intersection(m,n);
                if Index(p,d)=16 then PairR3(p,m,n,gs,d); fi;
            od;
        od;
    od;
end;;

ScanR3(16,[1..NrSmallGroups(16)],p->true);
ScanR3(32,[1..NrSmallGroups(32)],p->true);
ScanR3(64,[1..NrSmallGroups(64)],p->true);
ScanR3(128,[462,696,1015,1614,1615,1647,2162],p->true);
ScanR3(256,[14764],p->true);
ScanR3(256,[1..3500],p->Size(DerivedSubgroup(p)) in [8,16]
    and IsElementaryAbelian(DerivedSubgroup(p)));
Print("R3 reviewer stats: ",StatsR3,"\n");
QUIT;
