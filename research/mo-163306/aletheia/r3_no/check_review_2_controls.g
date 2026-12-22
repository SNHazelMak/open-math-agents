SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

CheckVC := function(test,label)
    if not test then Print("FAILED: ", label, "\n"); QUIT_GAP(1); fi;
end;;
SemiVC := function(left,right,autos)
    local act,gens;
    CheckVC(ForAll(autos,a->a<>fail and IsBijective(a)),"action by automorphisms");
    gens := GeneratorsOfGroup(left);
    if Length(autos)=1 then gens := [First(gens,x->Order(x)=Size(left))]; fi;
    act := GroupHomomorphismByImages(left,Group(autos),gens,autos);
    CheckVC(act<>fail,"action is a homomorphism");
    return SemidirectProduct(left,act,right);
end;;
DerSizeVC := g->Size(DerivedSubgroup(g));;
ThirdVC := g->CommutatorSubgroup(DerivedSubgroup(g),g);;

InjectiveVC := function()
    local a,ag,tg,c4,aut,n0,t0,a0,autu,v,p,d,m,n,t,us,gs,r,q,h,betas,i,dg;
    a := ElementaryAbelianGroup(16); ag := GeneratorsOfGroup(a);
    c4 := CyclicGroup(4); tg := GeneratorsOfGroup(c4)[1];
    aut := GroupHomomorphismByImages(a,a,ag,[ag[1]*ag[3],ag[2]*ag[4],ag[3],ag[4]]);
    n0 := SemiVC(c4,a,[aut]);
    t0 := Image(Embedding(n0,1),tg);
    a0 := List(ag,x->Image(Embedding(n0,2),x));
    autu := List([1,2],i->GroupHomomorphismByImages(n0,n0,
        Concatenation([t0],a0),Concatenation([t0*a0[i]],a0)));
    v := ElementaryAbelianGroup(4);
    p := SemiVC(v,n0,autu);
    n := Image(Embedding(p,2),n0);
    t := Image(Embedding(p,2),t0);
    d := Group(List(a0,x->Image(Embedding(p,2),x)));
    us := List(GeneratorsOfGroup(v),x->Image(Embedding(p,1),x));
    Add(us,us[1]*us[2]);
    m := ClosureGroup(d,Group(us));
    gs := List(us,u->ClosureGroup(n,u));
    r := ClosureGroup(DerivedSubgroup(m),DerivedSubgroup(n));
    CheckVC(Size(p)=256 and Index(p,d)=16 and Intersection(m,n)=d
        and AbelianInvariants(FactorGroup(p,m))=[4]
        and AbelianInvariants(FactorGroup(p,n))=[2,2]
        and IsSubgroup(Centre(p),r) and Exponent(r)=2,"central elementary Case 2");
    CheckVC(ForAll(gs,g->not IsTrivial(ThirdVC(g))) and Size(DerivedSubgroup(p))/Size(r)=4,
        "three class-three lines and full derived quotient");
    h := NaturalHomomorphismByNormalSubgroup(p,r);
    q := List(us,u->Image(h,Comm(t,u)));
    CheckVC(Length(Set(q))=3 and ForAll(q,x->not IsOne(x))
        and q[1]*q[2]=q[3] and Group(q)=Image(h,DerivedSubgroup(p))
        and ForAll([1..3],i->Group(q[i])=Image(h,DerivedSubgroup(gs[i]))),"cross-commutator quotient");
    betas := List(us,u->Comm(t^2,u));
    CheckVC(Length(Set(betas))=3 and ForAll(betas,x->not IsOne(x)),"injective beta");
    for i in [1..3] do
        dg := Group(List(AsList(n),x->x^2));
        CheckVC(CommutatorSubgroup(dg,gs[i])=Group(betas[i]),"marked beta invariant");
    od;
    CheckVC(ForAll(Filtered(AsList(n),x->Order(x)=4 and
        Order(Image(NaturalHomomorphismByNormalSubgroup(n,d),x))=4),
        x->List(us,u->Comm(x^2,u))=betas),"all admissible lifts");
    Print("Injective-beta control: P=",IdGroup(p),", derived orders ",
        List(Concatenation([m,n,p],gs),DerSizeVC),", kernels ",[IdGroup(m),IdGroup(n)],"\n");
end;;

UnmarkedVC := function()
    local a,ag,c,u,g,h,aut,v,p,p0,w,gg,t,e,b,r,s,d,m,n0,n1,i,n,rr,ns,ts,betas,z;
    a := AbelianGroup([8,2,4]); ag := GeneratorsOfGroup(a);
    CheckVC(List(ag,Order)=[8,2,4],"direct factors");
    aut := GroupHomomorphismByImages(a,a,ag,[ag[1],ag[2]*ag[1]^4,ag[3]*ag[1]^2*ag[2]]);
    c := CyclicGroup(2);
    p0 := SemiVC(c,a,[aut]);
    v := CyclicGroup(2);
    p := DirectProduct(p0,v);
    gg := Image(Embedding(p,1),p0);
    w := Image(Embedding(p,2),GeneratorsOfGroup(v)[1]);
    z := List(ag,x->Image(Embedding(p,1),Image(Embedding(p0,2),x)));
    u := Image(Embedding(p,1),Image(Embedding(p0,1),GeneratorsOfGroup(c)[1]));
    e := z[1]; b := z[2]; t := z[3]; r := e^2*b; s := t*u*e;
    d := Group(e,b); m := Group(e,b,u,w);
    n0 := ClosureGroup(d,t); n1 := ClosureGroup(d,s);
    ns := [n0,n1]; ts := [t,s];
    CheckVC(Size(p)=256 and Size(gg)=128 and Order(t)=4 and Order(s)=4
        and AbelianInvariants(FactorGroup(p,m))=[4],"unmarked control ambient");
    for i in [1,2] do
        n := ns[i];
        rr := ClosureGroup(DerivedSubgroup(m),DerivedSubgroup(n));
        CheckVC(Intersection(m,n)=d and ClosureGroup(n,u)=gg and Index(p,d)=16
            and AbelianInvariants(FactorGroup(p,n))=[2,2] and not ts[i] in ClosureGroup(m,ts[i]^2)
            and IsSubgroup(Centre(p),rr) and Exponent(rr)=2,"unmarked control axes");
        CheckVC(CommutatorSubgroup(Group(List(AsList(n),x->x^2)),gg)=Group(Comm(ts[i]^2,u)),
            "unmarked control marked formula");
    od;
    betas := List(ts,x->Comm(x^2,u));
    CheckVC(betas=[r^2,One(p)] and not IsOne(r^2),"same abstract group, different beta zeros");
    Print("Unmarked-beta control: P=",IdGroup(p),", same G=",IdGroup(gg),
        ", beta orders ",List(betas,Order),", kernels ",List([m,n0,n1],IdGroup),"\n");
end;;

DistinctVC := function()
    local p,pd,ab,a,ms,ns,m,n,h,f,j,d,gs,t,us,g,orders,vals,k,found;
    p := SmallGroup(256,14764);
    pd := DerivedSubgroup(p);
    ab := NaturalHomomorphismByNormalSubgroup(p,pd); a := Image(ab);
    ms := Set(List(GQuotients(a,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
    ns := Set(List(GQuotients(a,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
    found := 0;
    for m in ms do
        h := DerivedSubgroup(m);
        if Size(h)<>4 or not IsElementaryAbelian(h) or not IsTrivial(ThirdVC(m)) then continue; fi;
        k := First(MaximalSubgroups(p),x->IsSubgroup(x,m));
        for n in ns do
            d := Intersection(m,n); f := DerivedSubgroup(n); j := Intersection(h,f);
            if Index(p,d)<>16 or Size(f)<>4 or not IsElementaryAbelian(f)
                or not IsTrivial(ThirdVC(n)) or Size(j)<>2 or CommutatorSubgroup(h,n)<>j then continue; fi;
            gs := Filtered(MaximalSubgroups(p),g->IsSubgroup(g,n));
            if not ForAll(gs,g->DerivedSubgroup(g)=pd and ThirdVC(g)=j) then continue; fi;
            t := First(AsList(n),x->not x in k);
            us := List(gs,g->First(AsList(Intersection(m,g)),x->not x in d));
            CheckVC(Centralizer(h,t)=j,"Theorem 6 transvection control");
            vals := List(us,u->Comm(First(AsList(f),x->not x in j),u));
            orders := List(gs,g->Size(Intersection(Centre(g),pd)));
            CheckVC(vals[1]*vals[2]=vals[3] and Set(vals)=AsSet(j)
                and ForAll([1..3],i->orders[i]=4/Order(vals[i])) and Collected(orders)=[[2,2],[4,1]],
                "Theorem 6 center-derived intersection control");
            found := found+1;
        od;
    od;
    CheckVC(found>0,"nonvacuous Theorem 6 control");
    Print("Theorem 6 control: P=",IdGroup(p),", tested pairs ",found,"\n");
end;;

InjectiveVC();
UnmarkedVC();
DistinctVC();
QUIT;
