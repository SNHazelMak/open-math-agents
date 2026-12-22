SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

vr := rec(pairs:=0,zPairs:=0,zNoncentral:=0,tEqual:=0,profileZ:=0,descents:=0,
    centralElementary:=0,stepA:=0,oddLifts:=0,betaNonzero:=0,class2Lines:=0,
    commonLines:=0,commonNoncentral:=0,distinctClass3:=0,distinctControls:=[],
    class3AllLinesClass2:=[],betaSameTypeDifferentValue:=[]);;
ClockVR := function()
    if IsBoundGlobal("NanosecondsSinceEpoch") then
        return QuoInt(CallFuncList(ValueGlobal("NanosecondsSinceEpoch"),[]),1000000);
    fi;
    return Runtime();
end;;
StartVR := ClockVR();;
CheckVR := function(test,label)
    if not test then Print("FAILED: ", label, "\n"); QUIT_GAP(1); fi;
end;;
RootsVR := function(g,k) return Filtered(AsList(g), x->IsOne(x^k)); end;;
TrVR := g->DerivedSubgroup(Group(RootsVR(g,2)));;
ThirdVR := g->CommutatorSubgroup(DerivedSubgroup(g),g);;

PairVR := function(p,m,n,gs,d,tag)
    local k,h,f,r,j,pd,t,u,gsd,third,z,im,ni,di,odds,sd,phi,
        zs,ir,alpha,l,q,b,lambda,i,allclass2,ig,idx,g,cm;
    vr.pairs := vr.pairs + 1;
    k := First(MaximalSubgroups(p), x->IsSubgroup(x,m));
    h := DerivedSubgroup(m); f := DerivedSubgroup(n); pd := DerivedSubgroup(p);
    r := ClosureGroup(h,f);
    im := RootsVR(m,2); ni := RootsVR(n,2); di := RootsVR(d,2);
    ir := List(gs,g->RootsVR(g,2));
    cm := Centralizer(p,m);
    zs := Filtered(ni,x->x in k and not x in d and x in cm);
    if zs<>[] then
        vr.zPairs := vr.zPairs+1;
        if ForAny(zs,x->not x in Centre(p)) then vr.zNoncentral := vr.zNoncentral+1; fi;
        z := zs[1];
        CheckVR(k=ClosureGroup(m,z) and Intersection(n,k)=ClosureGroup(d,z),"E step 1");
        CheckVR(Group(RootsVR(p,2))=Group(Concatenation(im,[z]))
            and Group(ni)=Group(Concatenation(di,[z])),"E step 2");
        if Size(TrVR(m))=Size(TrVR(n)) then
            vr.tEqual := vr.tEqual+1;
            l := TrVR(d);
            CheckVR(ForAll(Concatenation([m,n,p],gs),g->TrVR(g)=l),"E common functor");
            if not IsTrivial(l) then
                vr.descents := vr.descents+1;
                phi := NaturalHomomorphismByNormalSubgroup(p,l);
                CheckVR(Order(Image(phi,z))=2 and not Image(phi,z) in Image(phi,d)
                    and Image(phi,z) in Image(phi,Intersection(n,k))
                    and Image(phi,z) in Centralizer(Image(phi),Image(phi,m)),
                    "E retained involution");
                if IdGroup(m)=IdGroup(n) then
                    CheckVR(IdGroup(Image(phi,m))=IdGroup(Image(phi,n)),"E descended kernels");
                fi;
            fi;
        fi;
        if Length(im)=Length(ni) and Length(Set(List(ir,Length)))=1 then
            vr.profileZ := vr.profileZ+1;
            alpha := List(ir,s->Number(s,x->not x in n)/2);
            CheckVR(Length(Set(alpha))=1 and Length(di)=3*alpha[1]
                and not IsTrivial(TrVR(d)),"E step 3");
        fi;
    fi;

    t := First(AsList(n), x->not x in k);
    u := List(gs,g->First(AsList(Intersection(m,g)),x->not x in d));
    gsd := List(gs,DerivedSubgroup); third := List(gs,ThirdVR);
    if h=f and IsSubgroup(Centre(p),f) then
        for i in [1..3] do
            if Index(gsd[i],f)<>2 then continue; fi;
            vr.commonLines := vr.commonLines+1;
            q := Comm(t,u[i]);
            CheckVR(gsd[i]=ClosureGroup(f,q),"Theorem 3 derived shape");
            g := gs[i];
            if IsTrivial(third[i]) then
                CheckVR(Intersection(Centre(g),gsd[i])=gsd[i],"Theorem 3 central case");
            else
                vr.commonNoncentral := vr.commonNoncentral+1;
                CheckVR(Intersection(Centre(g),gsd[i])=f,"Theorem 3 noncentral case");
            fi;
        od;
    fi;
    if Size(pd)=8 and IsElementaryAbelian(pd) and Size(h)=4 and Size(f)=4 and h<>f
        and IsTrivial(ThirdVR(m)) and IsTrivial(ThirdVR(n)) then
        j := Intersection(h,f);
        if ForAll(gsd,x->x=pd) and CommutatorSubgroup(h,n)=j then
            vr.distinctClass3 := vr.distinctClass3+1;
            CheckVR(Centralizer(h,t)=j,"Theorem 6 transvection");
            q := First(AsList(f),x->not x in j);
            lambda := List(u,x->Comm(q,x));
            CheckVR(lambda[1]*lambda[2]=lambda[3],"Theorem 6 linear map");
            b := List(gs,g->Size(Intersection(Centre(g),pd)));
            CheckVR(ForAll([1..3],i->(b[i]=4 and IsOne(lambda[i])) or
                (b[i]=2 and not IsOne(lambda[i]))) and Length(Set(b))>1,
                "Theorem 6 invariant separates");
            AddSet(vr.distinctControls,[tag,Collected(b)]);
        fi;
    fi;

    if not IsSubgroup(Centre(p),r) or Exponent(r)>2 then return; fi;
    vr.centralElementary := vr.centralElementary+1;
    sd := RootsVR(k,4);
    CheckVR(Size(Group(sd))=Length(sd),"Lemma 1 fourth-root subgroup");
    odds := Filtered(RootsVR(n,4),x->not x in k);
    if Length(im)=Length(ni) and Length(Set(List(ir,Length)))=1
        and Length(ir[1])>Length(ni) and Length(RootsVR(m,4))=Length(RootsVR(n,4)) then
        vr.stepA := vr.stepA+1;
        CheckVR(ClosureGroup(Group(sd),d)=k and odds<>[]
            and ForAll(odds,x->Order(x)=4 and x^2 in k and not x^2 in d),"Lemma 1 Step A");
    fi;
    if odds=[] then return; fi;
    allclass2 := ForAll(third,IsTrivial);
    if allclass2 and not IsTrivial(ThirdVR(p)) then
        AddSet(vr.class3AllLinesClass2,tag);
    fi;
    ig := fail;
    for t in odds do
        vr.oddLifts := vr.oddLifts+1;
        CheckVR(ForAll(GeneratorsOfGroup(d),x->IsOne(Comm(t^2,x))),"Corollary G kills D");
        b := List(u,x->Comm(t^2,x));
        CheckVR(b[1]*b[2]=b[3],"Corollary G linear map");
        if ForAny(b,x->not IsOne(x)) then vr.betaNonzero := vr.betaNonzero+1; fi;
        for i in [1..3] do
            q := Comm(u[i],t);
            CheckVR(q in d and b[i] in r and b[i]=q^2*Comm(q,t)
                and (t^2 in Centre(gs[i]))=IsOne(b[i]),"Corollary G identity and equivalence");
            if IsTrivial(third[i]) and Length(ir[i])>Length(ni) then
                vr.class2Lines := vr.class2Lines+1;
                CheckVR(IsOne(b[i]),"local class-two upgrade of Theorem F");
            fi;
        od;
        if Length(Set(List(b,IsOne)))=2 then
            if ig=fail then ig := List(gs,IdGroup); fi;
            for i in [1..3] do for idx in [i+1..3] do
                if ig[i]=ig[idx] and IsOne(b[i])<>IsOne(b[idx]) then
                    AddSet(vr.betaSameTypeDifferentValue,[tag,ig[i],IdGroup(m)=IdGroup(n),
                        List(ig,x->x=ig[1])=[true,true,true],List(ir,Length)]);
                fi;
            od; od;
        fi;
        for z in odds do
            l := t^-1*z;
            if l in d then
                CheckVR(ForAll([1..3],i->Comm(z^2,u[i])=b[i]*Comm(l^2,u[i])),
                    "section 8 lift change");
            fi;
        od;
    od;
end;;

ScanVR := function(order,ids)
    local i,p,a,ab,ms,ns,m,n,d,gs;
    for i in ids do
        if ClockVR()-StartVR>240000 then
            Print("Budget reached before ambient ID ",[order,i],"; cumulative: ",vr,"\n");
            QUIT_GAP(0);
        fi;
        p := SmallGroup(order,i);
        ab := NaturalHomomorphismByNormalSubgroup(p,DerivedSubgroup(p)); a := Image(ab);
        if Exponent(a)<4 or Length(AbelianInvariants(a))<3 then continue; fi;
        ms := Set(List(GQuotients(a,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
        ns := Set(List(GQuotients(a,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
        for n in ns do
            gs := Filtered(MaximalSubgroups(p),x->IsSubgroup(x,n));
            for m in ms do
                d := Intersection(m,n);
                if Index(p,d)=16 then
                    if ClockVR()-StartVR>240000 then
                        Print("Budget reached during ambient ID ",[order,i],"; cumulative: ",vr,"\n");
                        QUIT_GAP(0);
                    fi;
                    PairVR(p,m,n,gs,d,[order,i]);
                fi;
            od;
        od;
    od;
    Print("Completed ",order," on ",Length(ids)," ambient IDs. Cumulative: ",vr,"\n");
end;;

if IsBoundGlobal("VR64Only") then
    ScanVR(64,[1..NrSmallGroups(64)]);
else
    ScanVR(16,[1..NrSmallGroups(16)]);
    ScanVR(32,[1..NrSmallGroups(32)]);
    ScanVR(128,[462,696,1015,1614,1615,1647,2162]);
    ScanVR(256,[320,318,3500,3704,6628,14172,14764,26979,53099]);
    ScanVR(64,[1..NrSmallGroups(64)]);
fi;
QUIT;
