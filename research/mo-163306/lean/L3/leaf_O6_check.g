SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# For each X >= E the fixed-index bound on P/E gives m(X)=|E|^2.
# Tight preimages generate H_X, then centralize it to get K_X.
O6Check := function(mode)
    local a,c,P,n,g,E,M,N,D,G,h,H,B,C,I,A,HM,HH,KK,R,W,U,S,Z,F,
        f,L,tight,cd,ea,par,ext,TM,TN,k,t,y,dirs,images,i,j,vals;
    if mode="mixed" then
        # The L2 review control: h0,h1,h2,h2^2,k,c,d,w,z1,z2.
        n:=10; a:=GeneratorsOfGroup(FreeGroup(n)); c:=SingleCollector(a,2);
        SetPower(c,3,a[4]);
        SetConjugate(c,8,1,a[8]*a[9]*a[10]);
        SetConjugate(c,8,2,a[8]*a[9]); SetConjugate(c,7,2,a[7]*a[9]);
        SetConjugate(c,5,2,a[5]*a[10]);
        SetConjugate(c,8,3,a[8]*a[10]); SetConjugate(c,6,3,a[6]*a[10]);
        SetConjugate(c,5,3,a[5]*a[6]); SetConjugate(c,5,4,a[5]*a[10]);
        P:=GroupByRws(c); g:=Pcgs(P);
        h:=g{[1..3]}; y:=Product(h); t:=y; k:=g[5];
        E:=Subgroup(P,g{[5..n]}); D:=E; Z:=Subgroup(P,g{[9,10]});
    else
        # t,t^2,h0,h1,y,k,u,w,x1,x2,z1,z2,c,p[,r].
        n:=14;
        if mode="s1" then n:=15; fi;
        a:=GeneratorsOfGroup(FreeGroup(n)); c:=SingleCollector(a,2);
        SetPower(c,1,a[2]);
        SetConjugate(c,6,1,a[6]*a[7]); SetConjugate(c,7,1,a[7]*a[14]);
        SetConjugate(c,6,2,a[6]*a[14]);
        if mode="s1" then
            SetConjugate(c,9,1,a[9]*a[15]);
            SetConjugate(c,6,5,a[6]*a[13]*a[14]);
        else
            SetConjugate(c,9,1,a[9]*a[11]);
        fi;
        SetConjugate(c,8,3,a[8]*a[11]*a[12]);
        SetConjugate(c,6,4,a[6]*a[13]); SetConjugate(c,8,4,a[8]*a[11]);
        SetConjugate(c,9,4,a[9]*a[11]);
        SetConjugate(c,9,5,a[9]*a[11]); SetConjugate(c,10,5,a[10]*a[12]);
        P:=GroupByRws(c); g:=Pcgs(P);
        t:=g[1]; y:=g[5]; h:=[g[3],g[4],g[3]*g[4]*y]; k:=g[6];
        E:=Subgroup(P,g{[6..n]}); D:=ClosureGroup(E,y); Z:=Subgroup(P,g{[11,12]});
    fi;
    M:=ClosureGroup(D,Subgroup(P,h{[1,2]})); N:=ClosureGroup(D,t);
    G:=List(h,x->ClosureGroup(N,x));
    Assert(0,Size(P)=2^n and Intersection(M,N)=D and IsNormal(P,M) and IsNormal(P,N)
        and IsCyclic(P/M) and IsElementaryAbelian(P/N) and Index(P,M)=4 and Index(P,N)=4);
    Assert(0,IsNormal(P,E) and IsElementaryAbelian(E));
    f:=NaturalHomomorphismByNormalSubgroup(P,E);
    L:=List(AllSubgroups(Image(f)),V->PreImage(f,V));
    Assert(0,ForAll(L,V->Index(V,E)<=Index(E,Centralizer(E,V))));
    tight:=Filtered(L,V->Index(V,E)=Index(E,Centralizer(E,V)));
    cd:=function(X)
        local J,Y;
        J:=E;
        for Y in tight do if IsSubset(X,Y) then J:=ClosureGroup(J,Y); fi; od;
        Assert(0,Size(J)*Size(Centralizer(X,J))=Size(E)^2);
        return [J,Centralizer(X,J)];
    end;
    A:=cd(D)[1]; HM:=cd(M)[1]; C:=cd(M)[2]; H:=cd(N)[1]; B:=cd(N)[2];
    HH:=List(G,X->cd(X)[1]); KK:=List(G,X->cd(X)[2]); I:=Intersection(C,B);
    Assert(0,A=E and HM=ClosureGroup(E,h[1]) and H=ClosureGroup(E,t^2)
        and HH=List(h,x->ClosureGroup(H,x)) and KK[1]=I and Length(Set(KK))=3);
    Assert(0,CommutatorSubgroup(I,Group(y))=Z and Index(B,Intersection(KK))=8);
    ea:=ClosureGroup(M,H);
    par:=List(h,x->x in ea);
    ext:=List(HH,J->Number(AsList(J),x->not x in H and x^2=One(P)));
    Assert(0,ForAll([1..3],l->(h[l]*t^2 in ea)=par[l]));
    F:=CommutatorSubgroup(I,D); TM:=CommutatorSubgroup(C,M); TN:=CommutatorSubgroup(B,N);
    Assert(0,ForAll([1..3],l->CommutatorSubgroup(KK[l],G[l])=TN));
    R:=Centre(P); W:=Centre(N); U:=Centre(M); S:=Centre(D);
    Assert(0,Index(W,R)=2 and ForAll(G,X->Centralizer(W,X)=R));
    if mode="mixed" then
        Assert(0,par=[true,true,false] and ext[3]=0 and ext[1]>0);
        Assert(0,Size(F)=1 and Size(CommutatorSubgroup(I,M))=2 and TM=TN and TN=Z);
    elif mode="s1" then
        Assert(0,Index(S,U)=2 and Index(D,A)=2 and F=Z and Size(TM)=16 and Size(TN)=16);
        Assert(0,Index(C,Centralizer(C,y))=8 and Index(B,Centralizer(B,y))=4);
        Assert(0,Comm(k,h[3])=Comm(k,t^2) and not Comm(k,h[2]) in TN);
        Assert(0,Index(E,Centralizer(E,h[3]*t^2))=2 and Index(E,Centralizer(E,h[2]*t^2))=4);
        Assert(0,ForAll(RightCoset(H,y),x->not Comm(k,x) in TN));
    else
        Assert(0,par=[true,true,true] and Index(U,R)=2 and Index(S,U)=4 and k in S);
        Assert(0,F=Z and TM<>TN and Size(TM)=8 and Size(TN)=8 and Intersection(TM,TN)=F);
        Assert(0,IsSubset(R,TM) and IsSubset(R,TN) and Comm(k,t^2)=Comm(Comm(k,t),t));
        Assert(0,Comm(k,h[2])=Comm(k,h[3]) and not Comm(k,h[2]) in TN);
        Assert(0,IsElementaryAbelian(M/A) and IsAbelian(P/A) and Exponent(P/A)=4);
        Assert(0,ForAll([2,3],i->IsElementaryAbelian(ClosureGroup(KK[i],Group(h[i],t^2)))
            and Size(ClosureGroup(KK[i],Group(h[i],t^2)))=Size(E)));
        # The three directions of the special plane, with all input values.
        dirs:=[h[2],h[3],h[2]*h[3]];
        images:=List(dirs,d->CommutatorSubgroup(C,Group(d)));
        Assert(0,ForAll(images,X->Size(X)=4) and Size(Intersection(images))=1);
        for i in [1..3] do
            for j in Difference([1..3],[i]) do
                vals:=CommutatorSubgroup(Centralizer(C,dirs[i]),Group(dirs[j]));
                Assert(0,Size(vals)=2 and Size(Intersection(vals,images[i]))=1
                    and ClosureGroup(images[i],vals)=TM);
            od;
        od;
        Assert(0,not Comm(k,t^2) in F and CommutatorSubgroup(C,D)=F
            and CommutatorSubgroup(B,D)=F and IsSubset(Centralizer(E,D),Group(k,g[8])));
    fi;
    Print("order=",Size(P)," subgroups(P/E)=",Length(L)," even=",par,
          " exterior top involutions=",ext," [S:U]=",Index(S,U),
          " |F,TM,TN,intersection|=",List([F,TM,TN,Intersection(TM,TN)],Size),"\n");
end;;
O6Check("mixed");
O6Check("s1");
O6Check("s2");

# From research\mo-163306, use the L2 q=4 control (not a witness).
Read("lean/L2/yes_leaf_O6/cand_12.g");;
O6Plane := function(data)
    local P,M,N,D,G,h,g,E,S,B,C,I,H,Hm,Y,top,bottom,ext,even,L,cd,f,all,X;
    P:=data[1]; M:=data[2]; N:=data[3]; h:=data[4];
    g:=Pcgs(P); E:=Subgroup(P,g{[6..13]}); D:=Intersection(M,N);
    G:=List(h,x->ClosureGroup(N,x));
    f:=NaturalHomomorphismByNormalSubgroup(P,E);
    all:=List(AllSubgroups(Image(f)),V->PreImage(f,V));
    Assert(0,IsElementaryAbelian(E) and ForAll(all,V->Index(V,E)<=Index(E,Centralizer(E,V))));
    L:=Filtered(all,V->Index(V,E)=Index(E,Centralizer(E,V)));
    cd:=function(Y)
        local J,V;
        J:=E;
        for V in L do if IsSubset(Y,V) then J:=ClosureGroup(J,V); fi; od;
        Assert(0,Size(J)*Size(Centralizer(Y,J))=Size(E)^2);
        return J;
    end;
    H:=cd(N); Hm:=cd(M); B:=Centralizer(N,H); C:=Centralizer(M,Hm);
    I:=Intersection(C,B); S:=Centre(D);
    top:=List(G,cd); bottom:=List([1..3],i->Centralizer(G[i],top[i]));
    even:=List(h,x->x in ClosureGroup(M,H));
    ext:=List(top,J->Number(AsList(J),x->not x in H and x^2=One(P)));
    Print("q=4 order=",Size(P)," [S:U]=",Index(S,Centre(M)),
        " even=",even," exterior top involutions=",ext,
        " |A,Hm,H|=", List([cd(D),Hm,H],Size),"\n");
    Assert(0,cd(D)=E and Index(Hm,E)=4 and Index(H,E)=4 and Index(H,Intersection(H,D))=2);
    Assert(0,Length(Set(bottom))=3 and IsSubset(B,S) and ClosureGroup(S,I)=B);
    Assert(0,even=[false,true,true] and ext[1]=0);
    for X in [2,3] do
        Y:=Intersection(Hm,G[X]);
        Assert(0,Index(Y,E)=2 and IsSubset(top[X],Y) and IsSubset(bottom[X],I));
    od;
end;;
O6Plane(O6Mark12());
Print("O6 controls passed\n");
QUIT;
