SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Reviewer screen for leaf_O6_line_evenEven_s1_big_draft.md, setup facts and (2),
# on the L3 s1/s2 controls (not witnesses; same construction as L3/leaf_O6_check.g).
Screen := function(mode)
    local a,c,P,n,g,E,M,N,D,G,h,H,B,C,I,A,HM,HH,KK,R,W,U,S,Z,F,f,L,tight,cd,
          TM,TN,k,t,y,e,av,ks,zs,lam,i,ok,u,x,par,Y,V;
    n:=14; if mode="s1" then n:=15; fi;
    a:=GeneratorsOfGroup(FreeGroup(n)); c:=SingleCollector(a,2);
    SetPower(c,1,a[2]);
    SetConjugate(c,6,1,a[6]*a[7]); SetConjugate(c,7,1,a[7]*a[14]);
    SetConjugate(c,6,2,a[6]*a[14]);
    if mode="s1" then
        SetConjugate(c,9,1,a[9]*a[15]); SetConjugate(c,6,5,a[6]*a[13]*a[14]);
    else
        SetConjugate(c,9,1,a[9]*a[11]);
    fi;
    SetConjugate(c,8,3,a[8]*a[11]*a[12]);
    SetConjugate(c,6,4,a[6]*a[13]); SetConjugate(c,8,4,a[8]*a[11]);
    SetConjugate(c,9,4,a[9]*a[11]);
    SetConjugate(c,9,5,a[9]*a[11]); SetConjugate(c,10,5,a[10]*a[12]);
    P:=GroupByRws(c); g:=Pcgs(P);
    t:=g[1]; e:=t^2; y:=g[5]; h:=[g[3],g[4],g[3]*g[4]*y];
    E:=Subgroup(P,g{[6..n]}); D:=ClosureGroup(E,y);
    M:=ClosureGroup(D,Subgroup(P,h{[1,2]})); N:=ClosureGroup(D,t);
    G:=List(h,x->ClosureGroup(N,x));
    f:=NaturalHomomorphismByNormalSubgroup(P,E);
    L:=List(AllSubgroups(Image(f)),V->PreImage(f,V));
    tight:=Filtered(L,V->Index(V,E)=Index(E,Centralizer(E,V)));
    cd:=function(X) local J,Y;
        J:=E; for Y in tight do if IsSubset(X,Y) then J:=ClosureGroup(J,Y); fi; od;
        return [J,Centralizer(X,J)]; end;
    A:=cd(D)[1]; HM:=cd(M)[1]; C:=cd(M)[2]; H:=cd(N)[1]; B:=cd(N)[2];
    HH:=List(G,X->cd(X)[1]); KK:=List(G,X->cd(X)[2]); I:=Intersection(C,B);
    R:=Omega(Centre(P),2,1); W:=Omega(Centre(N),2,1); U:=Omega(Centre(M),2,1);
    F:=CommutatorSubgroup(I,D); TM:=CommutatorSubgroup(C,M); TN:=CommutatorSubgroup(B,N);
    Z:=CommutatorSubgroup(I,Group(y));
    # setup facts
    Assert(0,CommutatorSubgroup(E,P)<=I);
    Assert(0,IsSubset(I,TM) and IsSubset(I,TN) and CommutatorSubgroup(I,M)=F and IsSubset(TN,F));
    Assert(0,ForAll(KK,K->IsSubset(K,TN)) and ForAll(h,x->ForAll(GeneratorsOfGroup(TN),z->Comm(z,x)=One(P))));
    Assert(0,ForAll(G,X->CommutatorSubgroup(TN,X)=CommutatorSubgroup(TN,N)));
    Assert(0,IsSubset(U,Intersection(I,Centre(M))) and IsSubset(I,U));
    if mode="s1" then
        Assert(0,Centralizer(E,D)=ClosureGroup(U,W) and Intersection(Centralizer(C,D),C)=U);
    fi;
    Assert(0,ForAll(GeneratorsOfGroup(P),x->Comm(t,x) in A) and e in H and not e in A);
    # a=[k,e] independent of k in C-I, central, in T_N; (2) first part for every k.
    ks:=Filtered(AsList(C),x->not x in I);
    av:=Set(ks,x->Comm(x,e));
    zs:=List(h,x->Comm(Filtered(AsList(W),w->not w in R)[1],x));
    Assert(0,Length(av)=1 and av[1] in R and av[1] in TN and av[1]<>One(P));
    Assert(0,ForAll(ks,x->ForAll([2,3],i->not Comm(x,h[i]) in Group(zs[i]))));
    # (2) second part, conditional form: if h_iA has no involution then c_i in a<z_i>.
    for i in [2,3] do
        if ForAll(RightCoset(A,h[i]),x->x^2<>One(P)) then
            Assert(0,ForAll(ks,x->Comm(x,h[i]) in RightCoset(Group(zs[i]),av[1])));
        fi;
    od;
    # parity character of u in U-R on N
    u:=Filtered(AsList(U),x->not x in R)[1];
    Assert(0,ForAll(AsList(N),x->(Comm(u,x)=One(P))=(x^2 in M)));
    Print(mode," setup screen passed |F,TM,TN|=",List([F,TM,TN],Size),
      " [D:A]=",Index(D,A)," inv in h_iA=",List([2,3],i->Number(RightCoset(A,h[i]),x->x^2=One(P))),"\n");
end;;
Screen("s1");
Screen("s2");
QUIT;
