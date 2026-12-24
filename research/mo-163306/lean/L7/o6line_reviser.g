SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Matrix rows here enumerate inputs of a single difference operator.
InSpan := function(x,S) return RankMat(S)=RankMat(Concatenation(S,[x])); end;;

# Mixed: the presence of z0 among rank-one outputs would split off z_i.
MixedL7 := function()
    local I,Z,E,zi,zj,A,D,x,y,p,q,m,good,split,matches;
    I:=AsList(GF(2)^3); Z:=IdentityMat(3,GF(2));
    zi:=Z[1]; zj:=Z[3]; E:=AsList(VectorSpace(GF(2), Z{[1,2]}));
    y:=[zi,0*zi,zj];
    good:=0; split:=0; matches:=0;
    for p in E do for q in E do
        D:=[p,q,0*zi];
        if RankMat(D)<2 then continue; fi;
        good:=good+1;
        m:=ForAny(I,x->x*y=zi+zj and IsZero(x*D));
        if m then split:=split+1; fi;
        Assert(0,not m);
    od; od;
    for D in Tuples(I,3) do
        if RankMat(D)<2 then continue; fi;
        A:=D+[zi,0*zi,0*zi];
        if ForAny(I,x->IsZero(x*D) and not IsZero(x[1])) and
           not InSpan(zi,D) then
            Assert(0,RankMat(A)=RankMat(D)+1 and
                (RankMat(D)+1)^2+RankMat(A)^2<RankMat(D)^2+(RankMat(A)+1)^2);
            split:=split+1;
        fi;
        if RankMat(A)=RankMat(D) then matches:=matches+1; fi;
    od;
    Print("Mixed: ",good," tiny Y cases; ",split,
          " split rows, ",matches," equal-rank rows\n");
end;;
MixedL7();;

# One full and dim F=4: q in Z controls the d-row on I.
# Test the recognizing incidence relation, independent of all offsets.
SmallL7 := function()
    local E,zi,zj,z0,b,B,a,c,o,Z,xi,xj,d0,d,p,r,s,q,
          h,j,y,tests,ranktwo,t,sec,tie,ch,eq,n,marked;
    E:=IdentityMat(6,GF(2)); zi:=E[1]; zj:=E[2]; z0:=zi+zj;
    b:=E[3]; B:=E[4]; c:=E[5]; o:=0*b;
    Z:=[o,zi,zj,z0];
    tests:=0; tie:=0; n:=0; marked:=0;
    for q in [zi,zj,z0] do
        for p in [o,b] do for r in [o,b] do
            xi:=p+q[2]*B; xj:=r+q[1]*B;
            d0:=[xi,xj,b];
            Assert(0, RankMat(d0)=2 and RankMat(d0+[zi,zj,o])=3);
            for a in Concatenation([E[6]],List(Z{[2..4]},x->x+b)) do
                for s in [o,b,B,b+B] do
                    h:=[zi,o,o,a]; j:=[o,zj,o,c]; y:=h+j;
                    d:=Concatenation(d0,[a+s]);
                    ranktwo:=Filtered([h,j,y,d,d+h,d+j,d+y],x->RankMat(x)=2);
                    Assert(0, h in ranktwo and j in ranktwo and
                        ForAll(ranktwo,x->x in [h,j,d+h]));
                    if Length(ranktwo)=3 then
                        tie:=tie+1;
                        Assert(0,RankMat(d)=3 and RankMat(d+y)=4);
                    elif a=E[6] then
                        Assert(0,RankMat(Concatenation(h,d))=4 and
                            RankMat(Concatenation(j,d))=5 and
                            RankMat(Concatenation(j,d+h))=5);
                        marked:=marked+1;
                    fi;
                    tests:=tests+1;
                od;
            od;
            # Both full: no k coefficient is possible for a rank-one column.
            # The same two-line test works for either output dimension.
            for sec in [zj,zi,z0,B] do
                if sec=q then continue; fi;
                d0:=[p+q[2]*sec,r+q[1]*sec,b];
                for t in [o,E[6],b] do
                    h:=[zi,o,o,c]; j:=[o,zj,o,c+t];
                    d:=Concatenation(d0,[E[6]]);
                    if IsZero(t) and sec=B then continue; fi;
                    if not IsZero(t) and not sec=B then continue; fi;
                    ch:=Set(Filtered(AsList(GF(2)^4),x->
                        RankMat([x*h,x*j,x*d])=1),x->
                        First([x*h,x*j,x*d],s->not IsZero(s)));
                    eq:=[b]; if q<>z0 then Add(eq,q); fi;
                    if sec<>B and sec<>z0 then Add(eq,sec); fi;
                    Assert(0,ch=Set(eq));
                    n:=n+1;
                od;
            od;
        od; od;
    od;
    Print("Small: ",tests," one-full tables, ",tie," third rank-two rows, ",
          marked," plane markers; ",
          n," two-full tables\n");
end;;
SmallL7();;

# Realize row tests in actual groups with elementary acted-on subgroup.
PcL7 := function()
    local a,c,G,g,i,j,k,M,T,o,bb,rows,r,S,t,q,n,X;
    bb:=IdentityMat(6,GF(2)); o:=0*bb[1]; n:=0;
    for q in [bb[1],bb[2],bb[1]+bb[2]] do
        for t in [bb[6],bb[3]+bb[1]] do
            rows:=[[bb[1],o,o,t],[o,bb[2],o,bb[5]],
                   [q[2]*bb[4],q[1]*bb[4],bb[3],t]];
            a:=GeneratorsOfGroup(FreeGroup(13)); c:=SingleCollector(a,2);
            for i in [1..3] do for j in [1..4] do
                X:=a[j+3];
                for k in [1..6] do
                    if not IsZero(rows[i][j][k]) then X:=X*a[k+7]; fi;
                od;
                SetConjugate(c,j+3,i,X);
            od; od;
            G:=GroupByRws(c); g:=Pcgs(G);
            M:=Subgroup(G,g{[4..13]}); T:=Subgroup(G,g{[1..3]});
            S:=Filtered(Elements(T),r->Index(M,Centralizer(M,r))=4);
            Assert(0, Size(G)=8192 and g[1] in S and g[2] in S and
                ForAll(S,r->r in [g[1],g[2],g[1]*g[3]]));
            if Length(S)=3 then
                Assert(0, Index(M,Centralizer(M,g[1]*g[2]*g[3]))=16);
            fi;
            n:=n+1;
        od;
    od;
    Print("PC: ",n," groups of order ",Size(G),"\n");
end;;
PcL7();;

# Saturated/rigid frame: two rank-two rows outside the natural
# hyperplane give a distinguished plane. Test all rank-one perturbations
# in a 3-by-4 rectangle and all pairs of distinct admissible extras.
SatL7 := function()
    local I,T,z1,z2,a,kappa,p,q,A,B,H,D,K,v,w,n,m,
          cols,o,t,extra,r;
    I:=IdentityMat(4,GF(2)); T:=IdentityMat(5,GF(2));
    z1:=T[1]; z2:=T[2]; a:=T[3]; o:=0*z1; kappa:=I[4];
    A:=[z1,o,o,a]; B:=[o,z2,o,a];
    K:=[I[1],I[2],kappa]; n:=0; m:=0; extra:=[];
    for p in AsList(GF(2)^3) do for q in AsList(GF(2)^4) do
        if IsZero(p) or IsZero(q) then continue; fi;
        H:=List(p,t->t*Concatenation(q,[Zero(GF(2))]));
        Add(H,T[5]);
        D:=H+A;
        if RankMat(D{[1..3]})<2 or RankMat((H+B){[1..3]})<2 then continue; fi;
        Assert(0,RankMat(H)=2 and RankMat(H+A+B)>=3);
        cols:=TransposedMat(H);
        Assert(0,Filtered(K,r->InSpan(r,cols))=[kappa]);
        Add(extra,H);
        n:=n+1;
    od; od;
    for v in extra do for w in extra do
        if RankMat((v+w){[1..3]})<2 then continue; fi;
        Assert(0,(v+w){[1..3]}<>(A+B){[1..3]});
        m:=m+1;
    od; od;
    Print("Sat: ",n," allowable extra rows, ",m,
          " compatible ordered pairs, no right-axis or sum failure\n");
end;;
SatL7();;

# On a recognized plane containing y, a single intersection with Z
# would have to occur a multiple of three times. Test the stronger
# individual profile, and the three possibilities for the combined rank.
PlaneL7 := function()
    local B,L,z1,z2,y,d,T,w,z,S,U,n,m,r;
    B:=IdentityMat(4,GF(2)); z1:=B[1]; z2:=B[2];
    L:=[z1,z2,z1+z2]; y:=[z1,z2,0*z1]; n:=0; m:=0;
    for d in Tuples(AsList(GF(2)^4),3) do
        if RankMat(d)<2 or RankMat(d+y)<2 then continue; fi;
        n:=n+1; T:=[y,d,d+y];
        if Length(Set(L,z->Number(T,w->InSpan(z,w))))=1 then
            m:=m+1;
            Assert(0,ForAll(T,w->Number(L,z->InSpan(z,w)) in [0,3]));
            r:=RankMat(Concatenation(y,d));
            Assert(0,ForAll([d,d+y],w->RankMat(w) in [r,r-2]));
        fi;
    od;
    Print("Rigid plane: ",n," tables; ",m," survive the common-incidence test\n");
end;;
PlaneL7();;
QUIT;
