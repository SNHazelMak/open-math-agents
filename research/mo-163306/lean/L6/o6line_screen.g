SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Common Frattini image and nonzero commutator on a small module.
FrattiniTest := function()
    local a, c, g, P, I, Y, B, C, M, N, G, J, X, i;
    a:=GeneratorsOfGroup(FreeGroup(9)); c:=SingleCollector(a,2);
    SetPower(c,1,a[2]);
    for i in [6..8] do SetConjugate(c,i,1,a[i]*a[i+1]); od;
    for i in [6..7] do SetConjugate(c,i,2,a[i]*a[i+2]); od;
    P:=GroupByRws(c); g:=Pcgs(P);
    I:=Subgroup(P,g{[6..9]}); Y:=ClosureGroup(I,g[1]);
    B:=ClosureGroup(I,g[3]); C:=ClosureGroup(I,g[4]);
    M:=ClosureGroup(Y,Group(g[4],g[5])); N:=ClosureGroup(Y,g[3]);
    G:=ClosureGroup(N,g[5]);
    J:=CommutatorSubgroup(I,FrattiniSubgroup(Y));
    Assert(0,Size(J)=4 and Size(Y)=64);
    for X in [[M,C],[N,B],[G,I]] do
        Assert(0,CommutatorSubgroup(X[2],FrattiniSubgroup(X[1]))=J);
    od;
    Print("Frattini: |Y|=",Size(Y)," |J|=",Size(J),"\n");
end;;
FrattiniTest();;

# Test all complements in the mixed transfer for tiny central tensors.
# A is the d row on I_0, rank-one map u is the h_i row.
# Only d and h_i+d need to be tested to have domain dimension two.
MixedTest := function()
    local V, n, rho, A, u, bad, good, total, xi, yi, v, a, b, sep;
    V:=Elements(GF(2)^3); n:=0; good:=0; bad:=0; total:=0;
    u:=NullMat(3,3,GF(2)); u[1,1]:=One(GF(2)); sep:=0;
    for A in Tuples(V,3) do
        for rho in [0,1] do
            # Ranks on h_i, d, h_i+d in M; y, d, y+d in N.
            a:=RankMat(A); b:=RankMat(A+u);
            xi:=[2,a+rho,b+1-rho]; yi:=[2,a,b+1];
            if Minimum(Concatenation(xi,yi))<2 then continue; fi;
            n:=n+1;
            if rho=1 and a=2 and ForAny(V,l->not IsZero(l[1]) and RankMat([u*l,A*l])=1) then
                Assert(0,RankMat(Concatenation(A,[u[1]]))=3);
                sep:=sep+1;
            fi;
            for v in [0,1] do
                # y^v*d*e^eps with [k,-] in F requires eps=v and rho=v.
                if rho=v and (v=0 and a=2 or v=1 and b+1=2) then
                    good:=good+1;
                    if v=1 then bad:=bad+1; fi;
                fi;
            od;
            if SortedList(xi)=SortedList(yi) then total:=total+1; fi;
        od;
    od;
    Assert(0,bad=0 and good>0);
    Print("Mixed: ",n," local tensors; ",total," rank matches; ",
          good," rank-two F returns, bad=",bad," separated=",sep,"\n");
end;;
MixedTest();;

# Rank-plane recognition with |Y|=4: x1,x2,v,k right inputs; z1,z2,b,...
# are output basis vectors.  In the special case the d row on I has
# rank two, as does its sum with y.  For F=F* c=b; otherwise c, b
# are independent modulo Z.  The last column must escape F* for F=F*.
PlaneTest := function()
    local V, W, z1, z2, b, c, r, h1, h2, y, d, p, q,
          x, err, num, a, zero, J, t, caseNo, choices;
    W:=IdentityMat(5,GF(2)); z1:=W[1]; z2:=W[2]; b:=W[3]; zero:=0*b;
    V:=AsList(VectorSpace(GF(2),W{[1,2,3]}));
    for caseNo in [0,1,2] do
        num:=0; err:=0;
        if caseNo=0 then
            # p=0: use b as the first outside axis; here d(v) is in Z.
            h1:=[z1,zero,zero,z2]; h2:=[zero,z2,zero,z1];
            V:=AsList(VectorSpace(GF(2),W{[1,2]}));
        else
            V:=AsList(VectorSpace(GF(2),W{[1,2,3]}));
            if caseNo=1 then c:=b; else c:=W[4]; fi;
            h1:=[z1,zero,zero,c]; h2:=[zero,z2,zero,c];
        fi;
        y:=h1+h2;
        if caseNo=0 then choices:=Difference(V,[zero]); else choices:=[b]; fi;
        for x in choices do for p in V do for q in V do
            if RankMat([p,q,x])<>2 or RankMat([p+z1,q+z2,x])<>2 then continue; fi;
            for r in AsList(GF(2)^5) do
                if r in V or (caseNo=2 and r+c in V) then continue; fi;
                d:=[p,q,x,r];
                J:=[h1,h2,y];
                for t in J do for a in [d,d+h1,d+h2,d+y] do
                    num:=num+1;
                    if RankMat(a)=2 and RankMat(a+t)=2 and
                        RankMat(Concatenation(a,t))=RankMat(Concatenation(h1,h2))
                    then err:=err+1; fi;
                od; od;
            od;
        od; od; od;
        Print("Planes case ",caseNo,": ",num," comparisons, failures ",err,"\n");
        Assert(0,num>0 and err=0);
    od;
end;;
PlaneTest();;

UnequalRanks := function()
    local V, z1,z2,b,p,q,n, W;
    V:=AsList(GF(2)^4); W:=IdentityMat(4,GF(2)); z1:=W[1]; z2:=W[2];
    n:=0;
    for b in V do for p in V do for q in V do
        if RankMat([p,q,b])=2 and RankMat([p+z1,q+z2,b])=3 then
            n:=n+1;
            Assert(0,RankMat([p+z1,q,b])>=2 and RankMat([p,q+z2,b])>=2);
        fi;
    od; od; od;
    Print("Unequal ranks: ",n," rows, no additional rank-two lift\n");
end;;
UnequalRanks();;

# Small transfer: y is the first row, h_1 and h_2 map to
# arbitrary distinct nonzero rows, and d is the second basis vector.
SmallEven := function()
    local V,T,a,b,c,d,img,terms,full,tries,hit,zero;
    V:=AsList(GF(2)^3); T:=Filtered(V,v->IsZero(v[3]));
    zero:=0*V[1]; tries:=0; hit:=0;
    for a in T do for b in V do for c in V do for d in V do
        if b in T and c in T and d in T then continue; fi;
        img:=[b+c,d,b+c+d]; terms:=Number(img,v->v=a);
        full:=Number([b,c],v->v<>a);
        tries:=tries+1;
        if terms<full then continue; fi;
        if b in T and c in T then
            Assert(0,b in [a,zero] and c in [a,zero]);
        elif terms>=2 then
            Assert(0,ForAll(img,v->v in [a,zero]));
        else
            Assert(0,terms=1 and full=1 and not img[1] in T);
        fi;
        hit:=hit+1;
    od; od; od; od;
    Print("Small even: ",tries," quotient maps; ",hit," passed terminal count\n");
end;;
SmallEven();;

OneFull := function()
    local W,z1,z2,c,d,q,p,a,r,h1,h2,F,Z,b,rows,other,tot,ns,diag;
    W:=IdentityMat(4,GF(2)); z1:=W[1]; z2:=W[2]; c:=W[4];
    F:=AsList(VectorSpace(GF(2),W{[1,2,3]})); Z:=VectorSpace(GF(2),W{[1,2]});
    tot:=0; diag:=0; ns:=0;
    for b in Difference(AsList(Z),[0*z1]) do
    for a in [z1,z1+z2] do
        h1:=[z1,0*z1,0*z1,c]; h2:=[0*z1,z2,0*z1,a];
        for p in F do for q in F do
            if RankMat([p,q,b])<>2 or RankMat([p+z1,q+z2,b])<>3 then continue; fi;
            for r in F do
                d:=[p,q,b,r];
                rows:=Filtered([h1,h2,h1+h2,d,d+h1,d+h2,d+h1+h2],x->RankMat(x)=2);
                tot:=tot+1;
                if b=z1 then
                    diag:=diag+1;
                    Assert(0,ForAll(rows,x->RankMat(Concatenation(x,[z1]))=2));
                elif Length(rows)>2 then
                    ns:=ns+1;
                    other:=Filtered(rows,x->ForAll(rows,y->RankMat(Concatenation(x,y))<=3));
                    Assert(0,other=[h2]);
                else
                    Assert(0,rows=[h1,h2]);
                fi;
            od;
        od; od;
    od; od;
    Print("One full: ",tot," tables; fixed line=",diag,", unique intersection row=",ns,"\n");
end;;
OneFull();;

TwoFull := function()
    local W,z1,z2,b,a,c,V,x,y,h1,h2,d,R,forms,psi,n,multi;
    W:=IdentityMat(5,GF(2)); z1:=W[1]; z2:=W[2]; b:=W[3]; a:=W[4]; c:=W[5];
    V:=AsList(VectorSpace(GF(2),W{[1,2,3]}));
    h1:=[z1,0*b,0*b,c]; h2:=[0*b,z2,0*b,c];
    n:=0;
    for x in V do for y in V do
        if RankMat([x,y,b])<>2 or RankMat([x+z1,y+z2,b])<>2 then continue; fi;
        d:=[x,y,b,a]; n:=n+1;
        forms:=List(AsList(GF(2)^5),l->[h1*l,h2*l,d*l]);
        multi:=[];
        for psi in AsList(GF(2)^4) do
            if IsZero(psi) then continue; fi;
            R:=Filtered(forms,S->ForAll(S,w->IsZero(w) or w=psi));
            if Length(R)>=4 then
                Add(multi,psi);
                Assert(0,Length(R)=4 and ForAll(R,S->S[1]=S[2]));
            fi;
        od;
        Assert(0,multi=[IdentityMat(4,GF(2))[4]]);
    od; od;
    Print("Two full: ",n," tables; unique repeated right coordinate\n");
end;;
TwoFull();;

# K(T)=annihilator of scalar forms of rank at most one.  The common
# block U consists of two scalar slices; the other three coordinates
# are private to each tensor.  Test both a split and a nonsplit U.
DualTest := function()
    local ker, P, X, Y, U, m, n, s, i, j, b, c, G, args, R, z, x, count;
    ker:=function(slices)
        local v, W, L;
        W:=AsList(GF(2)^Length(slices));
        L:=Filtered(W,v->RankMat(Sum([1..Length(v)],i->v[i]*slices[i]))<=1);
        return Filtered(W,v->ForAll(L,l->IsZero(l*v)));
    end;
    count:=0;
    for U in [[[[1,0],[0,0]],[[0,0],[0,1]]],
               [[[1,0],[0,1]],[[1,1],[1,0]]]] do
        for b in AsList(GF(2)^2) do
            m:=List([1..5],i->NullMat(3,4,GF(2)));
            for i in [1,2] do for j in [1,2] do
                m[i][j]{[1,2]}:=U[i][j]*One(GF(2));
            od; od;
            n:=StructuralCopy(m);
            m[3][3,3]:=One(GF(2)); m[4][3,4]:=One(GF(2));
            m[5][1,4]:=One(GF(2)); m[5][2,4]:=One(GF(2));
            n[3][2,3]:=One(GF(2)); n[4][3,4]:=One(GF(2));
            n[5][3,3]:=One(GF(2)); n[5][3]{[1,2]}:=b;
            X:=ker(m); Y:=ker(n);
            Assert(0,IsSubset(Y,X));
            # Realize each bilinear map as commutators of two elementary
            # subgroups in an actual class-two 2-group, and read it back.
            for R in [m,n] do
                args:=GeneratorsOfGroup(FreeGroup(12)); c:=SingleCollector(args,2);
                for i in [1..3] do for j in [1..4] do
                    x:=args[j+3];
                    for s in [1..5] do
                        if not IsZero(R[s][i,j]) then x:=x*args[s+7]; fi;
                    od;
                    SetConjugate(c,j+3,i,x);
                od; od;
                P:=GroupByRws(c); G:=Pcgs(P);
                for i in [1..3] do for j in [1..4] do
                    z:=ExponentsOfPcElement(G,Comm(G[3+j],G[i]));
                    Assert(0,z{[8..12]}*One(GF(2))=List(R,A->A[i,j]));
                od; od;
                count:=count+1;
            od;
        od;
    od;
    Print("Dual: ",count," group tensors; all inclusions passed\n");
end;;
DualTest();;

# Mixed centralizer calculation: p,p',q,b,l1,l2,k,x,s1,s2,s3,a.
# A/E has order 16, 32, 64.  The optional fifth generator interacts
# with b, not D0; only the last pair increases D0'.
CentralizerTest := function()
    local v,c,P,g,i,A,D0,H,J,E,q,x;
    for i in [4..6] do
        v:=GeneratorsOfGroup(FreeGroup(12)); c:=SingleCollector(v,2);
        SetConjugate(c,2,1,v[2]*v[9]); SetConjugate(c,4,3,v[4]*v[10]);
        SetConjugate(c,5,4,v[5]*v[11]); SetConjugate(c,6,5,v[6]*v[11]);
        SetConjugate(c,8,7,v[8]*v[12]);
        P:=GroupByRws(c); g:=Pcgs(P); q:=g[3]; x:=g[8];
        A:=Subgroup(P,g{Concatenation([1..i],[7,9,10,11,12])});
        H:=ClosureGroup(A,x); E:=Centre(A); D0:=Centralizer(A,q);
        J:=Centralizer(H,q);
        Assert(0,Index(A,E)=2^i and Index(A,D0)=2 and J=ClosureGroup(D0,x));
        Assert(0,Index(DerivedSubgroup(J),DerivedSubgroup(D0))=2);
        Assert(0,Size(DerivedSubgroup(D0))=2 or Index(A,E)>=64);
        Print("Centralizer: [A:E]=",Index(A,E)," |D0'|=",Size(DerivedSubgroup(D0)),"\n");
    od;
end;;
CentralizerTest();;

# Three independent commutator lines with their partners, plus a fourth
# commuting direction; correction by k centralizes x on the first pairs.
PairTest := function()
    local v,c,i,g,P,A,E,x,k,B,correct,adj;
    v:=GeneratorsOfGroup(FreeGroup(15)); c:=SingleCollector(v,2);
    for i in [1..4] do
        SetConjugate(c,2*i,2*i-1,v[2*i]*v[10+i]);
    od;
    for i in [1,4,5,9] do SetConjugate(c,10,i,v[10]*v[15]); od;
    P:=GroupByRws(c); g:=Pcgs(P); k:=g[9]; x:=g[10];
    A:=Subgroup(P,g{Concatenation([1..9],[11..15])}); E:=Centre(A);
    correct:=function(u) if Comm(u,x)=One(P) then return u; fi; return u*k; end;
    adj:=List(g{[1..6]},correct);
    Assert(0,ForAll(adj,u->Comm(u,x)=One(P)));
    for i in [1..3] do
        Assert(0,Comm(adj[2*i-1],adj[2*i])=g[10+i]);
    od;
    B:=ClosureGroup(E,Group(g{[1,3,5,7]}));
    Assert(0,IsAbelian(B) and Index(B,E)=16 and Index(A,E)=256);
    Print("Pair correction: [A:E]=",Index(A,E)," [B:E]=",Index(B,E),"\n");
end;;
PairTest();;
QUIT;
