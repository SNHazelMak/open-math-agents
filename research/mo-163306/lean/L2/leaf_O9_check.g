SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c4/test1/lib.g");;

# The index-two argument giving S <= K_N, with L strictly larger than H_D.
O9Middle := function()
    local a,c,N,D,p,n,d,H,K,A,L,S;
    # t, t^2, x, e1,e2,f1,f2,z1,z2
    a:=GeneratorsOfGroup(FreeGroup(9));
    c:=SingleCollector(a,2);
    SetPower(c,1,a[2]);
    SetConjugate(c,4,1,a[4]*a[6]); SetConjugate(c,5,1,a[5]*a[7]);
    SetConjugate(c,6,1,a[6]*a[8]); SetConjugate(c,7,1,a[7]*a[9]);
    SetConjugate(c,4,2,a[4]*a[8]); SetConjugate(c,5,2,a[5]*a[9]);
    SetConjugate(c,4,3,a[4]*a[9]); SetConjugate(c,5,3,a[5]*a[8]*a[9]);
    N:=GroupByRws(c); a:=Pcgs(N); D:=Subgroup(N,a{[3..9]});
    Assert(0,Size(N)=512 and IsNormal(N,D) and IsCyclic(N/D) and Index(N,D)=4);
    p:=Polar4(N); n:=CD4(p,N); d:=CD4(p,D);
    H:=Sub4(p,n.H); K:=Sub4(p,n.K); A:=Sub4(p,d.H);
    L:=Intersection(H,D); S:=Soc2(D);
    Assert(0,n.m=d.m and Index(H,A)=4 and Index(H,L)=2 and Index(L,A)=2);
    Assert(0,IsSubset(K,S) and Centralizer(D,L)=K);
    Print("middle: |N|=",Size(N)," m(N)=m(D)=",n.m,
          " |H_D|,|L|,|H_N|,|S|,|K_N|=",List([A,L,H,S,K],Size),"\n");
end;;

# Models for the parity argument alone. Vary the parity of two CD lifts.
O9Parity := function(i,j)
    local a,c,P,M,N,D,G,p,n,g,H,K,Hs,Ks,J,W,U,S,R,even,e,k,x;
    # v1,v2,t,t^2,w,u1,u2,z1=t^4,z2
    a:=GeneratorsOfGroup(FreeGroup(9));
    c:=SingleCollector(a,2);
    SetPower(c,3,a[4]); SetPower(c,4,a[8]);
    SetConjugate(c,5,1,a[5]*a[8]); SetConjugate(c,5,2,a[5]*a[9]);
    for k in [1..3] do
        if [i,j,1][k]=1 then
            SetConjugate(c,6,k,a[6]*a[8]); SetConjugate(c,7,k,a[7]*a[9]);
        fi;
    od;
    P:=GroupByRws(c); a:=Pcgs(P);
    M:=Subgroup(P,a{[1,2,5,6,7,8,9]}); N:=Subgroup(P,a{[3..9]});
    D:=Intersection(M,N);
    Assert(0,Size(P)=512 and IsNormal(P,M) and IsNormal(P,N) and IsCyclic(P/M)
        and IsElementaryAbelian(P/N) and Index(P,M)=4 and Index(P,N)=4
        and ClosureGroup(M,N)=P);
    G:=List([a[1],a[2],a[1]*a[2]],x->ClosureGroup(N,x));
    W:=Soc2(N); U:=Soc2(M); S:=Soc2(D); R:=Soc2(P);
    Assert(0,IsSubset(D,W) and Index(W,R)=2 and ForAll(G,x->Centralizer(W,x)=R));
    p:=Polar4(P); n:=CD4(p,N); g:=List(G,x->CD4(p,x));
    H:=Sub4(p,n.H); K:=Sub4(p,n.K);
    Hs:=List(g,x->Sub4(p,x.H)); Ks:=List(g,x->Sub4(p,x.K));
    Assert(0,ForAll(g,x->x.m=n.m) and ForAll(Hs,x->Intersection(x,N)=H and Index(x,H)=2));
    Assert(0,Length(Set(Ks))=1 and Index(K,Ks[1])=2 and ClosureGroup(Ks[1],W)=K);
    Assert(0,Index(H,Intersection(H,D))=2 and IsSubset(K,S));
    J:=Centralizer(P,Ks[1]); even:=ClosureGroup(M,H);
    Assert(0,Intersection(J,N)=H and Index(J,H)=4 and ForAll(Hs,x->IsSubset(J,x)));
    e:=List(Hs,x->IsSubset(even,x));
    Assert(0,e=[i=0,j=0,i=j] and true in e);
    Assert(0,IsSubset(Ks[1],U));
    if U<>R then Assert(0,ForAll(e,x->x)); fi;
    if ForAll(e,x->x) then
        Assert(0,ClosureGroup(D,Intersection(J,M))=M and Intersection(S,Ks[1])=U
            and Index(S,U)=2);
    else Assert(0,U=R); fi;
    Print("parity: |P|=",Size(P)," even=",e," [U:R]=",Index(U,R),
          " [S:U]=",Index(S,U),"\n");
end;;

O9Middle();
for i9 in [0,1] do for j9 in [0,1] do O9Parity(i9,j9); od; od;
Print("O9 checks passed\n");
QUIT;
