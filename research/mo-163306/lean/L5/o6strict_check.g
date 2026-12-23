SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
AssertO6 := function(ok, msg)
    if not ok then Error(msg); fi;
end;;

# Check the strict CD input identities separately from isomorphism.
TopBotO6 := function(G)
    local s,m,a,h,k;
    s := List(ConjugacyClassesSubgroups(G),Representative);
    a := List(s,x->Size(x)*Size(Centralizer(G,x)));
    m := Maximum(a);
    h := First(s,x->a[Position(s,x)]=m and Size(x)=Maximum(
             List(Filtered(s,y->a[Position(s,y)]=m),Size)));
    k := Centralizer(G,h);
    return [h,k,m];
end;;

ScreenO6 := function()
    local n,id,G,g,s,H,A,tops,T,D,F,N,c,u,counts,w,S,t,C,U,T0,I,
          Z,L,x,J,J1,b,phi,phi2;
    counts := [0,0,0,0,0,0,0,0,0,0];
    for n in [16,32,64] do
        for id in [1..NumberSmallGroups(n)] do
            if n=64 and not id in [7,23,39] then continue; fi;
            G:=SmallGroup(n,id);
            if IsAbelian(G) then continue; fi;
            g:=TopBotO6(G); H:=g[1]; C:=g[2];
            Z:=Centre(G); L:=LowerCentralSeriesOfGroup(G);
            if Length(L)<=4 and Exponent(Z)=2 then
                counts[8]:=counts[8]+1;
                AssertO6(IsAbelian(FrattiniSubgroup(G)) and
                   IsSubgroup(Z,CommutatorSubgroup(FrattiniSubgroup(G),G)),"class three");
            fi;
            U:=Subgroup(G,Filtered(Elements(Centre(G)),x->x^2=One(G)));
            for u in Elements(G) do
                if not u in H then
                    counts[1]:=counts[1]+1;
                    AssertO6(Index(C,Centralizer(C,u))>=4,"fixed index");
                fi;
            od;
            S:=ClosureGroup(U,ClosureGroup(Group(List(Elements(C),x->x^2)),CommutatorSubgroup(C,G)));
            if Index(S,U)=2 and not IsSubgroup(U,CommutatorSubgroup(C,G)) then
                counts[2]:=counts[2]+1;
                AssertO6(IsSubgroup(H,FrattiniSubgroup(G)),"binary quotient");
                AssertO6(Exponent(C)=8,"binary exponent");
            fi;
            tops:=[];
            for N in MaximalSubgroups(G) do
                t:=TopBotO6(N);
                if t[3]<>g[3] then continue; fi;
                Add(tops,t);
                counts[3]:=counts[3]+1;
                AssertO6(Centralizer(G,t[2])=t[1],"equal maximum");
                if Index(H,t[1])=2 and not IsSubgroup(N,H) then
                    counts[4]:=counts[4]+1;
                    AssertO6(Intersection(H,N)=t[1],"top cut");
                    for c in Filtered(Elements(H),x->not x in N) do
                        AssertO6(Centralizer(t[2],c)=C,"transvection kernel");
                    od;
                fi;
            od;
            for t in tops do
                for s in tops do
                    counts[5]:=counts[5]+1;
                    I:=Intersection(t[2],s[2]);
                    T0:=Intersection(t[2],s[1]);
                    AssertO6(Centralizer(G,I)=ClosureGroup(t[1],s[1]),"CD dual");
                    AssertO6(Centralizer(G,T0)=ClosureGroup(t[1],s[2]),"mixed dual");
                    AssertO6(Index(t[2],T0)=Index(s[2],Intersection(s[2],t[1])),"index identity");
                od;
            od;
            for D in NormalSubgroups(G) do
                if Index(G,D)=4 and IsCyclic(FactorGroup(G,D)) then
                    A:=FrattiniSubgroup(D);
                    phi:=FrattiniSubgroup(G); phi2:=FrattiniSubgroup(phi);
                    if IsSubgroup(ClosureGroup(A,Z),DerivedSubgroup(G)) then
                        for x in Elements(Intersection(C,D)) do
                            if IsSubgroup(Z,CommutatorSubgroup(Group(x),D)) and
                              IsSubgroup(Centralizer(D,x),A) then
                                counts[9]:=counts[9]+1;
                                AssertO6(IsSubgroup(Centralizer(G,D),CommutatorSubgroup(Group(x),G)),"D-central extension");
                            fi;
                        od;
                    fi;
                    J:=Subgroup(D,Filtered(Elements(Intersection(C,D)),b->b^4=One(G)));
                    if IsSubgroup(Z,FrattiniSubgroup(J)) and IsSubgroup(Z,CommutatorSubgroup(J,D)) then
                        J1:=ClosureGroup(FrattiniSubgroup(J),CommutatorSubgroup(J,phi));
                        if Exponent(Intersection(Z,J))<=2 then
                            counts[10]:=counts[10]+1;
                            AssertO6(Exponent(J1)<=2 and IsSubgroup(Centralizer(G,J1),phi2),"power correction");
                        fi;
                    fi;
                fi;
                if Index(G,D)<>4 or not IsSubgroup(D,FrattiniSubgroup(G)) or ClosureGroup(D,C)<>G then
                    continue;
                fi;
                counts[6]:=counts[6]+1;
                A:=FrattiniSubgroup(D);
                AssertO6(FrattiniSubgroup(G)=ClosureGroup(A,ClosureGroup(
                      Group(List(Elements(C),x->x^2)),CommutatorSubgroup(C,G))),"product powers");
                T:=Intersection(C,D); F:=Intersection(H,D);
                AssertO6(Index(C,T)=4 and Centralizer(D,C)=F,"plane cut");
                for w in Filtered(Elements(Centre(D)),x->x^2=One(G) and Centralizer(G,x)=D) do
                    counts[7]:=counts[7]+1;
                    AssertO6(Centralizer(C,w)=T,"centralizer of w");
                od;
            od;
        od;
    od;
    Print("small [fixed, binary, CD, line top, CD dual, plane, w, class three, central extension, power correction] = ",counts,"\n");
end;;

# Local action controls.  c0,c1 are translations on C4 x C8.
# x multiplies by 3, t has the prescribed eta coefficients and
# an additional 4-cycle to ensure order four in every control.
ControlO6 := function(e0,e1)
    local point,c0,c1,x,t,U,p,z,N,P,G,c,m,v,eta,chi,a,n,
          trans,phi,rows,lam,tau,m1,m2,Z,T,der,ord,idx,base;
    point:=function(i,j) return 1+(i mod 4)+4*(j mod 8);end;
    trans:=function(f)
        return PermList(List([0..31],k->f(k mod 4,QuoInt(k,4))));
    end;
    c0:=trans(function(i,j) return point(i+1,j);end);
    c1:=trans(function(i,j) return point(i,j+1);end);
    x:=trans(function(i,j) return point(3*i,3*j);end);
    t:=trans(function(i,j) return point((1+2*e0)*i+2*e1*j,j+2*i);end)^-1*(33,34,35,36);
    U:=c0^2; p:=c1^2; z:=p^2; Z:=Group(z);
    N:=Group(U,p,x,t); P:=Group(c0,c1,x,t);
    T:=Group(p,U);
    AssertO6(Size(N)=64 and Size(P)=256 and IsNormal(P,N),"control sizes");
    phi:=FrattiniSubgroup(N);
    AssertO6(IsTrivial(CommutatorSubgroup(phi,N)) and Exponent(phi)<=2,"Q(N)");
    AssertO6(Comm(U,t)=z and Comm(p,x)=z and Comm(p,t)=One(P),"central layer");
    rows:=[];
    for a in [[0,1],[1,0],[1,1]] do
        m:=a[1]; v:=a[2]; c:=c1^m*c0^v; eta:=(v*e0+m*e1) mod 2;
        chi:=(eta+v) mod 2;
        G:=ClosureGroup(N,c);
        AssertO6(Size(G)=128 and Comm(c,t^2)=z^chi,"odd square");
        AssertO6(IsSubgroup(Centralizer(G,c),DerivedSubgroup(N)),"derived centralization");
        for n in Elements(N) do
            lam:=Position([One(P),z],Comm(p,n))-1; tau:=Position([One(P),z],Comm(U,n))-1;
            m1:=(m*lam+v*tau) mod 2; m2:=(v*lam+eta*tau) mod 2;
            AssertO6(Comm(Comm(c,n),x)=z^m1 and Comm(Comm(c,n),t)=z^m2,"matrix");
            AssertO6(Comm(c,n^2)=z^(chi*tau),"square parity");
        od;
        der:=DerivedSubgroup(G);
        AssertO6(FrattiniSubgroup(der)=Group(z^m,z^v) and
                 FrattiniSubgroup(FrattiniSubgroup(G))=Group(z^m,z^v),"two square profiles");
        idx:=Index(der,Intersection(der,Centre(G)));
        ord:=Size(Centralizer(G,FrattiniSubgroup(G)));
        AssertO6(idx=2+2*((m*eta+v) mod 2),"derived modulo centre");
        if idx=4 then
            AssertO6(ClosureGroup(der,Z)=ClosureGroup(DerivedSubgroup(N),T),"full derived");
            AssertO6(ClosureGroup(FrattiniSubgroup(G),Z)=ClosureGroup(phi,T),"full powers");
            base:=Size(Centralizer(N,ClosureGroup(phi,T)));
            AssertO6(ord=(2-chi)*base,"power centralizer");
        fi;
        Add(rows,[idx,ord]);
    od;
    AssertO6(Length(Set(rows))>1,"separation");
    Print("eta=", [e0,e1]," orders 64/128; [noncentral derived index, power centralizer] ",rows,"\n");
end;;
PowerO6 := function()
    local c,d,x,t,P,M,D,N,T,C,U,L,G,phi3,orders,v;
    c:=PermList(List([0..31],k->1+((k+1) mod 16)+16*QuoInt(k,16)));
    d:=PermList(List([0..31],k->1+((k+16) mod 32)));
    x:=PermList(List([0..31],k->1+((-k+8*QuoInt(k,16)) mod 16)+16*QuoInt(k,16)));
    t:=(33,34,35,36);
    C:=Group(c,d); T:=Group(c^2); M:=Group(c,d,x); D:=Group(c^2,x);
    N:=Group(c^2,x,t); P:=Group(c,d,x,t);
    U:=Subgroup(M,Filtered(Elements(Centre(M)),a->a^2=One(M)));
    L:=ClosureGroup(U,ClosureGroup(FrattiniSubgroup(C),CommutatorSubgroup(C,P)));
    AssertO6(Size(P)=256 and Size(M)=64 and Size(N)=64 and Intersection(M,N)=D,"power sizes");
    AssertO6(L=T and U=Group(c^8) and Index(L,U)=4,"cyclic action");
    phi3:=Y->FrattiniSubgroup(FrattiniSubgroup(FrattiniSubgroup(Y)));
    AssertO6(phi3(M)=ClosureGroup(phi3(D),Group(c^8)),"power bound");
    orders:=[];
    for v in [d,c,c*d] do
        G:=ClosureGroup(N,v);
        AssertO6(Size(G)=128 and phi3(G)=ClosureGroup(phi3(N),Group(v^8)),"power line");
        Add(orders,Size(phi3(G)));
    od;
    Print("cyclic action |L/U|=4, orders 64/128; third-power orders ",orders,"\n");
end;;

# Elementary modules with the central-action plane of section 2.1.
# The order-four generator has two length-three Jordan blocks;
# the second generator sends the two heads to independent fixed vectors.
CentralPlaneO6 := function()
    local F,E,A,B,i,H,Q,L,T,V,Z,K,N,m,q;
    F:=GF(2);
    E:=IdentityMat(9,F);
    A:=MutableCopyMat(E); B:=MutableCopyMat(E);
    for i in [1,2] do
        A[i][i+2]:=One(F); A[i+2][i+4]:=One(F);
        B[i][i+6]:=One(F);
    od;
    Q:=Group(A,B);
    L:=Filtered(Elements(Centre(Q)),q->ForAll(GeneratorsOfGroup(Q),
       m->IsZero((q-E)*(m-E))));
    T:=Concatenation(List(L,q->q-E));
    AssertO6(Size(Q)=8 and Length(L)=4 and RankMat(T)=4,"central action plane");
    AssertO6(IsZero((A-E)^3) and RankMat((A-E)^2)=2,"length-three blocks");
    for H in [Group(A^2,B),Group(A,B)] do
        V:=Elements(H);
        Z:=Filtered(V,q->ForAll(V,m->IsZero((q-E)*(m-E))));
        if ForAny(V,q->q^2=E and ClosureGroup(Group(Z),q)=H) then
            AssertO6(ForAll(V,q->ForAll(V,m->IsZero((q-E)*(m-E)))),"involution lift");
        fi;
    od;
    # Dropping one fixed direction, as in B=B_i W, preserves images.
    for q in Elements(Q) do
        K:=q-E;
        N:=K{[1..8]};
        AssertO6(RankMat(N)=RankMat(K) and
            ForAll(GeneratorsOfGroup(Q),m->IsZero(N*(m-E))=IsZero(K*(m-E))),"fixed summand");
    od;
    Print("central-action plane: quotient ",Size(Q),", fixed-image operators ",Length(L),
          ", image rank ",RankMat(T),"\n");
end;;

# Test (13) with nontrivial [d^2,t].  The disjoint four-cycle
# ensures t^2 is outside D, independently of the affine twist.
SquareCutO6 := function()
    local add,v,d,t,B0,B,D,N,E,hit;
    add:=function(a,b)
        return Sum([1,2,4,8,16,32],i->i*((QuoInt(a,i)+QuoInt(b,i)) mod 2));
    end;
    v:=List([1..6],i->PermList(List([0..63],k->1+add(k,2^(i-1)))));
    d:=PermList(List([0..63],k->1+add(k,4*(k mod 16))));
    t:=PermList(List([0..63],k->1+add(k,16*(k mod 4))))*(65,66,67,68)*v[1];
    B0:=Group(v); B:=ClosureGroup(B0,t^2); D:=ClosureGroup(B0,d);
    N:=Group(Concatenation(v,[d,t]));
    AssertO6(IsNormal(N,D) and IsNormal(N,B) and IsElementaryAbelian(B)
        and Intersection(B,D)=B0 and not t^2 in D,"square cut groups");
    AssertO6(Size(FactorGroup(N,B))=8 and IsAbelian(FactorGroup(N,B))
        and Index(D,B0)=4 and not d^2 in B0,"square cut quotient");
    hit:=CommutatorSubgroup(B,N);
    AssertO6(Comm(d^2,t)<>One(N) and Comm(d^2,t) in hit and
      IsSubgroup(Centralizer(N,t),hit) and Comm(d^2,t^2)=One(N),"square cut commutator");
    E:=CommutatorSubgroup(hit,N);
    AssertO6(Size(E)=4 and E=CommutatorSubgroup(B0,Group(d^2)),"square cut rank");
    Print("square cut |N|=",Size(N),", image on B_D and B: ",Size(E),"\n");
end;;

# The two power identities of section 5.5 on non-elementary abelian
# normal subgroups.  No CD maximality or matching kernels presumed.
NonElementaryO6 := function()
    local n,id,G,subs,B,C,I,K,cent,t,d,h,a,m,b,ct,cut,hit,good;
    ct:=0; cut:=0; hit:=0; good:=0;
    for n in [16,32] do
        for id in [1..NumberSmallGroups(n)] do
            G:=SmallGroup(n,id);
            if IsAbelian(G) then continue; fi;
            subs:=Filtered(NormalSubgroups(G),b->IsAbelian(b) and Exponent(b)>2);
            for B in subs do
                for C in subs do
                    I:=Intersection(B,C); K:=ClosureGroup(FrattiniSubgroup(C),I);
                    if Index(K,I)<=2 then
                        cut:=cut+1;
                        for b in Elements(B) do
                            AssertO6(Index(C,Centralizer(C,b^2))<=2,"small power image");
                        od;
                    fi;
                od;
                if not IsSubgroup(B,DerivedSubgroup(G)) then continue; fi;
                cent:=Centre(G);
                for t in Elements(G) do
                    if t in B or not t^2 in B then continue; fi;
                    a:=CommutatorSubgroup(B,Group(t));
                    if not IsSubgroup(cent,a) or Exponent(a)>2 then continue; fi;
                    for d in Elements(G) do
                        h:=Comm(t,d);
                        ct:=ct+1;
                        if Order(h)=4 then hit:=hit+1; fi;
                        m:=Comm(t^2,d);
                        if m<>One(G) then good:=good+1; fi;
                        AssertO6(m=h^2*Comm(h,t) and m^2=h^4
                          and Comm(m,d)=Comm(h,d)^2,"central power correction");
                        if d^2 in B then
                            AssertO6(h^4=Comm(h,d)^(-2),"elementary quotient correction");
                        fi;
                    od;
                od;
            od;
        od;
    od;
    Print("non-elementary [cuts, corrections, order-four h, nontrivial correction] = ",
          [cut,ct,hit,good],"\n");
end;;
NonElementaryO6();;
SquareCutO6();;
CentralPlaneO6();;
for e0 in [0,1] do for e1 in [0,1] do ControlO6(e0,e1); od;od;
PowerO6();;
ScreenO6();;
QUIT;
