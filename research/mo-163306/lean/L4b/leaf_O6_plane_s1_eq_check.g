SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Anchor A is a normal CD subgroup of the CD top G, with E=Z(A).
# Use the small CD-lattice algorithm from L3/o8_colours.g.
O6EqLocal := function(G)
    local lat,cs,c,m,L,dual,labels,i,j,k,r,s,t,A,E,X,Z,outer,T,
          lo,hi,Y,F,U,W,p,q,a,b,v,clr,g,cap,y,mid,base,
          lift,base2,high2,newdual,comm,counts;
    counts:=[0,0,0,0,0,0,0];
    cs:=Set(List(Elements(G),g->Centralizer(G,g)));
    lat:=[G];
    for c in cs do lat:=Set(Concatenation(lat,List(lat,H->Intersection(c,H)))); od;
    m:=Maximum(List(lat,H->Size(H)*Size(Centralizer(G,H))));
    if Size(G)*Size(Centre(G))<>m then return counts; fi;
    L:=Filtered(lat,H->Size(H)*Size(Centralizer(G,H))=m);
    SortBy(L,Size);
    dual:=List(L,H->Centralizer(G,H));
    labels:=[[]];
    for i in [2..Length(L)] do
        j:=First(Reversed([1..i-1]),k->IsSubset(L[i],L[k]));
        labels[i]:=Concatenation(labels[j],[[Index(L[i],L[j]),CommutatorSubgroup(L[i],dual[j])]]);
    od;
    Z:=Centre(G);
    for i in [1..Length(L)-1] do
        A:=L[i]; E:=dual[i];
        if E<>Centre(A) or not IsNormal(G,A) then continue; fi;
        outer:=ShallowCopy(Last(labels));
        for t in labels[i] do Remove(outer,Position(outer,t)); od;
        if Index(G,A)=4 then
            mid:=Filtered(L,X->Size(X)=2*Size(A) and IsSubset(X,A));
            if IsCyclic(G/A) then
                for v in Filtered(E,x->x^2=One(G) and not x in Z) do
                    t:=First(G,g->not g^2 in A); c:=Comm(v,t);
                    if not c in Z then continue; fi;
                    counts[1]:=counts[1]+1;
                    Assert(0,Length(mid)=1 and outer=[[2,Group(c)],[2,Group(c)]]);
                    if IsElementaryAbelian(E/Z) then
                        counts[2]:=counts[2]+1;
                        Assert(0,IsElementaryAbelian(CommutatorSubgroup(E,G)));
                    fi;
                od;
            else
                for v in Filtered(E,x->x^2=One(G) and Centralizer(G,x)=A) do
                    for X in mid do
                        counts[3]:=counts[3]+1;
                        Assert(0,IsElementaryAbelian(E/Z));
                        a:=First(X,x->not x in A); b:=First(G,x->not x in X);
                        U:=Centralizer(E,a);
                        y:=First(U,x->not x in Z);
                        c:=Comm(y,b); r:=Comm(v,a); s:=Comm(v,b);
                        Assert(0,Comm(y,a)=One(G) and c in Z and c<>One(G));
                        Assert(0,Length(mid)=1+Number([s,s*r],x->x=c));
                    od;
                od;
            fi;
        fi;
        # Neutral cyclic sections keep both their quotient and their actual
        # commutator subgroup after clamping to the CD interval of A.
        for j in [1..Length(L)-1] do
            lo:=L[j]; Y:=dual[j];
            if not IsAbelian(Y) then continue; fi;
            for k in [j+1..Length(L)] do
                hi:=L[k]; F:=dual[k];
                if Size(hi)<>4*Size(lo) or not IsSubset(hi,lo) or not IsNormal(hi,lo)
                  or not IsCyclic(hi/lo) then continue; fi;
                clr:=ShallowCopy(labels[k]);
                for t in labels[j] do Remove(clr,Position(clr,t)); od;
                if Length(clr)<>2 or clr[1]<>clr[2] then continue; fi;
                comm:=CommutatorSubgroup(hi,Y);
                if not clr[1] in outer then
                    counts[4]:=counts[4]+1;
                    base2:=ClosureGroup(Intersection(lo,A),E);
                    high2:=ClosureGroup(Intersection(hi,A),E);
                    newdual:=Centralizer(A,base2);
                    Assert(0,IsNormal(high2,base2) and Index(high2,base2)=4 and IsCyclic(high2/base2)
                        and IsAbelian(newdual) and CommutatorSubgroup(high2,newdual)=comm);
                fi;
                # Repeated plane, all four labels external, noncyclic
                # commutator. Test the mixed projection and the glued lift.
                if Index(G,A)<>4 or IsCyclic(G/A) or outer<>clr or not IsElementaryAbelian(E/Z)
                  or not IsElementaryAbelian(comm) or not IsSubset(Z,clr[1][2])
                  or Number(Last(labels),u->u=clr[1])<>4
                  or not ForAll(Last(labels),u->u[1]=2) then continue; fi;
                mid:=Filtered(L,X->Size(X)=2*Size(A) and IsSubset(X,A));
                X:=ClosureGroup(lo,A);
                if Length(mid)>1 and (not X in mid or ClosureGroup(Y,A)<>X) then continue; fi;
                counts[5]:=counts[5]+1;
                Assert(0,X in mid and ClosureGroup(hi,A)=G
                    and ClosureGroup(Y,A)=X and IsSubset(A,F));
                b:=First(hi,x->not x in X); y:=First(Y,x->not x in A);
                p:=Comm(y,b);
                Assert(0,Group(Comm(p,b))=clr[1][2]);
                base:=Intersection(hi,A); cap:=Centralizer(A,base);
                W:=CommutatorSubgroup(G,E);
                if not IsSubset(Z,W) or ForAny(labels[i],t->IsSubset(W,t[2])) then continue; fi;
                T:=NormalClosure(G,base);
                lift:=First(RightCoset(cap,y),v->IsSubset(W,CommutatorSubgroup(Group(v),T)));
                counts[6]:=counts[6]+1;
                Assert(0,lift<>fail);
                q:=Comm(lift,b);
                Assert(0,q in E and Group(Comm(q,b))=clr[1][2]);
                if q<>p then counts[7]:=counts[7]+1; fi;
            od;
        od;
    od;
    return counts;
end;;

O6EqHistogram := function()
    local h,d,e,ct;
    ct:=[0,0,0];
    for h in [0..16] do
        for d in [0..16] do
            for e in [2..18] do
                Assert(0,SortedList([h,h,e])<>SortedList([h+1,h+1,e-2]));
                if SortedList([h,e])=SortedList([h+2,e-2]) then
                    Assert(0,e=h+2); ct[1]:=ct[1]+1;
                fi;
                if SortedList([h,d,e])=SortedList([h+1,d+1,e-2]) then
                    Assert(0,SortedList([h,d])=[e-2,e-1]); ct[2]:=ct[2]+1;
                fi;
                if d>0 and SortedList([h,h,d,e])=SortedList([h+1,h+1,d-1,e-1]) then
                    Assert(0,d=e and e=h+1); ct[3]:=ct[3]+1;
                fi;
            od;
        od;
    od;
    Print("histogram matches ",ct,"\n");
end;;
O6EqHistogram();
O6EqMixed := function()
    local a,c,G;
    # b,y,w,x,z: b^2=w, [y,b]=x, [w,y]=[x,b]=z.
    a:=GeneratorsOfGroup(FreeGroup(5)); c:=SingleCollector(a,2);
    SetPower(c,1,a[3]); SetConjugate(c,2,1,a[2]*a[4]);
    SetConjugate(c,3,2,a[3]*a[5]); SetConjugate(c,4,1,a[4]*a[5]);
    G:=GroupByRws(c); Assert(0,Size(G)=32);
    return O6EqLocal(G);
end;;
Print("mixed-section control: ",O6EqMixed(),"\n");
o6start:=Runtime();;
for o6n in [8,16,32,64] do
    o6tot:=[0,0,0,0,0,0,0]; o6groups:=0;
    for o6i in [1..NrSmallGroups(o6n)] do
        if Runtime()-o6start>210000 then break; fi;
        if o6n=64 and o6i mod 7<>0 then continue; fi;
        o6tot:=o6tot+O6EqLocal(SmallGroup(o6n,o6i)); o6groups:=o6groups+1;
    od;
    Print("order ",o6n," groups ",o6groups," counts ",o6tot,"\n");
od;
for o6i in [6,7] do
    if Runtime()-o6start>250000 then break; fi;
    Print("product ",o6i,": ",O6EqLocal(DirectProduct(SmallGroup(32,o6i),SmallGroup(8,3))),"\n");
od;
QUIT;
